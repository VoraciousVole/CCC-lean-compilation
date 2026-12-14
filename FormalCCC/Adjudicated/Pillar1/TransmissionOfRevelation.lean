import FormalCCC.Kernel
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.TransmissionOfRevelation
import FormalCCC.BlindA.Pillar1.TransmissionOfRevelation
import FormalCCC.BlindB.Pillar1.TransmissionOfRevelation

/-!
Adjudicated canonical formalization of Cluster `P1_04_TransmissionOfRevelation`
(`CCC 74..100`, Tier 1, `inBriefBlock_03` `B03`: `74..95 -> 96..100`):
- Body doctrine (`CCC 74..95`): universal salvific plan, twofold oral/written
  apostolic handing-on, episcopal succession, living Tradition vs. adaptable local
  forms, single deposit in Scripture and Tradition, rejection of *sola scriptura*,
  Magisterium as exclusive servant of God's Word, docile reception (`R3_DEONTIC`),
  dogmatic definitions, hierarchy of truths, *sensus fidei*, doctrinal growth,
  and tripartite inseparability.
- Pastoral anchor (`CCC 89`, `R4_PASTORAL`): anchored non-vacuously via `Kernel.Pastoral`
  (`PastoralAnchor`, `LiturgicalPrayerAnchor`) over `FormalCCC.Structure.p1Chunk01`.
- Audited *In Brief* entailment (`body_entails_transmission_inBrief` for `CCC 96..100`):
  direct entailment of `InBrief98`, and explicit bridge isolation (`IP-1080 .. IP-1083`)
  for `96, 97, 99, 100` from `FormalCCC.ImplicitPremises.Pillar1.TransmissionOfRevelation`.
- Dual-blind equivalence: `BlindA ↔ Canonical ↔ BlindB`.
-/

namespace FormalCCC.Adjudicated.Pillar1.TransmissionOfRevelation

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.TransmissionOfRevelation

/-! ## Section 1: Block Alignment & `R4_PASTORAL` Structural Anchor (`CCC 89`) -/

/--
@provenance ccc_id=74 span=0..407 register=R1_ONTOLOGY
@provenance ccc_id=95 span=0..361 register=R1_ONTOLOGY
@provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL
Verified structural alignment of `P1_04_TransmissionOfRevelation` with `inBriefBlock_03` (`B03`).
-/
theorem adjudicated_inBriefBlock_03_aligned :
    inBriefBlock_03.blockId = "B03" ∧
    inBriefBlock_03.pillar = 1 ∧
    blockValid inBriefBlock_03 = true ∧
    inBriefBlock_03.bodyIds.length = 22 ∧
    inBriefBlock_03.inBriefIds = [96, 97, 98, 99, 100] :=
  ⟨rfl, rfl, inBriefBlock_03_valid, rfl, rfl⟩

/-- @provenance ccc_id=89 span=0..278 register=R4_PASTORAL -/
def adjNode89 : ParagraphNode :=
  p1Chunk01[38]'(by decide)

/-- @provenance ccc_id=89 span=0..278 register=R4_PASTORAL -/
def adjPastoralAnchor_89 : PastoralAnchor :=
  { node := adjNode89
    span := { cccId := 89, spanStart := 0, spanEnd := 278, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- @provenance ccc_id=89 span=0..278 register=R4_PASTORAL -/
def adjLiturgicalAnchor_89 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_89
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=89 span=0..278 register=R4_PASTORAL
Non-vacuous bounds and block-linkage proof for `CCC 89` (`R4_PASTORAL`) over `Pillar1`.
-/
theorem adjudicated_pastoral_anchor_ccc89_verified :
    adjPastoralAnchor_89.node.cccId = 89 ∧
    adjPastoralAnchor_89.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchor_89.span.cccId = adjPastoralAnchor_89.node.cccId ∧
    adjPastoralAnchor_89.span.spanStart ≤ adjPastoralAnchor_89.span.spanEnd ∧
    adjPastoralAnchor_89.span.spanEnd ≤ adjPastoralAnchor_89.node.charLength ∧
    adjPastoralAnchor_89.node.summarizedByInBriefIds = inBriefBlock_03.inBriefIds ∧
    adjLiturgicalAnchor_89.disposesToOpenReception = true :=
  ⟨rfl, rfl, rfl, Nat.zero_le _, Nat.le_refl _, rfl, rfl⟩

/-! ## Section 2: Canonical Semantic Model (`CanonicalTransmissionModel`) -/

/--
@provenance ccc_id=74 span=0..407 register=R1_ONTOLOGY
@provenance ccc_id=75 span=0..410 register=R1_ONTOLOGY
@provenance ccc_id=76 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=77 span=0..358 register=R2_SACRAMENTAL
@provenance ccc_id=78 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=79 span=0..424 register=R1_ONTOLOGY
@provenance ccc_id=80 span=0..403 register=R1_ONTOLOGY
@provenance ccc_id=81 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=82 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=83 span=0..718 register=R2_SACRAMENTAL
@provenance ccc_id=84 span=0..507 register=R1_ONTOLOGY
@provenance ccc_id=85 span=0..405 register=R2_SACRAMENTAL
@provenance ccc_id=86 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=87 span=0..185 register=R3_DEONTIC
@provenance ccc_id=88 span=0..354 register=R1_ONTOLOGY
@provenance ccc_id=90 span=0..274 register=R1_ONTOLOGY
@provenance ccc_id=91 span=0..174 register=R1_ONTOLOGY
@provenance ccc_id=92 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=93 span=0..356 register=R1_ONTOLOGY
@provenance ccc_id=94 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=95 span=0..361 register=R1_ONTOLOGY
Canonical adjudicated semantic model uniting Track A (`TransmissionBodyDoctrine`) and
Track B (`TransmissionSystem`, `TransmissionBody`) across `CCC 74..100`.
Uncovered *In Brief* bridge targets (`96, 97, 99, 100`) remain unassumed in `CanonicalTransmissionBody`.
-/
structure CanonicalTransmissionModel : Type 1 where
  -- Kernel foundations
  ecclesial : EcclesialCommunion
  episcopalOrder : MinisterialRole
  faithfulFreedom : HumanFreedom
  docileReceptionIntention : VoluntaryIntention
  -- Pastoral anchor (`CCC 89`)
  pastoral89 : PastoralAnchor
  pastoral89PrayerAnchor : LiturgicalPrayerAnchor
  -- Distinct semantic carriers
  RevealedTruth : Type
  scripturalTruth : RevealedTruth
  traditionAttestedTruth : RevealedTruth
  certaintyFromScriptureAlone : RevealedTruth → Prop
  ChannelCarrier : Type
  traditionCarrier : ChannelCarrier
  scriptureCarrier : ChannelCarrier
  magisteriumCarrier : ChannelCarrier
  TraditionItem : Type
  apostolicDepositItem : TraditionItem
  localCustomItem : TraditionItem
  itemScope : TraditionItem →
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope
  Interpreter : Type
  livingMagisterium : Interpreter
  privateInterpreter : Interpreter
  authenticInterpretationEntrustedTo : Interpreter → Prop
  Proposition : Type
  proposedAsDivinelyRevealed : Proposition → Prop
  drawnFromSingleDeposit : Proposition → Prop
  TruthOfFaith : Type
  foundationTruth : TruthOfFaith
  derivativeTruth : TruthOfFaith
  relationRankToFoundation : TruthOfFaith → Nat
  coherentWithinChristMystery : TruthOfFaith → TruthOfFaith → Prop
  -- Salvific arrangement & apostolic commission (`CCC 74..76`)
  /-- @provenance ccc_id=74 span=0..200 register=R1_ONTOLOGY -/
  universalSalvificWillInChrist : Prop
  /-- @provenance ccc_id=74 span=100..250 register=R1_ONTOLOGY -/
  proclaimedToAllNationsAndPersons : Prop
  /-- @provenance ccc_id=74 span=201..407 register=R1_ONTOLOGY -/
  preservedEntireAcrossGenerations : Prop
  /-- @provenance ccc_id=75 span=0..200 register=R1_ONTOLOGY -/
  christSumsUpAllRevelation : Prop
  /-- @provenance ccc_id=75 span=100..300 register=R1_ONTOLOGY -/
  promisedByProphetsFulfilledByChrist : Prop
  /-- @provenance ccc_id=75 span=201..410 register=R1_ONTOLOGY -/
  sourceOfSavingTruthAndMoralNorm : Prop
  /-- @provenance ccc_id=76 span=0..567 register=R1_ONTOLOGY -/
  transmittedByMode :
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.ApostolicTransmissionMode → Prop
  -- Succession, living Tradition, and mutable local customs (`CCC 77..78, 83`)
  /-- @provenance ccc_id=77 span=0..180 register=R2_SACRAMENTAL -/
  bishopsReceiveApostolicTeachingOffice : Prop
  /-- @provenance ccc_id=77 span=181..358 register=R2_SACRAMENTAL -/
  continuousSuccessionUntilEndOfTime : Prop
  /-- @provenance ccc_id=78 span=0..180 register=R1_ONTOLOGY -/
  traditionDistinctYetJoinedToScripture : Prop
  /-- @provenance ccc_id=78 span=181..360 register=R1_ONTOLOGY -/
  perpetuatesDoctrineLifeAndWorship : Prop
  /-- @provenance ccc_id=78 span=361..520 register=R1_ONTOLOGY -/
  patristicSayingsWitnessTradition : Prop
  /-- @provenance ccc_id=83 span=0..300 register=R2_SACRAMENTAL -/
  apostolicPreexistentToWrittenNT : Prop
  /-- @provenance ccc_id=83 span=150..300 register=R2_SACRAMENTAL -/
  newTestamentAttestsLivingTradition : Prop
  /-- @provenance ccc_id=83 span=301..718 register=R2_SACRAMENTAL -/
  immutableTradition :
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind → Prop
  /-- @provenance ccc_id=83 span=301..718 register=R2_SACRAMENTAL -/
  modifiableTradition :
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind → Prop
  /-- @provenance ccc_id=83 span=301..718 register=R2_SACRAMENTAL -/
  localCustomsAdaptableUnderMagisterium :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope → Prop
  -- Active dialogue, single deposit, and *sola scriptura* rejection (`CCC 79..82, 84`)
  /-- @provenance ccc_id=79 span=0..250 register=R1_ONTOLOGY -/
  fatherConverseActiveThroughSpirit : Prop
  /-- @provenance ccc_id=79 span=200..424 register=R1_ONTOLOGY -/
  spiritGuidesChurchIntoFullTruth : Prop
  /-- @provenance ccc_id=80 span=0..250 register=R1_ONTOLOGY -/
  commonDivineWellspringAndGoal : Prop
  /-- @provenance ccc_id=80 span=251..403 register=R1_ONTOLOGY -/
  makesChristMysteryPresentUntilAgeEnd : Prop
  /-- @provenance ccc_id=81 span=0..200 register=R1_ONTOLOGY -/
  scriptureIsGodSpeechWrittenBySpirit : Prop
  /-- @provenance ccc_id=81 span=201..426 register=R1_ONTOLOGY -/
  traditionTransmitsEntireEntrustedWord : Prop
  /-- @provenance ccc_id=82 span=140..292 register=R1_ONTOLOGY -/
  honoredWithEqualDevotion : Prop
  /-- @provenance ccc_id=84 span=0..220 register=R1_ONTOLOGY -/
  singleDepositInScriptureAndTradition : Prop
  /-- @provenance ccc_id=84 span=0..220 register=R1_ONTOLOGY -/
  entrustedToWholeChurchByApostles : Prop
  /-- @provenance ccc_id=84 span=221..507 register=R1_ONTOLOGY -/
  harmonyOfBishopsAndFaithful : Prop
  -- Magisterium, servant subordination, docility, and dogmatic definitions (`CCC 85..88`)
  /-- @provenance ccc_id=85 span=0..250 register=R2_SACRAMENTAL -/
  exercisedInNameOfChrist : Prop
  /-- @provenance ccc_id=85 span=251..405 register=R2_SACRAMENTAL -/
  bishopsInCommunionWithRomeSuccessorOfPeter : Prop
  /-- @provenance ccc_id=86 span=0..150 register=R1_ONTOLOGY -/
  magisteriumSuperiorToWordOfGod : Prop
  /-- @provenance ccc_id=86 span=0..372 register=R1_ONTOLOGY -/
  servantOfWordOfGod : Prop
  /-- @provenance ccc_id=86 span=250..372 register=R1_ONTOLOGY -/
  proposalsDrawnFromSingleDepositOfFaith : Prop
  /-- @provenance ccc_id=87 span=0..185 register=R3_DEONTIC -/
  faithfulDocilityToPastoralDirectives : Prop
  /-- @provenance ccc_id=87 span=0..100 register=R3_DEONTIC -/
  christDelegationRuleGrounded : Prop
  /-- @provenance ccc_id=88 span=0..354 register=R1_ONTOLOGY -/
  dogmaObligesIrrevocableFaithAssent :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DogmaticObjectKind → Prop
  -- Spiritual-dogmatic nexus (`89`), hierarchy (`90`), *sensus fidei* (`91..93`), growth (`94`), triad (`95`)
  /-- @provenance ccc_id=89 span=0..278 register=R4_PASTORAL -/
  spiritualLifeAndDogmasOrganicBond : Prop
  /-- @provenance ccc_id=91 span=0..174 register=R1_ONTOLOGY -/
  allFaithfulAnointedBySpirit : Prop
  /-- @provenance ccc_id=92 span=0..180 register=R1_ONTOLOGY -/
  wholeBodyCannotErrInBelief : Prop
  /-- @provenance ccc_id=92 span=181..305 register=R1_ONTOLOGY -/
  universalConsentFaithAndMorals : Prop
  /-- @provenance ccc_id=93 span=0..240 register=R1_ONTOLOGY -/
  adheresUnfailinglyUnderMagisterium : Prop
  /-- @provenance ccc_id=93 span=241..356 register=R1_ONTOLOGY -/
  penetratesAndAppliesInDailyLife : Prop
  /-- @provenance ccc_id=94 span=0..623 register=R1_ONTOLOGY -/
  understandingGrowsVector :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector → Prop
  /-- @provenance ccc_id=95 span=0..220 register=R1_ONTOLOGY -/
  threeComponentsInseparableUnderOneSpirit : Prop
  /-- @provenance ccc_id=95 span=0..220 register=R1_ONTOLOGY -/
  traditionStands : Prop
  /-- @provenance ccc_id=95 span=0..220 register=R1_ONTOLOGY -/
  scriptureStands : Prop
  /-- @provenance ccc_id=95 span=0..220 register=R1_ONTOLOGY -/
  magisteriumStands : Prop
  /-- @provenance ccc_id=95 span=0..220 register=R1_ONTOLOGY -/
  anyComponentStandsAlone :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent → Prop
  /-- @provenance ccc_id=95 span=221..361 register=R1_ONTOLOGY -/
  contributeEffectivelyToSalvation : Prop
  -- Unassumed *In Brief* bridge targets (`CCC 96, 97, 99, 100`)
  preservedUntilChristReturnsInGlory : Prop
  pilgrimChurchContemplatesGodAsInMirror : Prop
  sourceOfAllHerRiches : Prop
  peopleNeverCeasesWelcomePenetrateLiveFromGift : Prop
  popeAndBishopsInCommunionSoleInterpreters : Prop

/-! ## Section 3: Canonical Body Doctrine (`CanonicalTransmissionBody`, `CCC 74..95`) -/

/--
@provenance ccc_id=74 span=0..407 register=R1_ONTOLOGY
@provenance ccc_id=76 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=77 span=0..358 register=R2_SACRAMENTAL
@provenance ccc_id=82 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=83 span=0..718 register=R2_SACRAMENTAL
@provenance ccc_id=85 span=0..405 register=R2_SACRAMENTAL
@provenance ccc_id=86 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=87 span=0..185 register=R3_DEONTIC
@provenance ccc_id=89 span=0..278 register=R4_PASTORAL
@provenance ccc_id=95 span=0..361 register=R1_ONTOLOGY
Canonical adjudicated Body constraints for `P1_04_TransmissionOfRevelation` (`CCC 74..95`).
Strictly excludes unstated *In Brief* bridge lemmas (`IP-1080 .. IP-1083`).
-/
structure CanonicalTransmissionBody (M : CanonicalTransmissionModel) : Prop where
  -- Carrier & role distinctness
  channelsDistinct :
    M.traditionCarrier ≠ M.scriptureCarrier ∧
    M.scriptureCarrier ≠ M.magisteriumCarrier ∧
    M.traditionCarrier ≠ M.magisteriumCarrier
  itemsDistinct : M.apostolicDepositItem ≠ M.localCustomItem
  interpretersDistinct : M.livingMagisterium ≠ M.privateInterpreter
  -- Universal salvific plan & apostolic transmission (`74..76`)
  universalSalvificWill : M.universalSalvificWillInChrist
  proclaimedToAllNations : M.proclaimedToAllNationsAndPersons
  preservedAcrossGenerations : M.preservedEntireAcrossGenerations
  christSumsUpRevelation : M.christSumsUpAllRevelation
  promisedAndFulfilled : M.promisedByProphetsFulfilledByChrist
  sourceOfTruthAndNorm : M.sourceOfSavingTruthAndMoralNorm
  transmittedOrally : M.transmittedByMode .oralPreachingAndInstitutions
  transmittedInWriting : M.transmittedByMode .spiritInspiredWritings
  -- Episcopal succession, living Tradition, and mutable customs (`77..78, 83`)
  episcopalOrderIsBishop : M.episcopalOrder = .bishop
  bishopsApostolicOffice : M.bishopsReceiveApostolicTeachingOffice
  continuousSuccession : M.continuousSuccessionUntilEndOfTime
  ecclesialFoundationValid : M.ecclesial.foundation.isValid = true
  traditionJoinedToScripture : M.traditionDistinctYetJoinedToScripture
  perpetuatesDoctrineLifeWorship : M.perpetuatesDoctrineLifeAndWorship
  patristicWitness : M.patristicSayingsWitnessTradition
  apostolicPreexistentToNT : M.apostolicPreexistentToWrittenNT
  ntAttestsLivingTradition : M.newTestamentAttestsLivingTradition
  greatTraditionImmutable : M.immutableTradition .apostolicGreatTradition
  localTraditionsModifiable : M.modifiableTradition .localAdaptableTradition
  immutableModifiableDisjoint :
    ∀ k : FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TraditionKind,
      ¬ (M.immutableTradition k ∧ M.modifiableTradition k)
  itemScopeCapitalT : M.itemScope M.apostolicDepositItem = .apostolicCapitalT
  itemScopeLocalAdaptable : (M.itemScope M.localCustomItem).isAdaptable = true
  adaptableLocalCustoms :
    ∀ sc : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope,
      sc.isAdaptable = true → M.localCustomsAdaptableUnderMagisterium sc
  -- Ongoing dialogue, single deposit, and *sola scriptura* rejection (`79..82, 84`)
  fatherConverseActive : M.fatherConverseActiveThroughSpirit
  spiritGuidesIntoTruth : M.spiritGuidesChurchIntoFullTruth
  commonWellspringAndGoal : M.commonDivineWellspringAndGoal
  makesMysteryPresent : M.makesChristMysteryPresentUntilAgeEnd
  scriptureIsSpiritWrittenSpeech : M.scriptureIsGodSpeechWrittenBySpirit
  traditionTransmitsWord : M.traditionTransmitsEntireEntrustedWord
  notAllCertaintyFromScriptureAlone :
    ¬ (∀ t : M.RevealedTruth, M.certaintyFromScriptureAlone t)
  traditionTruthNotSolelyScriptural :
    ¬ M.certaintyFromScriptureAlone M.traditionAttestedTruth
  equalDevotionReverence : M.honoredWithEqualDevotion
  singleDeposit : M.singleDepositInScriptureAndTradition
  entrustedToWholeChurch : M.entrustedToWholeChurchByApostles
  harmonyBishopsFaithful : M.harmonyOfBishopsAndFaithful
  -- Magisterium service, docility (`R3_DEONTIC`), and dogma (`85..88`)
  exercisedInNameOfChrist : M.exercisedInNameOfChrist
  bishopsInCommunionWithRome : M.bishopsInCommunionWithRomeSuccessorOfPeter
  soleAuthenticInterpreter :
    ∀ i : M.Interpreter, M.authenticInterpretationEntrustedTo i → i = M.livingMagisterium
  magisteriumHoldsOffice : M.authenticInterpretationEntrustedTo M.livingMagisterium
  magisteriumNotSuperiorToWord : ¬ M.magisteriumSuperiorToWordOfGod
  magisteriumIsServant : M.servantOfWordOfGod
  proposalsDrawnFromDeposit :
    (∀ p : M.Proposition, M.proposedAsDivinelyRevealed p → M.drawnFromSingleDeposit p) ∧
    M.proposalsDrawnFromSingleDepositOfFaith
  faithfulFreedomAuthentic : M.faithfulFreedom.isAuthenticExercise = true
  docileReceptionSatisfiesChurch : M.docileReceptionIntention.satisfiesChurchIntention = true
  faithfulDocility : M.faithfulDocilityToPastoralDirectives
  christDelegationGrounded : M.christDelegationRuleGrounded
  dogmaObligesAssent :
    ∀ k : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DogmaticObjectKind,
      M.dogmaObligesIrrevocableFaithAssent k
  -- Verified `R4_PASTORAL` anchor (`89`)
  pastoral89Anchored :
    M.pastoral89.node.cccId = 89 ∧
    M.pastoral89.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral89.span.spanEnd = 278 ∧
    M.pastoral89PrayerAnchor.anchor.node.cccId = 89 ∧
    M.spiritualLifeAndDogmasOrganicBond
  -- Hierarchy (`90`), *sensus fidei* (`91..93`), growth (`94`), and triad inseparability (`95`)
  truthsMutuallyCoherent :
    ∀ t1 t2 : M.TruthOfFaith, M.coherentWithinChristMystery t1 t2
  hierarchyOrdered :
    M.relationRankToFoundation M.foundationTruth ≤ M.relationRankToFoundation M.derivativeTruth
  allFaithfulAnointed : M.allFaithfulAnointedBySpirit
  wholeBodyCannotErr : M.wholeBodyCannotErrInBelief
  universalConsent : M.universalConsentFaithAndMorals
  adheresUnfailingly : M.adheresUnfailinglyUnderMagisterium
  penetratesAndApplies : M.penetratesAndAppliesInDailyLife
  growthVectorsActive :
    ∀ v : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.DoctrinalGrowthVector,
      M.understandingGrowsVector v
  threeComponentsInseparable : M.threeComponentsInseparableUnderOneSpirit
  noneStandsWithoutOthers :
    (M.traditionStands → M.scriptureStands ∧ M.magisteriumStands) ∧
    (M.scriptureStands → M.traditionStands ∧ M.magisteriumStands) ∧
    (M.magisteriumStands → M.traditionStands ∧ M.scriptureStands)
  noComponentStandsAlone :
    ∀ c : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent,
      ¬ M.anyComponentStandsAlone c
  contributeToSalvation : M.contributeEffectivelyToSalvation

/-! ## Section 4: Frozen *In Brief* Target Predicates (`CCC 96..100`, `B03`) -/

/-- @provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY -/
def InBrief96 (M : CanonicalTransmissionModel) : Prop :=
  M.transmittedByMode .oralPreachingAndInstitutions ∧
  M.transmittedByMode .spiritInspiredWritings ∧
  M.preservedEntireAcrossGenerations ∧
  M.preservedUntilChristReturnsInGlory

/-- @provenance ccc_id=97 span=0..191 register=R1_ONTOLOGY -/
def InBrief97 (M : CanonicalTransmissionModel) : Prop :=
  M.singleDepositInScriptureAndTradition ∧
  M.commonDivineWellspringAndGoal ∧
  M.pilgrimChurchContemplatesGodAsInMirror ∧
  M.sourceOfAllHerRiches

/-- @provenance ccc_id=98 span=0..153 register=R1_ONTOLOGY -/
def InBrief98 (M : CanonicalTransmissionModel) : Prop :=
  M.perpetuatesDoctrineLifeAndWorship ∧
  M.continuousSuccessionUntilEndOfTime

/-- @provenance ccc_id=99 span=0..180 register=R1_ONTOLOGY -/
def InBrief99 (M : CanonicalTransmissionModel) : Prop :=
  M.wholeBodyCannotErrInBelief ∧
  M.adheresUnfailinglyUnderMagisterium ∧
  M.penetratesAndAppliesInDailyLife ∧
  M.peopleNeverCeasesWelcomePenetrateLiveFromGift

/-- @provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL -/
def InBrief100 (M : CanonicalTransmissionModel) : Prop :=
  (∀ i : M.Interpreter, M.authenticInterpretationEntrustedTo i → i = M.livingMagisterium) ∧
  M.bishopsInCommunionWithRomeSuccessorOfPeter ∧
  M.popeAndBishopsInCommunionSoleInterpreters

/--
@provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=97 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=98 span=0..153 register=R1_ONTOLOGY
@provenance ccc_id=99 span=0..180 register=R1_ONTOLOGY
@provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL
Master frozen *In Brief* summary bundle for `inBriefBlock_03` (`CCC 96..100`).
-/
structure TransmissionInBriefPredicates (M : CanonicalTransmissionModel) : Prop where
  /-- @provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY -/
  ib96 : InBrief96 M
  /-- @provenance ccc_id=97 span=0..191 register=R1_ONTOLOGY -/
  ib97 : InBrief97 M
  /-- @provenance ccc_id=98 span=0..153 register=R1_ONTOLOGY -/
  ib98 : InBrief98 M
  /-- @provenance ccc_id=99 span=0..180 register=R1_ONTOLOGY -/
  ib99 : InBrief99 M
  /-- @provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL -/
  ib100 : InBrief100 M

/-! ## Section 5: Direct & Bridge-Parameterized *In Brief* Entailments (`IP-1080 .. IP-1083`) -/

/--
@provenance ccc_id=77 span=0..358 register=R2_SACRAMENTAL
@provenance ccc_id=78 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=98 span=0..153 register=R1_ONTOLOGY
Pure direct zero-bridge entailment of `InBrief98` from `CCC 77..78`.
-/
theorem body_directly_entails_inBrief98
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    InBrief98 M :=
  ⟨hBody.perpetuatesDoctrineLifeWorship, hBody.continuousSuccession⟩

/--
@provenance ccc_id=74 span=0..407 register=R1_ONTOLOGY
@provenance ccc_id=76 span=0..567 register=R1_ONTOLOGY
@provenance ccc_id=77 span=0..358 register=R2_SACRAMENTAL
@provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY
Entailment of `InBrief96` explicitly requiring `IP-1080` (`EndOfTimeParousiaBridge`).
-/
theorem body_entails_inBrief96
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1080 : EndOfTimeParousiaBridge
      M.preservedEntireAcrossGenerations
      M.continuousSuccessionUntilEndOfTime
      M.preservedUntilChristReturnsInGlory) :
    InBrief96 M :=
  ⟨hBody.transmittedOrally,
   hBody.transmittedInWriting,
   hBody.preservedAcrossGenerations,
   hip1080.endOfTimeIsChristsReturnInGlory
     hBody.preservedAcrossGenerations hBody.continuousSuccession⟩

/--
@provenance ccc_id=79 span=0..424 register=R1_ONTOLOGY
@provenance ccc_id=80 span=0..403 register=R1_ONTOLOGY
@provenance ccc_id=84 span=0..507 register=R1_ONTOLOGY
@provenance ccc_id=94 span=0..623 register=R1_ONTOLOGY
@provenance ccc_id=97 span=0..191 register=R1_ONTOLOGY
Entailment of `InBrief97` explicitly requiring `IP-1081` (`PilgrimMirrorContemplationBridge`).
-/
theorem body_entails_inBrief97
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1081 : PilgrimMirrorContemplationBridge
      M.fatherConverseActiveThroughSpirit
      M.singleDepositInScriptureAndTradition
      (M.understandingGrowsVector .contemplationAndTheologicalResearch)
      M.commonDivineWellspringAndGoal
      M.pilgrimChurchContemplatesGodAsInMirror
      M.sourceOfAllHerRiches) :
    InBrief97 M :=
  ⟨hBody.singleDeposit,
   hBody.commonWellspringAndGoal,
   hip1081.depositServesAsMirrorForPilgrimChurch
     hBody.fatherConverseActive
     hBody.singleDeposit
     (hBody.growthVectorsActive .contemplationAndTheologicalResearch),
   hip1081.divineWellspringIsSourceOfRiches hBody.commonWellspringAndGoal⟩

/--
@provenance ccc_id=75 span=0..410 register=R1_ONTOLOGY
@provenance ccc_id=91 span=0..174 register=R1_ONTOLOGY
@provenance ccc_id=92 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=93 span=0..356 register=R1_ONTOLOGY
@provenance ccc_id=99 span=0..180 register=R1_ONTOLOGY
Entailment of `InBrief99` explicitly requiring `IP-1082` (`NeverCeasingRevelationGiftBridge`).
-/
theorem body_entails_inBrief99
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1082 : NeverCeasingRevelationGiftBridge
      M.sourceOfSavingTruthAndMoralNorm
      M.allFaithfulAnointedBySpirit
      M.wholeBodyCannotErrInBelief
      M.adheresUnfailinglyUnderMagisterium
      M.penetratesAndAppliesInDailyLife
      M.peopleNeverCeasesWelcomePenetrateLiveFromGift) :
    InBrief99 M :=
  ⟨hBody.wholeBodyCannotErr,
   hBody.adheresUnfailingly,
   hBody.penetratesAndApplies,
   hip1082.unfailingAdherenceToNeverCeasingGift
     hBody.sourceOfTruthAndNorm
     hBody.allFaithfulAnointed
     hBody.wholeBodyCannotErr
     hBody.adheresUnfailingly
     hBody.penetratesAndApplies⟩

/--
@provenance ccc_id=85 span=0..405 register=R2_SACRAMENTAL
@provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL
Entailment of `InBrief100` explicitly requiring `IP-1083` (`PetrinePapalTitleBridge`).
-/
theorem body_entails_inBrief100
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1083 : PetrinePapalTitleBridge
      M.bishopsInCommunionWithRomeSuccessorOfPeter
      (M.ecclesial.foundation.petrinePrimacyAndSuccession = true)
      M.popeAndBishopsInCommunionSoleInterpreters) :
    InBrief100 M := by
  have hpet := hBody.ecclesialFoundationValid
  simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hpet
  exact ⟨hBody.soleAuthenticInterpreter,
    hBody.bishopsInCommunionWithRome,
    hip1083.bishopOfRomeIsPope hBody.bishopsInCommunionWithRome hpet.1.1.1.2⟩

/--
@provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL
Master entailment theorem deriving all five *In Brief* summaries (`CCC 96..100`) from
`CanonicalTransmissionBody` (`CCC 74..95`) parameterized explicitly by `IP-1080 .. IP-1083`.
-/
theorem body_entails_transmission_inBrief
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1080 : EndOfTimeParousiaBridge
      M.preservedEntireAcrossGenerations
      M.continuousSuccessionUntilEndOfTime
      M.preservedUntilChristReturnsInGlory)
    (hip1081 : PilgrimMirrorContemplationBridge
      M.fatherConverseActiveThroughSpirit
      M.singleDepositInScriptureAndTradition
      (M.understandingGrowsVector .contemplationAndTheologicalResearch)
      M.commonDivineWellspringAndGoal
      M.pilgrimChurchContemplatesGodAsInMirror
      M.sourceOfAllHerRiches)
    (hip1082 : NeverCeasingRevelationGiftBridge
      M.sourceOfSavingTruthAndMoralNorm
      M.allFaithfulAnointedBySpirit
      M.wholeBodyCannotErrInBelief
      M.adheresUnfailinglyUnderMagisterium
      M.penetratesAndAppliesInDailyLife
      M.peopleNeverCeasesWelcomePenetrateLiveFromGift)
    (hip1083 : PetrinePapalTitleBridge
      M.bishopsInCommunionWithRomeSuccessorOfPeter
      (M.ecclesial.foundation.petrinePrimacyAndSuccession = true)
      M.popeAndBishopsInCommunionSoleInterpreters) :
    TransmissionInBriefPredicates M :=
  { ib96 := body_entails_inBrief96 M hBody hip1080
    ib97 := body_entails_inBrief97 M hBody hip1081
    ib98 := body_directly_entails_inBrief98 M hBody
    ib99 := body_entails_inBrief99 M hBody hip1082
    ib100 := body_entails_inBrief100 M hBody hip1083 }

/-! ## Section 6: Guardrail Theorems (`CCC 74..95`) -/

/--
@provenance ccc_id=82 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=83 span=0..718 register=R2_SACRAMENTAL
@provenance ccc_id=86 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=95 span=0..361 register=R1_ONTOLOGY
Doctrinal guardrails: blocks *sola scriptura* exclusion of Tradition (`82`), blocks
conflating immutable Apostolic Tradition with mutable customs (`83`), blocks
Magisterial supremacy over God's Word (`86`), and preserves triad inseparability (`95`).
-/
theorem transmission_blocks_sola_scriptura_and_magisterial_autonomy
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    ¬ (∀ t : M.RevealedTruth, M.certaintyFromScriptureAlone t) ∧
    ¬ M.certaintyFromScriptureAlone M.traditionAttestedTruth ∧
    M.traditionCarrier ≠ M.scriptureCarrier ∧
    M.apostolicDepositItem ≠ M.localCustomItem ∧
    ¬ M.magisteriumSuperiorToWordOfGod ∧
    M.servantOfWordOfGod ∧
    (∀ c : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent,
      ¬ M.anyComponentStandsAlone c) :=
  ⟨hBody.notAllCertaintyFromScriptureAlone,
   hBody.traditionTruthNotSolelyScriptural,
   hBody.channelsDistinct.1,
   hBody.itemsDistinct,
   hBody.magisteriumNotSuperiorToWord,
   hBody.magisteriumIsServant,
   hBody.noComponentStandsAlone⟩

/--
@provenance ccc_id=83 span=0..718 register=R2_SACRAMENTAL
Separates immutable Apostolic Tradition from all four adaptable local tradition scopes (`83`).
-/
theorem transmission_distinguishes_apostolic_from_local_traditions
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    M.itemScope M.apostolicDepositItem = .apostolicCapitalT ∧
    (M.itemScope M.localCustomItem).isAdaptable = true ∧
    M.itemScope M.localCustomItem ≠ .apostolicCapitalT ∧
    (∀ sc : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope,
      sc.isAdaptable = true → M.localCustomsAdaptableUnderMagisterium sc) :=
  ⟨hBody.itemScopeCapitalT,
   hBody.itemScopeLocalAdaptable,
   FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.apostolicTradition_distinct_from_adaptable
     _ hBody.itemScopeLocalAdaptable,
   hBody.adaptableLocalCustoms⟩

/--
@provenance ccc_id=92 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=94 span=0..623 register=R1_ONTOLOGY
*Sensus fidei* infallibility and threefold authentic growth in understanding (`92, 94`).
-/
theorem transmission_sensusFidei_and_growth
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    M.wholeBodyCannotErrInBelief ∧
    M.understandingGrowsVector .contemplationAndTheologicalResearch ∧
    M.understandingGrowsVector .spiritualRealityExperience ∧
    M.understandingGrowsVector .episcopalSuccessionPreaching :=
  ⟨hBody.wholeBodyCannotErr,
   hBody.growthVectorsActive .contemplationAndTheologicalResearch,
   hBody.growthVectorsActive .spiritualRealityExperience,
   hBody.growthVectorsActive .episcopalSuccessionPreaching⟩

/-! ## Section 7: Dual-Blind Correspondence (`BlindA ↔ Canonical ↔ BlindB`) -/

private inductive AdjTrRevealedTruth where
  | writtenGospelTruth
  | apostolicTraditionTruth
  deriving DecidableEq, Repr, BEq

private inductive AdjTrInterpreter where
  | collegeWithRome
  | privateScholar
  deriving DecidableEq, Repr, BEq

private inductive AdjTrTruthOfFaith where
  | trinityFoundation
  | ecclesialDerivative
  deriving DecidableEq, Repr, BEq

private def adjTrEcclesialCommunion (pf : PetrineEpiscopalFoundation) : EcclesialCommunion where
  Community := Bool
  catholicChurch := true
  separatedCommunity := false
  marks := { isOne := true, isHoly := true, isCatholic := true, isApostolic := true }
  foundation := pf
  hasFullnessOfMeans := fun c => c = true
  hasRealSanctifyingElements := fun _ => True
  inVisiblePetrineCommunion := fun c => c = true
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ _ => trivial
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := trivial
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

private def adjTrFaithfulFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def adjTrDocileIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "receiveApostolicTeaching"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

/-- Project `(M, CanonicalTransmissionBody M)` into Blind Track A's `TransmissionBodyDoctrine`. -/
def toBlindA
    (M : CanonicalTransmissionModel)
    (hBody : CanonicalTransmissionBody M) :
    FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TransmissionBodyDoctrine :=
  let hpet := hBody.ecclesialFoundationValid
  have hpet' :
      M.ecclesial.foundation.builtOnTwelveApostles = true ∧
      M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
      M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
      M.ecclesial.foundation.preservesApostolicDepositOfFaith = true := by
    simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hpet
    exact ⟨hpet.1.1.1.1, hpet.1.1.1.2, hpet.1.1.2, hpet.1.2⟩
  { commission :=
      { RevealedTruth := M.RevealedTruth
        universalSalvificWillToChrist := true
        proclaimedToAllNationsAndPersons := true
        preservedEntireAcrossGenerations := true
        christSumsUpAllRevelation := true
        promisedByProphetsFulfilledByChrist := true
        sourceOfSavingTruthAndMoralNorm := true
        transmittedByMode := M.transmittedByMode
        oralByPreachingExampleInstitutions := hBody.transmittedOrally
        writtenUnderHolySpiritInspiration := hBody.transmittedInWriting
        modesDistinct := by intro h; cases h }
    tradition :=
      { ecclesial := M.ecclesial
        bishopsReceiveApostolicTeachingOffice := true
        continuousSuccessionUntilEndOfTime := true
        traditionDistinctYetJoinedToScripture := true
        perpetuatesDoctrineLifeAndWorship := true
        patristicSayingsWitnessTradition := true
        apostolicPreexistentToWrittenNT := true
        newTestamentAttestsLivingTradition := true
        immutable := M.immutableTradition
        modifiableUnderMagisterium := M.modifiableTradition
        greatTraditionImmutable := hBody.greatTraditionImmutable
        localTraditionsModifiable := hBody.localTraditionsModifiable
        immutableAndModifiableDisjoint := hBody.immutableModifiableDisjoint
        apostolicOrderValid := hpet' }
    deposit :=
      { RevealedTruth := M.RevealedTruth
        scripturalTruth := M.scripturalTruth
        traditionAttestedTruth := M.traditionAttestedTruth
        certaintyFromScriptureAlone := M.certaintyFromScriptureAlone
        honoredWithEqualDevotion := true
        fatherConverseActiveThroughSpirit := true
        commonDivineWellspringAndGoal := true
        makesChristMysteryPresentUntilAgeEnd := true
        scriptureIsGodSpeechWrittenBySpirit := true
        traditionTransmitsEntireEntrustedWord := true
        notAllCertaintyFromScriptureAlone := hBody.notAllCertaintyFromScriptureAlone
        traditionTruthNotSolelyScriptural := hBody.traditionTruthNotSolelyScriptural
        equalDevotionAndReverenceRequired := rfl
        singleDepositInScriptureAndTradition := true
        entrustedToWholeChurchByApostles := true
        harmonyOfBishopsAndFaithful := true }
    magisterium :=
      { Interpreter := M.Interpreter
        Proposition := M.Proposition
        livingMagisterium := M.livingMagisterium
        privateInterpreter := M.privateInterpreter
        interpretersDistinct := hBody.interpretersDistinct
        authenticInterpretationEntrustedTo := M.authenticInterpretationEntrustedTo
        exercisedInNameOfChrist := true
        bishopsInCommunionWithRomeSuccessorOfPeter := true
        soleAuthenticInterpreter := hBody.soleAuthenticInterpreter
        magisteriumHoldsAuthenticOffice := hBody.magisteriumHoldsOffice
        magisteriumSuperiorToWordOfGod := false
        servantOfWordOfGod := true
        magisteriumNotSuperiorToWord := rfl
        magisteriumIsServant := rfl
        proposedAsDivinelyRevealed := M.proposedAsDivinelyRevealed
        drawnFromSingleDeposit := M.drawnFromSingleDeposit
        revealedProposalsDrawnFromDeposit := hBody.proposalsDrawnFromDeposit.1
        faithfulDocilityToPastoralDirectives := true
        christDelegationRuleGrounded := true
        supportsProposalMode := fun _ => true
        definesIrrevocableRevealedDogma := rfl
        proposesDefinitivelyConnectedTruths := rfl }
    sensus :=
      { TruthOfFaith := M.TruthOfFaith
        foundationTruth := M.foundationTruth
        derivativeTruth := M.derivativeTruth
        relationRankToFoundation := M.relationRankToFoundation
        coherentWithinChristMystery := M.coherentWithinChristMystery
        truthsMutuallyCoherent := hBody.truthsMutuallyCoherent
        hierarchyOfTruthsOrdered := hBody.hierarchyOrdered
        allFaithfulAnointedBySpirit := true
        wholeBodyCannotErrInBelief := true
        universalConsentFaithAndMorals := true
        adheresUnfailinglyUnderMagisterium := true
        penetratesAndAppliesInDailyLife := true
        growsViaStudyAndTheologicalResearch := true
        growsViaBelieversSpiritualExperience := true
        growsViaEpiscopalSuccessionPreaching := true
        traditionStands := M.traditionStands
        scriptureStands := M.scriptureStands
        magisteriumStands := M.magisteriumStands
        noneStandsWithoutOthers := hBody.noneStandsWithoutOthers
        contributeEffectivelyToSalvation := true }
    pastoral89 := M.pastoral89PrayerAnchor
    pastoral89Valid := hBody.pastoral89Anchored.2.2.2.1
    preservedUntilChristReturnsInGlory := M.preservedUntilChristReturnsInGlory
    pilgrimChurchContemplatesGodAsInMirror := M.pilgrimChurchContemplatesGodAsInMirror
    sourceOfAllHerRiches := M.sourceOfAllHerRiches
    peopleNeverCeasesWelcomePenetrateLive := M.peopleNeverCeasesWelcomePenetrateLiveFromGift
    petrineHeadCalledPope := true
    bodyConstraintsHold :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }

/-- Project `(M, CanonicalTransmissionBody M)` into Blind Track B's `TransmissionSystem`. -/
def toBlindBSystem
    (M : CanonicalTransmissionModel)
    (hBody : CanonicalTransmissionBody M) :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionSystem where
  petrineEcclesial := M.ecclesial.foundation
  episcopalOrder := M.episcopalOrder
  faithfulFreedom := M.faithfulFreedom
  docileReceptionIntention := M.docileReceptionIntention
  pastoral89 := M.pastoral89
  ChannelCarrier := M.ChannelCarrier
  traditionCarrier := M.traditionCarrier
  scriptureCarrier := M.scriptureCarrier
  magisteriumCarrier := M.magisteriumCarrier
  channelsDistinct := hBody.channelsDistinct
  TraditionItem := M.TraditionItem
  apostolicDepositItem := M.apostolicDepositItem
  localCustomItem := M.localCustomItem
  itemScope := M.itemScope
  itemsDistinct := hBody.itemsDistinct
  godWillsUniversalSalvationInChrist := M.universalSalvificWillInChrist
  revelationArrangedToRemainIntactAcrossAges := M.preservedEntireAcrossGenerations
  christSumsUpAndPromulgatesGospel := M.christSumsUpAllRevelation
  apostlesCommandedPreachGospelSourceOfTruthAndMorals := M.sourceOfSavingTruthAndMoralNorm
  gospelTransmittedOrallyAndInWriting := fun m =>
    match m with
    | .oralPreachingAndInstitutions => M.transmittedByMode .oralPreachingAndInstitutions
    | .inspiredSacredWriting => M.transmittedByMode .spiritInspiredWritings
  bishopsLeftAsApostolicSuccessors := M.bishopsReceiveApostolicTeachingOffice
  unbrokenSuccessionUntilEndOfTime := M.continuousSuccessionUntilEndOfTime
  livingTraditionDistinctYetBoundToScripture := M.traditionDistinctYetJoinedToScripture
  churchPerpetuatesDoctrineLifeWorshipAllGenerations := M.perpetuatesDoctrineLifeAndWorship
  patristicWitnessesAttestLivingTradition := M.patristicSayingsWitnessTradition
  fatherConversesWithBrideThroughWordInSpirit := M.fatherConverseActiveThroughSpirit
  spiritGuidesChurchIntoFullTruth := M.spiritGuidesChurchIntoFullTruth
  scriptureAndTraditionFlowFromOneDivineSource := M.commonDivineWellspringAndGoal
  bothMakeChristMysteryPresentAndFruitful := M.makesChristMysteryPresentUntilAgeEnd
  scriptureIsWrittenSpeechUnderSpiritBreath := M.scriptureIsGodSpeechWrittenBySpirit
  traditionTransmitsWordToSuccessorsForPreaching := M.traditionTransmitsEntireEntrustedWord
  certaintyOfAllTruthsFromScriptureAlone := ∀ t : M.RevealedTruth, M.certaintyFromScriptureAlone t
  scriptureAndTraditionEqualReverence := M.honoredWithEqualDevotion
  apostolicTraditionPrecededWrittenNewTestament := M.apostolicPreexistentToWrittenNT
  localCustomsAdaptableUnderMagisterium := M.localCustomsAdaptableUnderMagisterium
  singleSacredDepositEntrustedToWholeChurch := M.singleDepositInScriptureAndTradition
  harmonyBetweenBishopsAndFaithful := M.harmonyOfBishopsAndFaithful
  magisteriumSoleAuthenticInterpreter :=
    ∀ i : M.Interpreter, M.authenticInterpretationEntrustedTo i → i = M.livingMagisterium
  bishopsInCommunionWithPeterSuccessorBishopOfRome := M.bishopsInCommunionWithRomeSuccessorOfPeter
  magisteriumSuperiorToWordOfGod := M.magisteriumSuperiorToWordOfGod
  magisteriumServantListeningGuardingExpounding := M.servantOfWordOfGod
  proposalsDrawnFromSingleDepositOfFaith := M.proposalsDrawnFromSingleDepositOfFaith
  faithfulReceivePastorsWithDocility := M.faithfulDocilityToPastoralDirectives
  dogmaObligesIrrevocableFaithAssent := M.dogmaObligesIrrevocableFaithAssent
  spiritualLifeAndDogmasOrganicBond := M.spiritualLifeAndDogmasOrganicBond
  hierarchyOfTruthsWithinChristMystery :=
    M.relationRankToFoundation M.foundationTruth ≤ M.relationRankToFoundation M.derivativeTruth
  allFaithfulAnointedBySpiritShareInTruth := M.allFaithfulAnointedBySpirit
  wholeBodyInfallibleInBeliefOnUniversalConsent := M.wholeBodyCannotErrInBelief
  sensusFideiAdheresPenetratesAppliesUnderMagisterium :=
    M.adheresUnfailinglyUnderMagisterium ∧ M.penetratesAndAppliesInDailyLife
  understandingGrowsWithoutNewRevelation := M.understandingGrowsVector
  threeComponentsInseparableUnderOneSpirit := M.threeComponentsInseparableUnderOneSpirit
  anyComponentStandsAlone := M.anyComponentStandsAlone
  apostlesHandedOnUntilChristReturnsInGlory := M.preservedUntilChristReturnsInGlory
  pilgrimChurchContemplatesGodAsInMirror := M.pilgrimChurchContemplatesGodAsInMirror
  sensusFideiNeverCeasesLivingFromRevelationGift := M.peopleNeverCeasesWelcomePenetrateLiveFromGift
  popeAndBishopsInCommunionSoleInterpreters := M.popeAndBishopsInCommunionSoleInterpreters

/-- Canonical Body implies Blind Track B's `TransmissionBody`. -/
theorem canonicalBody_implies_blindB
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M) :
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionBody
      (toBlindBSystem M hBody) :=
  { apostolic :=
      { universalSalvificArrangement := ⟨hBody.universalSalvificWill, hBody.preservedAcrossGenerations⟩
        christGospelCommission := ⟨hBody.christSumsUpRevelation, hBody.sourceOfTruthAndNorm⟩
        twofoldHandingOn := fun m => by
          cases m
          · exact hBody.transmittedOrally
          · exact hBody.transmittedInWriting
        episcopalApostolicSuccession :=
          ⟨hBody.episcopalOrderIsBishop, hBody.bishopsApostolicOffice, hBody.continuousSuccession⟩
        livingTraditionInChurch :=
          ⟨hBody.traditionJoinedToScripture, hBody.perpetuatesDoctrineLifeWorship, hBody.patristicWitness⟩
        ongoingDivineDialogueInSpirit := ⟨hBody.fatherConverseActive, hBody.spiritGuidesIntoTruth⟩ }
    deposit :=
      { oneFountainAndGoal := ⟨hBody.commonWellspringAndGoal, hBody.makesMysteryPresent⟩
        scriptureAndTraditionRoles := ⟨hBody.scriptureIsSpiritWrittenSpeech, hBody.traditionTransmitsWord⟩
        blocksSolaScriptura := ⟨hBody.notAllCertaintyFromScriptureAlone, hBody.equalDevotionReverence⟩
        traditionVsMutableCustoms :=
          ⟨hBody.apostolicPreexistentToNT, hBody.itemScopeCapitalT,
           hBody.itemScopeLocalAdaptable, hBody.adaptableLocalCustoms⟩
        singleDepositAndConspiratio :=
          ⟨hBody.singleDeposit, hBody.harmonyBishopsFaithful, by
            have hpet := hBody.ecclesialFoundationValid
            simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hpet
            exact hpet.1.2⟩ }
    magisterium :=
      { soleAuthenticInterpreter :=
          ⟨hBody.soleAuthenticInterpreter, hBody.bishopsInCommunionWithRome, hBody.ecclesialFoundationValid⟩
        servantOfWordNotSuperior :=
          ⟨hBody.magisteriumNotSuperiorToWord, hBody.magisteriumIsServant,
           hBody.proposalsDrawnFromDeposit.2⟩
        docileReceptionByFaithful :=
          ⟨hBody.faithfulFreedomAuthentic, hBody.docileReceptionSatisfiesChurch, hBody.faithfulDocility⟩
        dogmaticDefinitionAuthority := hBody.dogmaObligesAssent }
    sensusFidei :=
      { pastoralSpiritualBond :=
          ⟨hBody.pastoral89Anchored.1, hBody.pastoral89Anchored.2.1,
           hBody.pastoral89Anchored.2.2.1, hBody.pastoral89Anchored.2.2.2.2⟩
        hierarchyOfTruths := hBody.hierarchyOrdered
        spiritAnointingAllFaithful := hBody.allFaithfulAnointed
        sensusFideiInfallibleInCredendo := hBody.wholeBodyCannotErr
        sensusFideiPenetratesAndApplies := ⟨hBody.adheresUnfailingly, hBody.penetratesAndApplies⟩
        authenticDoctrinalGrowth := hBody.growthVectorsActive
        tripartitePerichoresis := ⟨hBody.threeComponentsInseparable, hBody.noComponentStandsAlone⟩ }
    clusterBlockConsistent := ⟨rfl, rfl⟩ }

/-- Lift Blind Track B's `TransmissionSystem` into `CanonicalTransmissionModel`. -/
def blindBToCanonical
    (S : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionSystem) :
    CanonicalTransmissionModel where
  ecclesial := adjTrEcclesialCommunion S.petrineEcclesial
  episcopalOrder := S.episcopalOrder
  faithfulFreedom := S.faithfulFreedom
  docileReceptionIntention := S.docileReceptionIntention
  pastoral89 := S.pastoral89
  pastoral89PrayerAnchor := adjLiturgicalAnchor_89
  RevealedTruth := AdjTrRevealedTruth
  scripturalTruth := .writtenGospelTruth
  traditionAttestedTruth := .apostolicTraditionTruth
  certaintyFromScriptureAlone := fun t =>
    match t with
    | .writtenGospelTruth => True
    | .apostolicTraditionTruth => S.certaintyOfAllTruthsFromScriptureAlone
  ChannelCarrier := S.ChannelCarrier
  traditionCarrier := S.traditionCarrier
  scriptureCarrier := S.scriptureCarrier
  magisteriumCarrier := S.magisteriumCarrier
  TraditionItem := S.TraditionItem
  apostolicDepositItem := S.apostolicDepositItem
  localCustomItem := S.localCustomItem
  itemScope := S.itemScope
  Interpreter := AdjTrInterpreter
  livingMagisterium := .collegeWithRome
  privateInterpreter := .privateScholar
  authenticInterpretationEntrustedTo := fun i =>
    i = .collegeWithRome ∧ S.magisteriumSoleAuthenticInterpreter
  Proposition := Bool
  proposedAsDivinelyRevealed := fun b => b = true
  drawnFromSingleDeposit := fun b => b = true ∧ S.proposalsDrawnFromSingleDepositOfFaith
  TruthOfFaith := AdjTrTruthOfFaith
  foundationTruth := .trinityFoundation
  derivativeTruth := .ecclesialDerivative
  relationRankToFoundation := fun t =>
    match t with
    | .trinityFoundation => 0
    | .ecclesialDerivative => 1
  coherentWithinChristMystery := fun _ _ => S.hierarchyOfTruthsWithinChristMystery
  universalSalvificWillInChrist := S.godWillsUniversalSalvationInChrist
  proclaimedToAllNationsAndPersons := S.godWillsUniversalSalvationInChrist
  preservedEntireAcrossGenerations := S.revelationArrangedToRemainIntactAcrossAges
  christSumsUpAllRevelation := S.christSumsUpAndPromulgatesGospel
  promisedByProphetsFulfilledByChrist := S.christSumsUpAndPromulgatesGospel
  sourceOfSavingTruthAndMoralNorm := S.apostlesCommandedPreachGospelSourceOfTruthAndMorals
  transmittedByMode := fun m =>
    match m with
    | .oralPreachingAndInstitutions =>
      S.gospelTransmittedOrallyAndInWriting .oralPreachingAndInstitutions
    | .spiritInspiredWritings =>
      S.gospelTransmittedOrallyAndInWriting .inspiredSacredWriting
  bishopsReceiveApostolicTeachingOffice := S.bishopsLeftAsApostolicSuccessors
  continuousSuccessionUntilEndOfTime := S.unbrokenSuccessionUntilEndOfTime
  traditionDistinctYetJoinedToScripture := S.livingTraditionDistinctYetBoundToScripture
  perpetuatesDoctrineLifeAndWorship := S.churchPerpetuatesDoctrineLifeWorshipAllGenerations
  patristicSayingsWitnessTradition := S.patristicWitnessesAttestLivingTradition
  apostolicPreexistentToWrittenNT := S.apostolicTraditionPrecededWrittenNewTestament
  newTestamentAttestsLivingTradition := S.apostolicTraditionPrecededWrittenNewTestament
  immutableTradition := fun k => k = .apostolicGreatTradition
  modifiableTradition := fun k => k = .localAdaptableTradition
  localCustomsAdaptableUnderMagisterium := S.localCustomsAdaptableUnderMagisterium
  fatherConverseActiveThroughSpirit := S.fatherConversesWithBrideThroughWordInSpirit
  spiritGuidesChurchIntoFullTruth := S.spiritGuidesChurchIntoFullTruth
  commonDivineWellspringAndGoal := S.scriptureAndTraditionFlowFromOneDivineSource
  makesChristMysteryPresentUntilAgeEnd := S.bothMakeChristMysteryPresentAndFruitful
  scriptureIsGodSpeechWrittenBySpirit := S.scriptureIsWrittenSpeechUnderSpiritBreath
  traditionTransmitsEntireEntrustedWord := S.traditionTransmitsWordToSuccessorsForPreaching
  honoredWithEqualDevotion := S.scriptureAndTraditionEqualReverence
  singleDepositInScriptureAndTradition := S.singleSacredDepositEntrustedToWholeChurch
  entrustedToWholeChurchByApostles := S.singleSacredDepositEntrustedToWholeChurch
  harmonyOfBishopsAndFaithful := S.harmonyBetweenBishopsAndFaithful
  exercisedInNameOfChrist := S.magisteriumSoleAuthenticInterpreter
  bishopsInCommunionWithRomeSuccessorOfPeter := S.bishopsInCommunionWithPeterSuccessorBishopOfRome
  magisteriumSuperiorToWordOfGod := S.magisteriumSuperiorToWordOfGod
  servantOfWordOfGod := S.magisteriumServantListeningGuardingExpounding
  proposalsDrawnFromSingleDepositOfFaith := S.proposalsDrawnFromSingleDepositOfFaith
  faithfulDocilityToPastoralDirectives := S.faithfulReceivePastorsWithDocility
  christDelegationRuleGrounded := S.faithfulReceivePastorsWithDocility
  dogmaObligesIrrevocableFaithAssent := S.dogmaObligesIrrevocableFaithAssent
  spiritualLifeAndDogmasOrganicBond := S.spiritualLifeAndDogmasOrganicBond
  allFaithfulAnointedBySpirit := S.allFaithfulAnointedBySpiritShareInTruth
  wholeBodyCannotErrInBelief := S.wholeBodyInfallibleInBeliefOnUniversalConsent
  universalConsentFaithAndMorals := S.wholeBodyInfallibleInBeliefOnUniversalConsent
  adheresUnfailinglyUnderMagisterium := S.sensusFideiAdheresPenetratesAppliesUnderMagisterium
  penetratesAndAppliesInDailyLife := S.sensusFideiAdheresPenetratesAppliesUnderMagisterium
  understandingGrowsVector := S.understandingGrowsWithoutNewRevelation
  threeComponentsInseparableUnderOneSpirit := S.threeComponentsInseparableUnderOneSpirit
  traditionStands := S.threeComponentsInseparableUnderOneSpirit
  scriptureStands := S.threeComponentsInseparableUnderOneSpirit
  magisteriumStands := S.threeComponentsInseparableUnderOneSpirit
  anyComponentStandsAlone := S.anyComponentStandsAlone
  contributeEffectivelyToSalvation := S.threeComponentsInseparableUnderOneSpirit
  preservedUntilChristReturnsInGlory := S.apostlesHandedOnUntilChristReturnsInGlory
  pilgrimChurchContemplatesGodAsInMirror := S.pilgrimChurchContemplatesGodAsInMirror
  sourceOfAllHerRiches := S.scriptureAndTraditionFlowFromOneDivineSource
  peopleNeverCeasesWelcomePenetrateLiveFromGift := S.sensusFideiNeverCeasesLivingFromRevelationGift
  popeAndBishopsInCommunionSoleInterpreters := S.popeAndBishopsInCommunionSoleInterpreters

theorem blindB_implies_canonicalBody
    (S : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionSystem)
    (hB : FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionBody S) :
    CanonicalTransmissionBody (blindBToCanonical S) :=
  { channelsDistinct := S.channelsDistinct
    itemsDistinct := S.itemsDistinct
    interpretersDistinct := by intro h; cases h
    universalSalvificWill := hB.apostolic.universalSalvificArrangement.1
    proclaimedToAllNations := hB.apostolic.universalSalvificArrangement.1
    preservedAcrossGenerations := hB.apostolic.universalSalvificArrangement.2
    christSumsUpRevelation := hB.apostolic.christGospelCommission.1
    promisedAndFulfilled := hB.apostolic.christGospelCommission.1
    sourceOfTruthAndNorm := hB.apostolic.christGospelCommission.2
    transmittedOrally := hB.apostolic.twofoldHandingOn .oralPreachingAndInstitutions
    transmittedInWriting := hB.apostolic.twofoldHandingOn .inspiredSacredWriting
    episcopalOrderIsBishop := hB.apostolic.episcopalApostolicSuccession.1
    bishopsApostolicOffice := hB.apostolic.episcopalApostolicSuccession.2.1
    continuousSuccession := hB.apostolic.episcopalApostolicSuccession.2.2
    ecclesialFoundationValid := hB.magisterium.soleAuthenticInterpreter.2.2
    traditionJoinedToScripture := hB.apostolic.livingTraditionInChurch.1
    perpetuatesDoctrineLifeWorship := hB.apostolic.livingTraditionInChurch.2.1
    patristicWitness := hB.apostolic.livingTraditionInChurch.2.2
    apostolicPreexistentToNT := hB.deposit.traditionVsMutableCustoms.1
    ntAttestsLivingTradition := hB.deposit.traditionVsMutableCustoms.1
    greatTraditionImmutable := rfl
    localTraditionsModifiable := rfl
    immutableModifiableDisjoint := fun k ⟨h1, h2⟩ => by rw [h1] at h2; cases h2
    itemScopeCapitalT := hB.deposit.traditionVsMutableCustoms.2.1
    itemScopeLocalAdaptable := hB.deposit.traditionVsMutableCustoms.2.2.1
    adaptableLocalCustoms := hB.deposit.traditionVsMutableCustoms.2.2.2
    fatherConverseActive := hB.apostolic.ongoingDivineDialogueInSpirit.1
    spiritGuidesIntoTruth := hB.apostolic.ongoingDivineDialogueInSpirit.2
    commonWellspringAndGoal := hB.deposit.oneFountainAndGoal.1
    makesMysteryPresent := hB.deposit.oneFountainAndGoal.2
    scriptureIsSpiritWrittenSpeech := hB.deposit.scriptureAndTraditionRoles.1
    traditionTransmitsWord := hB.deposit.scriptureAndTraditionRoles.2
    notAllCertaintyFromScriptureAlone := fun hall =>
      hB.deposit.blocksSolaScriptura.1 (hall .apostolicTraditionTruth)
    traditionTruthNotSolelyScriptural := hB.deposit.blocksSolaScriptura.1
    equalDevotionReverence := hB.deposit.blocksSolaScriptura.2
    singleDeposit := hB.deposit.singleDepositAndConspiratio.1
    entrustedToWholeChurch := hB.deposit.singleDepositAndConspiratio.1
    harmonyBishopsFaithful := hB.deposit.singleDepositAndConspiratio.2.1
    exercisedInNameOfChrist := hB.magisterium.soleAuthenticInterpreter.1
    bishopsInCommunionWithRome := hB.magisterium.soleAuthenticInterpreter.2.1
    soleAuthenticInterpreter := fun _ hi => hi.1
    magisteriumHoldsOffice := ⟨rfl, hB.magisterium.soleAuthenticInterpreter.1⟩
    magisteriumNotSuperiorToWord := hB.magisterium.servantOfWordNotSuperior.1
    magisteriumIsServant := hB.magisterium.servantOfWordNotSuperior.2.1
    proposalsDrawnFromDeposit :=
      ⟨fun _ hp => ⟨hp, hB.magisterium.servantOfWordNotSuperior.2.2⟩,
       hB.magisterium.servantOfWordNotSuperior.2.2⟩
    faithfulFreedomAuthentic := hB.magisterium.docileReceptionByFaithful.1
    docileReceptionSatisfiesChurch := hB.magisterium.docileReceptionByFaithful.2.1
    faithfulDocility := hB.magisterium.docileReceptionByFaithful.2.2
    christDelegationGrounded := hB.magisterium.docileReceptionByFaithful.2.2
    dogmaObligesAssent := hB.magisterium.dogmaticDefinitionAuthority
    pastoral89Anchored :=
      ⟨hB.sensusFidei.pastoralSpiritualBond.1,
       hB.sensusFidei.pastoralSpiritualBond.2.1,
       hB.sensusFidei.pastoralSpiritualBond.2.2.1,
       rfl,
       hB.sensusFidei.pastoralSpiritualBond.2.2.2⟩
    truthsMutuallyCoherent := fun _ _ => hB.sensusFidei.hierarchyOfTruths
    hierarchyOrdered := Nat.zero_le 1
    allFaithfulAnointed := hB.sensusFidei.spiritAnointingAllFaithful
    wholeBodyCannotErr := hB.sensusFidei.sensusFideiInfallibleInCredendo
    universalConsent := hB.sensusFidei.sensusFideiInfallibleInCredendo
    adheresUnfailingly := hB.sensusFidei.sensusFideiPenetratesAndApplies
    penetratesAndApplies := hB.sensusFidei.sensusFideiPenetratesAndApplies
    growthVectorsActive := hB.sensusFidei.authenticDoctrinalGrowth
    threeComponentsInseparable := hB.sensusFidei.tripartitePerichoresis.1
    noneStandsWithoutOthers :=
      ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩
    noComponentStandsAlone := hB.sensusFidei.tripartitePerichoresis.2
    contributeToSalvation := hB.sensusFidei.tripartitePerichoresis.1 }

/-- Lift Blind Track A's `TransmissionBodyDoctrine` into `CanonicalTransmissionModel`. -/
def blindAToCanonical
    (A : FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TransmissionBodyDoctrine) :
    CanonicalTransmissionModel where
  ecclesial := A.tradition.ecclesial
  episcopalOrder := .bishop
  faithfulFreedom := adjTrFaithfulFreedom
  docileReceptionIntention := adjTrDocileIntention
  pastoral89 := A.pastoral89.anchor
  pastoral89PrayerAnchor := A.pastoral89
  RevealedTruth := A.deposit.RevealedTruth
  scripturalTruth := A.deposit.scripturalTruth
  traditionAttestedTruth := A.deposit.traditionAttestedTruth
  certaintyFromScriptureAlone := A.deposit.certaintyFromScriptureAlone
  ChannelCarrier := FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent
  traditionCarrier := .sacredTradition
  scriptureCarrier := .sacredScripture
  magisteriumCarrier := .churchMagisterium
  TraditionItem := FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.EcclesialTraditionScope
  apostolicDepositItem := .apostolicCapitalT
  localCustomItem := .localLiturgical
  itemScope := id
  Interpreter := A.magisterium.Interpreter
  livingMagisterium := A.magisterium.livingMagisterium
  privateInterpreter := A.magisterium.privateInterpreter
  authenticInterpretationEntrustedTo := A.magisterium.authenticInterpretationEntrustedTo
  Proposition := A.magisterium.Proposition
  proposedAsDivinelyRevealed := A.magisterium.proposedAsDivinelyRevealed
  drawnFromSingleDeposit := A.magisterium.drawnFromSingleDeposit
  TruthOfFaith := A.sensus.TruthOfFaith
  foundationTruth := A.sensus.foundationTruth
  derivativeTruth := A.sensus.derivativeTruth
  relationRankToFoundation := A.sensus.relationRankToFoundation
  coherentWithinChristMystery := A.sensus.coherentWithinChristMystery
  universalSalvificWillInChrist := A.commission.universalSalvificWillToChrist = true
  proclaimedToAllNationsAndPersons := A.commission.proclaimedToAllNationsAndPersons = true
  preservedEntireAcrossGenerations := A.commission.preservedEntireAcrossGenerations = true
  christSumsUpAllRevelation := A.commission.christSumsUpAllRevelation = true
  promisedByProphetsFulfilledByChrist := A.commission.promisedByProphetsFulfilledByChrist = true
  sourceOfSavingTruthAndMoralNorm := A.commission.sourceOfSavingTruthAndMoralNorm = true
  transmittedByMode := A.commission.transmittedByMode
  bishopsReceiveApostolicTeachingOffice := A.tradition.bishopsReceiveApostolicTeachingOffice = true
  continuousSuccessionUntilEndOfTime := A.tradition.continuousSuccessionUntilEndOfTime = true
  traditionDistinctYetJoinedToScripture := A.tradition.traditionDistinctYetJoinedToScripture = true
  perpetuatesDoctrineLifeAndWorship := A.tradition.perpetuatesDoctrineLifeAndWorship = true
  patristicSayingsWitnessTradition := A.tradition.patristicSayingsWitnessTradition = true
  apostolicPreexistentToWrittenNT := A.tradition.apostolicPreexistentToWrittenNT = true
  newTestamentAttestsLivingTradition := A.tradition.newTestamentAttestsLivingTradition = true
  immutableTradition := A.tradition.immutable
  modifiableTradition := A.tradition.modifiableUnderMagisterium
  localCustomsAdaptableUnderMagisterium := fun sc => sc.isAdaptable = true
  fatherConverseActiveThroughSpirit := A.deposit.fatherConverseActiveThroughSpirit = true
  spiritGuidesChurchIntoFullTruth := A.deposit.fatherConverseActiveThroughSpirit = true
  commonDivineWellspringAndGoal := A.deposit.commonDivineWellspringAndGoal = true
  makesChristMysteryPresentUntilAgeEnd := A.deposit.makesChristMysteryPresentUntilAgeEnd = true
  scriptureIsGodSpeechWrittenBySpirit := A.deposit.scriptureIsGodSpeechWrittenBySpirit = true
  traditionTransmitsEntireEntrustedWord := A.deposit.traditionTransmitsEntireEntrustedWord = true
  honoredWithEqualDevotion := A.deposit.honoredWithEqualDevotion = true
  singleDepositInScriptureAndTradition := A.deposit.singleDepositInScriptureAndTradition = true
  entrustedToWholeChurchByApostles := A.deposit.entrustedToWholeChurchByApostles = true
  harmonyOfBishopsAndFaithful := A.deposit.harmonyOfBishopsAndFaithful = true
  exercisedInNameOfChrist := A.magisterium.exercisedInNameOfChrist = true
  bishopsInCommunionWithRomeSuccessorOfPeter :=
    A.magisterium.bishopsInCommunionWithRomeSuccessorOfPeter = true
  magisteriumSuperiorToWordOfGod := A.magisterium.magisteriumSuperiorToWordOfGod = true
  servantOfWordOfGod := A.magisterium.servantOfWordOfGod = true
  proposalsDrawnFromSingleDepositOfFaith :=
    ∀ p : A.magisterium.Proposition,
      A.magisterium.proposedAsDivinelyRevealed p → A.magisterium.drawnFromSingleDeposit p
  faithfulDocilityToPastoralDirectives := A.magisterium.faithfulDocilityToPastoralDirectives = true
  christDelegationRuleGrounded := A.magisterium.christDelegationRuleGrounded = true
  dogmaObligesIrrevocableFaithAssent := fun k =>
    match k with
    | .directlyContainedInRevelation =>
      A.magisterium.supportsProposalMode .revealedTruthIrrevocableFaith = true
    | .necessarilyConnectedToRevelation =>
      A.magisterium.supportsProposalMode .definitivelyConnectedTruth = true
  spiritualLifeAndDogmasOrganicBond := A.pastoral89.anchor.node.cccId = 89
  allFaithfulAnointedBySpirit := A.sensus.allFaithfulAnointedBySpirit = true
  wholeBodyCannotErrInBelief := A.sensus.wholeBodyCannotErrInBelief = true
  universalConsentFaithAndMorals := A.sensus.universalConsentFaithAndMorals = true
  adheresUnfailinglyUnderMagisterium := A.sensus.adheresUnfailinglyUnderMagisterium = true
  penetratesAndAppliesInDailyLife := A.sensus.penetratesAndAppliesInDailyLife = true
  understandingGrowsVector := fun v =>
    match v with
    | .contemplationAndTheologicalResearch => A.sensus.growsViaStudyAndTheologicalResearch = true
    | .spiritualRealityExperience => A.sensus.growsViaBelieversSpiritualExperience = true
    | .episcopalSuccessionPreaching => A.sensus.growsViaEpiscopalSuccessionPreaching = true
  threeComponentsInseparableUnderOneSpirit :=
    (A.sensus.traditionStands → A.sensus.scriptureStands ∧ A.sensus.magisteriumStands) ∧
    (A.sensus.scriptureStands → A.sensus.traditionStands ∧ A.sensus.magisteriumStands) ∧
    (A.sensus.magisteriumStands → A.sensus.traditionStands ∧ A.sensus.scriptureStands)
  traditionStands := A.sensus.traditionStands
  scriptureStands := A.sensus.scriptureStands
  magisteriumStands := A.sensus.magisteriumStands
  anyComponentStandsAlone := fun _ =>
    FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.TransmissionComponent.sacredTradition =
      .sacredScripture
  contributeEffectivelyToSalvation := A.sensus.contributeEffectivelyToSalvation = true
  preservedUntilChristReturnsInGlory := A.preservedUntilChristReturnsInGlory
  pilgrimChurchContemplatesGodAsInMirror := A.pilgrimChurchContemplatesGodAsInMirror
  sourceOfAllHerRiches := A.sourceOfAllHerRiches
  peopleNeverCeasesWelcomePenetrateLiveFromGift := A.peopleNeverCeasesWelcomePenetrateLive
  popeAndBishopsInCommunionSoleInterpreters := A.petrineHeadCalledPope = true

/-- Unbundled `Bool` predicates present on `BlindA`'s fields outside `bodyConstraintsHold`. -/
def BlindAUnbundledBodyFlags
    (A : FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TransmissionBodyDoctrine) : Prop :=
  A.tradition.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧
  A.pastoral89.anchor.span.spanEnd = 278 ∧
  A.commission.promisedByProphetsFulfilledByChrist = true ∧
  A.commission.sourceOfSavingTruthAndMoralNorm = true ∧
  A.tradition.patristicSayingsWitnessTradition = true ∧
  A.tradition.apostolicPreexistentToWrittenNT = true ∧
  A.tradition.newTestamentAttestsLivingTradition = true ∧
  A.deposit.fatherConverseActiveThroughSpirit = true ∧
  A.deposit.makesChristMysteryPresentUntilAgeEnd = true ∧
  A.deposit.scriptureIsGodSpeechWrittenBySpirit = true ∧
  A.deposit.traditionTransmitsEntireEntrustedWord = true ∧
  A.deposit.harmonyOfBishopsAndFaithful = true ∧
  A.magisterium.christDelegationRuleGrounded = true ∧
  A.sensus.universalConsentFaithAndMorals = true

theorem blindA_implies_canonicalBody
    (A : FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.TransmissionBodyDoctrine)
    (hUnbundled : BlindAUnbundledBodyFlags A) :
    CanonicalTransmissionBody (blindAToCanonical A) :=
  { channelsDistinct := by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
    itemsDistinct := by intro h; cases h
    interpretersDistinct := A.magisterium.interpretersDistinct
    universalSalvificWill := A.bodyConstraintsHold.1
    proclaimedToAllNations := A.bodyConstraintsHold.2.1
    preservedAcrossGenerations := A.bodyConstraintsHold.2.2.1
    christSumsUpRevelation := A.bodyConstraintsHold.2.2.2.1
    promisedAndFulfilled := hUnbundled.2.2.1
    sourceOfTruthAndNorm := hUnbundled.2.2.2.1
    transmittedOrally := A.commission.oralByPreachingExampleInstitutions
    transmittedInWriting := A.commission.writtenUnderHolySpiritInspiration
    episcopalOrderIsBishop := rfl
    bishopsApostolicOffice := A.bodyConstraintsHold.2.2.2.2.1
    continuousSuccession := A.bodyConstraintsHold.2.2.2.2.2.1
    ecclesialFoundationValid := by
      simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true]
      exact ⟨⟨⟨⟨A.tradition.apostolicOrderValid.1, A.tradition.apostolicOrderValid.2.1⟩,
        A.tradition.apostolicOrderValid.2.2.1⟩, A.tradition.apostolicOrderValid.2.2.2⟩,
        hUnbundled.1⟩
    traditionJoinedToScripture := A.bodyConstraintsHold.2.2.2.2.2.2.1
    perpetuatesDoctrineLifeWorship := A.bodyConstraintsHold.2.2.2.2.2.2.2.1
    patristicWitness := hUnbundled.2.2.2.2.1
    apostolicPreexistentToNT := hUnbundled.2.2.2.2.2.1
    ntAttestsLivingTradition := hUnbundled.2.2.2.2.2.2.1
    greatTraditionImmutable := A.tradition.greatTraditionImmutable
    localTraditionsModifiable := A.tradition.localTraditionsModifiable
    immutableModifiableDisjoint := A.tradition.immutableAndModifiableDisjoint
    itemScopeCapitalT := rfl
    itemScopeLocalAdaptable := rfl
    adaptableLocalCustoms := fun _ had => had
    fatherConverseActive := hUnbundled.2.2.2.2.2.2.2.1
    spiritGuidesIntoTruth := hUnbundled.2.2.2.2.2.2.2.1
    commonWellspringAndGoal := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.1
    makesMysteryPresent := hUnbundled.2.2.2.2.2.2.2.2.1
    scriptureIsSpiritWrittenSpeech := hUnbundled.2.2.2.2.2.2.2.2.2.1
    traditionTransmitsWord := hUnbundled.2.2.2.2.2.2.2.2.2.2.1
    notAllCertaintyFromScriptureAlone := A.deposit.notAllCertaintyFromScriptureAlone
    traditionTruthNotSolelyScriptural := A.deposit.traditionTruthNotSolelyScriptural
    equalDevotionReverence := A.deposit.equalDevotionAndReverenceRequired
    singleDeposit := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.1
    entrustedToWholeChurch := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.1
    harmonyBishopsFaithful := hUnbundled.2.2.2.2.2.2.2.2.2.2.2.1
    exercisedInNameOfChrist := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.1
    bishopsInCommunionWithRome := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.1
    soleAuthenticInterpreter := A.magisterium.soleAuthenticInterpreter
    magisteriumHoldsOffice := A.magisterium.magisteriumHoldsAuthenticOffice
    magisteriumNotSuperiorToWord := by
      intro hsup
      change A.magisterium.magisteriumSuperiorToWordOfGod = true at hsup
      rw [A.magisterium.magisteriumNotSuperiorToWord] at hsup
      cases hsup
    magisteriumIsServant := A.magisterium.magisteriumIsServant
    proposalsDrawnFromDeposit :=
      ⟨A.magisterium.revealedProposalsDrawnFromDeposit, A.magisterium.revealedProposalsDrawnFromDeposit⟩
    faithfulFreedomAuthentic := rfl
    docileReceptionSatisfiesChurch := rfl
    faithfulDocility := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    christDelegationGrounded := hUnbundled.2.2.2.2.2.2.2.2.2.2.2.2.1
    dogmaObligesAssent := fun k => by
      cases k
      · exact A.magisterium.definesIrrevocableRevealedDogma
      · exact A.magisterium.proposesDefinitivelyConnectedTruths
    pastoral89Anchored :=
      ⟨A.pastoral89Valid, A.pastoral89.anchor.isPastoral, hUnbundled.2.1,
       A.pastoral89Valid, A.pastoral89Valid⟩
    truthsMutuallyCoherent := A.sensus.truthsMutuallyCoherent
    hierarchyOrdered := A.sensus.hierarchyOfTruthsOrdered
    allFaithfulAnointed := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    wholeBodyCannotErr := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    universalConsent := hUnbundled.2.2.2.2.2.2.2.2.2.2.2.2.2
    adheresUnfailingly := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    penetratesAndApplies := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    growthVectorsActive := fun v => by
      cases v
      · exact A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    threeComponentsInseparable := A.sensus.noneStandsWithoutOthers
    noneStandsWithoutOthers := A.sensus.noneStandsWithoutOthers
    noComponentStandsAlone := fun _ h => by cases h
    contributeToSalvation := A.bodyConstraintsHold.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

/--
@provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL
Pairwise `↔` equivalence across all five *In Brief* propositions (`CCC 96..100`)
between `Canonical` and `BlindA` (under `CanonicalTransmissionBody` and
`popeAndBishopsInCommunionSoleInterpreters`).
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1083 : PetrinePapalTitleBridge
      M.bishopsInCommunionWithRomeSuccessorOfPeter
      (M.ecclesial.foundation.petrinePrimacyAndSuccession = true)
      M.popeAndBishopsInCommunionSoleInterpreters) :
    (InBrief96 M ↔ FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief96 (toBlindA M hBody)) ∧
    (InBrief97 M ↔ FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief97 (toBlindA M hBody)) ∧
    (InBrief98 M ↔ FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief98 (toBlindA M hBody)) ∧
    (InBrief99 M ↔ FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief99 (toBlindA M hBody)) ∧
    (InBrief100 M ↔ FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief100 (toBlindA M hBody)) := by
  have hpet := hBody.ecclesialFoundationValid
  simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hpet
  have hpope : M.popeAndBishopsInCommunionSoleInterpreters :=
    hip1083.bishopOfRomeIsPope hBody.bishopsInCommunionWithRome hpet.1.1.1.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.1⟩, ⟨rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨h.apostolicPreachingAndWritingUnderSpirit.1,
        h.apostolicPreachingAndWritingUnderSpirit.2,
        hBody.preservedAcrossGenerations,
        h.handedOnToAllGenerationsUntilParousia.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
    · intro h
      exact ⟨hBody.singleDeposit, hBody.commonWellspringAndGoal,
        h.pilgrimChurchContemplatesGodSourceOfRiches.1,
        h.pilgrimChurchContemplatesGodSourceOfRiches.2⟩
  · constructor
    · intro _; exact ⟨⟨rfl, rfl⟩⟩
    · intro _; exact ⟨hBody.perpetuatesDoctrineLifeWorship, hBody.continuousSuccession⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, rfl, h.2.2.2⟩⟩
    · intro h
      exact ⟨hBody.wholeBodyCannotErr, hBody.adheresUnfailingly, hBody.penetratesAndApplies,
        h.sensusFideiAdheresPenetratesLivesWithoutCeasing.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, rfl, rfl⟩⟩
    · intro h; exact ⟨h.soleAuthenticMagisteriumPopeAndBishops.1, hBody.bishopsInCommunionWithRome, hpope⟩

/--
@provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL
Pairwise `↔` equivalence across all five *In Brief* propositions (`CCC 96..100`)
between `Canonical` and `BlindB` (using `IP-1081` for the `97` source-of-riches clause).
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1081 : PilgrimMirrorContemplationBridge
      M.fatherConverseActiveThroughSpirit
      M.singleDepositInScriptureAndTradition
      (M.understandingGrowsVector .contemplationAndTheologicalResearch)
      M.commonDivineWellspringAndGoal
      M.pilgrimChurchContemplatesGodAsInMirror
      M.sourceOfAllHerRiches) :
    (InBrief96 M ↔ FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief96 (toBlindBSystem M hBody)) ∧
    (InBrief97 M ↔ FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief97 (toBlindBSystem M hBody)) ∧
    (InBrief98 M ↔ FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief98 (toBlindBSystem M hBody)) ∧
    (InBrief99 M ↔ FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief99 (toBlindBSystem M hBody)) ∧
    (InBrief100 M ↔ FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief100 (toBlindBSystem M hBody)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2.2⟩
    · intro h; exact ⟨h.1, h.2.1, hBody.preservedAcrossGenerations, h.2.2⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro h
      exact ⟨h.1, h.2.1, h.2.2,
        hip1081.divineWellspringIsSourceOfRiches hBody.commonWellspringAndGoal⟩
  · constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, hBody.continuousSuccession⟩
  · constructor
    · intro h; exact ⟨h.1, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩
    · intro h; exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.2⟩
    · intro h; exact ⟨h.1, hBody.bishopsInCommunionWithRome, h.2⟩

/--
@provenance ccc_id=96 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=100 span=0..177 register=R2_SACRAMENTAL
Direct `BlindA ↔ BlindB` equivalence across all five *In Brief* propositions (`CCC 96..100`)
mediated by `CanonicalTransmissionModel`.
-/
theorem blindA_inBrief_iff_blindB
    (M : CanonicalTransmissionModel) (hBody : CanonicalTransmissionBody M)
    (hip1081 : PilgrimMirrorContemplationBridge
      M.fatherConverseActiveThroughSpirit
      M.singleDepositInScriptureAndTradition
      (M.understandingGrowsVector .contemplationAndTheologicalResearch)
      M.commonDivineWellspringAndGoal
      M.pilgrimChurchContemplatesGodAsInMirror
      M.sourceOfAllHerRiches)
    (hip1083 : PetrinePapalTitleBridge
      M.bishopsInCommunionWithRomeSuccessorOfPeter
      (M.ecclesial.foundation.petrinePrimacyAndSuccession = true)
      M.popeAndBishopsInCommunionSoleInterpreters) :
    (FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief96 (toBlindA M hBody) ↔
       FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief96 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief97 (toBlindA M hBody) ↔
       FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief97 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief98 (toBlindA M hBody) ↔
       FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief98 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief99 (toBlindA M hBody) ↔
       FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief99 (toBlindBSystem M hBody)) ∧
    (FormalCCC.BlindA.Pillar1.TransmissionOfRevelation.InBrief100 (toBlindA M hBody) ↔
       FormalCCC.BlindB.Pillar1.TransmissionOfRevelation.InBrief100 (toBlindBSystem M hBody)) :=
  let hA := canonical_inBrief_iff_blindA M hBody hip1083
  let hB := canonical_inBrief_iff_blindB M hBody hip1081
  ⟨hA.1.symm.trans hB.1,
   hA.2.1.symm.trans hB.2.1,
   hA.2.2.1.symm.trans hB.2.2.1,
   hA.2.2.2.1.symm.trans hB.2.2.2.1,
   hA.2.2.2.2.symm.trans hB.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.TransmissionOfRevelation
