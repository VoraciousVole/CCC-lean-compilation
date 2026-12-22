import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.ImplicitPremises.Pillar2.LiturgyWorkOfTrinity
import FormalCCC.Adjudicated.Pillar2.LiturgyWorkOfTrinity

/-!
Constructive non-trivial `Ω₀` model witness, *In Brief* `B34` bridge instantiation,
unbridged non-redundancy countermodels, and `= rfl` projection theorems for Cluster
`P2_02_LiturgyWorkOfTrinity` (`CCC 1077..1112`, Tier 1).

Verifies:
1. All 4 structures declared in `FormalCCC.Adjudicated.Pillar2.LiturgyWorkOfTrinity`
   (`CanonicalLiturgyWorkOfTrinityModel`, `CanonicalLiturgyWorkOfTrinityBody`,
   `LiturgyWorkOfTrinityInBriefPredicates`, `LiturgyWorkOfTrinityBridges`) are
   instantiated over the shared concrete universe `Ω₀` (`T2-F12-05`).
2. Shared singletons (`trinity`, `analogical`, `hypostaticUnion`, `ecclesial`,
   `eschatology`, `trinitarianLiturgy`), `Person`, `personHasSanctifyingGrace`,
   `personIsBaptized`, and `exemplarSacramentCfg` project directly from `Ω₀` by `= rfl`,
   witnessed in top-level theorem `liturgyWorkOfTrinity_projects_omega0_rfl`.
3. `personHasSanctifyingGrace` reads `(Ω₀.personLedger p).hasSanctifyingGrace = true`
   (never `isBaptized`), distinguishing the disposed sample (`⟨.adultConvert, .baptizedInGrace⟩`)
   from the baptized-but-undisposed sample (`Ω₀.stepAct ... .calumnyAct = ⟨.adultConvert, .baptizedMortalSinCharacterIntact⟩`)
   on the identical persistent `CanonicalPersonId`.
4. Three strict non-triviality witness theorems (`WIT-1680..WIT-1682`) verify multi-element
   carrier separation and non-collapse across blessing polarities, Paschal vs. ordinary
   events, repeated celebrations, Passover orientations, apostolic stages, five presence
   modes, and `Ω₀.Person` grace/disposition states.
-/

namespace FormalCCC.Models.Pillar2.LiturgyWorkOfTrinity

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.LiturgyWorkOfTrinity
open FormalCCC.Adjudicated.Pillar2.LiturgyWorkOfTrinity

/-! ## Section 1: Concrete Non-Degenerate Domain Carriers (`|D| > 1`) -/

/--
@provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY
Four-element blessing action carrier separating divine descending word-and-gift
actions (creation and salvation) from human ascending adoration and epiclesis.
-/
inductive LiturgyBlessingAction where
  | creationWordGift
  | salvationWordGift
  | humanAdorationThanksgiving
  | ecclesialEpiclesisPetition
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
Two-element historical event carrier separating Christ's eternalized Paschal mystery
from an ordinary passing event of history.
-/
inductive LiturgyHistoricalEvent where
  | paschalMysteryEvent
  | ordinaryTransientPastEvent
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1086 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1087 span=0..383 register=R2_SACRAMENTAL
Four-element agent carrier indexing the four sequential stages of apostolic mission.
-/
inductive LiturgyApostolicAgent where
  | fatherSource
  | incarnateSon
  | apostolicCollege
  | episcopalSuccession
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
Three-element celebration carrier witnessing distinct repeated liturgical rites
actualizing the single unrepeated Paschal mystery.
-/
inductive LiturgyCelebration where
  | sundayEucharistFirst
  | sundayEucharistSecond
  | easterVigilBaptism
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1096 span=0..1262 register=R4_PASTORAL
Two-element Passover rite carrier separating Jewish and Christian eschatological orientations.
-/
inductive LiturgyPassoverRite where
  | jewishPassover
  | christianPassover
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: `Ω₀`-Synchronized Person Samples & Helper Predicates -/

/-- Disposed sample person in `Ω₀.Person`: baptized adult in sanctifying grace. -/
def disposedAdultSample : Ω₀.Person :=
  ⟨.adultConvert, .baptizedInGrace⟩

/-- Undisposed sample person derived via `Ω₀.stepAct`: same ID, still baptized, grace lost. -/
def undisposedAdultSample : Ω₀.Person :=
  Ω₀.stepAct disposedAdultSample .calumnyAct

/-- Stage-derived heart disposition reading `hasSanctifyingGrace` (never `isBaptized`). -/
def liturgyDispositionOf (p : Ω₀.Person) : HeartDisposition :=
  let g := (Ω₀.personLedger p).hasSanctifyingGrace
  { faithAwakened := true
    conversionOfHeart := g
    adherenceToFatherWill := g }

/-- Concrete efficacious perceptible sign bundle for `CCC 1084`. -/
def liturgySignBundle : PerceptibleSignBundle :=
  { usesWords := true
    usesActions := true
    accessibleToHumanNature := true
    institutedByChrist := true }

/-! ## Section 3: Concrete `Ω₀` Model, Body, *In Brief* `B34`, & Bridge Instances -/

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1082 span=0..374 register=R1_ONTOLOGY
@provenance ccc_id=1083 span=0..773 register=R2_SACRAMENTAL
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
@provenance ccc_id=1086 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1087 span=0..383 register=R2_SACRAMENTAL
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
@provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
@provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY
Concrete `CanonicalLiturgyWorkOfTrinityModel` projecting all shared singletons,
`Person`, grace/baptism ledgers, and exemplar sacrament configuration directly from `Ω₀`.
-/
def canonicalLiturgyWorkOfTrinityModel : CanonicalLiturgyWorkOfTrinityModel where
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  hypostaticUnion := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  trinitarianLiturgy := Ω₀.liturgicalEconomy.trinitarian
  exemplarSacramentCfg := Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized = true
  dispositionOf := liturgyDispositionOf
  personOpenToFruitfulReception := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  BlessingAction := LiturgyBlessingAction
  HistoricalEvent := LiturgyHistoricalEvent
  ApostolicAgent := LiturgyApostolicAgent
  Celebration := LiturgyCelebration
  PassoverRite := LiturgyPassoverRite
  blessingPolarity := fun
    | .creationWordGift | .salvationWordGift => .divineDescendingGift
    | .humanAdorationThanksgiving | .ecclesialEpiclesisPetition => .humanAscendingAdoration
  blessingOrigin := fun
    | .creationWordGift | .salvationWordGift => Ω₀.trinity.father
    | .humanAdorationThanksgiving | .ecclesialEpiclesisPetition => Ω₀.trinity.son
  isDivineWordAndGift := fun
    | .creationWordGift | .salvationWordGift => True
    | .humanAdorationThanksgiving | .ecclesialEpiclesisPetition => False
  isHumanAdorationAndThanksgiving := fun
    | .humanAdorationThanksgiving | .ecclesialEpiclesisPetition => True
    | .creationWordGift | .salvationWordGift => False
  isBlessingOfCreation := fun b => b = .creationWordGift
  isBlessingOfSalvation := fun b => b = .salvationWordGift
  divineBlessingSample := .creationWordGift
  humanBlessingSample := .humanAdorationThanksgiving
  epochHasDivineBlessing := fun _ => True
  movementRealized := fun _ => True
  eternalElectionInSonForHoliness := True
  destinesFilialAdoptionThroughSon := True
  praisesGloriousFreeGrace := True
  noahicRenewalRestoresFruitfulness := True
  abrahamicFaithRedirectsDeathToLife := True
  israelRecallsAndPraises := True
  fatherSourceAndEndOfAllBlessings := True
  blessingsBestowedInIncarnatePaschalWord := True
  spiritPouredAsGiftContainingAllGifts := True
  churchOffersOwnGiftsToFatherWithEpiclesis := True
  orderedToFruitsOfLife := True
  signBundle := liturgySignBundle
  sacramentalSignsPerceptible := True
  efficaciouslyMakesPresentSignifiedGrace := True
  christActsThroughSpiritPower := True
  paschalEvent := .paschalMysteryEvent
  ordinaryEvent := .ordinaryTransientPastEvent
  eventClass := fun
    | .paschalMysteryEvent => .eternalizedPaschalEvent
    | .ordinaryTransientPastEvent => .ordinaryTransientEvent
  occurredInHistory := fun _ => True
  occursOnceAndPasses := fun e => e = .ordinaryTransientPastEvent
  participatesInDivineEternity := fun e => e = .paschalMysteryEvent
  madePresentInAllTimes := fun e => e = .paschalMysteryEvent
  occurrenceCount := fun _ => 1
  celebrationCount := fun
    | .paschalMysteryEvent => 2
    | .ordinaryTransientPastEvent => 1
  apostlesSentForWordAndSacraments := True
  liturgyRevolvesAroundSacrificeAndSacraments := True
  stageAgent := fun
    | .fatherSendsSon => .fatherSource
    | .sonSendsApostles => .incarnateSon
    | .apostlesTransmitToSuccessors => .apostolicCollege
    | .successorsCelebrateSacraments => .episcopalSuccession
  successionSacrament := .holyOrders
  sanctifyingPowerTransmittedToSuccessors := True
  christPresentInMode := fun _ => True
  modeIsPreeminent := fun
    | .eucharisticSpecies => true
    | _ => false
  churchAssociatedAsBrideAndBody := True
  godPerfectlyGlorifiedAndHumanitySanctified := True
  earthlyLiturgyForetasteOfHeavenly := True
  expectsEschatologicalAppearance := True
  spiritTeachesFaithAndCraftsSacraments := True
  responseOfFaithArousedBySpirit := True
  commonWorkOfSpiritAndChurch := True
  spiritOperationActive := fun _ => True
  retainsOldCovenantElement := fun _ => True
  typologyUnveiled := fun _ => True
  relivedInSeason := fun _ => True
  jewishPassover := .jewishPassover
  christianPassover := .christianPassover
  sharesScriptureAndPraise := fun _ => True
  passoverOrientation := fun
    | .jewishPassover => .historicalTowardFuture
    | .christianPassover => .fulfilledAwaitingConsummation
  assemblyEncountersChrist := True
  assemblyUnityTranscendsHumanDivisions := True
  disposedPersonSample := disposedAdultSample
  undisposedPersonSample := undisposedAdultSample
  assemblyDisposedBySpiritAndChurch := True
  liturgyIsMemorial := True
  memorialPrimaryInEucharist := True
  memorialAnalogousInOtherSacraments := True
  spiritIsLivingMemory := True
  scriptureGivesForceToLiturgy := True
  spiritualUnderstandingByDisposition := True
  proclamationElicitsFaithConsent := True
  anamnesisLinksDeedsWordsAndDoxology := True
  celebrationFirst := .sundayEucharistFirst
  celebrationSecond := .sundayEucharistSecond
  celebrationActualizesPaschalMystery := fun _ => True
  celebrationRepeatsRite := fun _ => True
  paschalMysteryRepeated := fun _ => False
  epiclesisActive := fun _ => True
  epiclesisAndAnamnesisAtHeartOfSacraments := True
  spiritAccomplishesAnalogousToIncarnation := True
  spiritIsGuaranteeAnticipatingTrinityCommunion := True
  spiritAbidesIndefectiblyInChurch := True
  churchIsGreatSacramentOfCommunion := True
  communionFruit := fun _ => True
  transformsLivesIntoLivingSacrifice := True
  fostersEcclesialUnityAndCharityMission := True

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1078 span=0..218 register=R1_ONTOLOGY
@provenance ccc_id=1085 span=0..962 register=R1_ONTOLOGY
@provenance ccc_id=1087 span=0..383 register=R2_SACRAMENTAL
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
@provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
@provenance ccc_id=1108 span=0..612 register=R1_ONTOLOGY
Constructive proof that `canonicalLiturgyWorkOfTrinityModel` satisfies every doctrinal
constraint in `CanonicalLiturgyWorkOfTrinityBody`.
-/
theorem canonicalLiturgyWorkOfTrinityBody :
    CanonicalLiturgyWorkOfTrinityBody canonicalLiturgyWorkOfTrinityModel where
  trinityMatchesLiturgy := rfl
  trinityMatchesHypostatic := rfl
  liturgyKernelCanonical := rfl
  exemplarSacramentValid := rfl
  eternalBlessingInSonHolds := ⟨trivial, trivial, trivial⟩
  divineSamplePolarity := rfl
  humanSamplePolarity := rfl
  divineBlessingFromFatherAsWordGift := fun b hb => by
    cases b <;> first | exact ⟨rfl, trivial, id⟩ | cases hb
  humanBlessingIsAdoration := fun b hb => by
    cases b <;> first | exact ⟨trivial, id⟩ | cases hb
  allEpochsBlessed := fun _ => trivial
  patriarchalBlessingUnfolds := ⟨trivial, trivial⟩
  israelWorshipActive := trivial
  coversCreationBlessing := ⟨.creationWordGift, rfl, rfl⟩
  coversSalvationBlessing := ⟨.salvationWordGift, rfl, rfl⟩
  trinitarianBlessingFullness := ⟨trivial, trivial, trivial⟩
  dualMovementActive := ⟨trivial, trivial, trivial, trivial⟩
  signBundleEfficacious := rfl
  christActsSacramentally := ⟨trivial, trivial, trivial⟩
  paschalIsHistorical := trivial
  ordinaryIsHistorical := trivial
  paschalClassEternalized := rfl
  ordinaryClassTransient := rfl
  ordinaryPassesAway := rfl
  paschalDoesNotPassAway := fun h => by cases h
  paschalParticipatesInEternity := rfl
  paschalPresentAcrossTimes := rfl
  paschalOccursOnceForAll := rfl
  paschalCelebratedRepeatedly := Nat.lt_succ_self 1
  apostolicMissionIntegral := ⟨trivial, trivial⟩
  apostolicStagesDistinct := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  successionIsHolyOrders := rfl
  apostolicSuccessionActive := trivial
  allFivePresencesHold := fun _ => trivial
  eucharisticPreeminenceSpec := fun m => by
    cases m <;> constructor <;> intro h <;> first | rfl | cases h
  brideAssociationHolds := ⟨trivial, trivial⟩
  heavenlyParticipationHolds := ⟨trivial, trivial⟩
  spiritSynergyHolds := ⟨trivial, trivial, trivial⟩
  allFourSpiritOperations := fun _ => trivial
  retainsAllCoreElements := fun _ => trivial
  allTypologiesUnveiled := fun _ => trivial
  keySeasonsRelived := fun _ => trivial
  jewishSharesElements := trivial
  christianSharesElements := trivial
  jewishOrientationSpec := rfl
  christianOrientationSpec := rfl
  assemblyEncounterAndUnity := ⟨trivial, trivial⟩
  disposedSampleInGraceAndWellDisposed := ⟨rfl, rfl⟩
  undisposedSampleBlocked := rfl
  dispositionRequiredForFruits := fun p hp => by
    change (Ω₀.personLedger p).hasSanctifyingGrace = true at hp
    simp only [canonicalLiturgyWorkOfTrinityModel, liturgyDispositionOf, hp]
    rfl
  assemblyDispositionJointWork := trivial
  memorialHolds := ⟨trivial, trivial, trivial, trivial⟩
  wordOfGodActive := ⟨trivial, trivial, trivial⟩
  anamnesisHolds := trivial
  distinctCelebrations := fun h => by cases h
  firstActualizes := trivial
  secondActualizes := trivial
  celebrationsAreRepeated := fun _ => trivial
  paschalMysteryNeverRepeated := fun _ => id
  allEpiclesisTargets := fun _ => trivial
  epiclesisAndIncarnationHolds := ⟨trivial, trivial⟩
  eschatologicalGuaranteeHolds := trivial
  communionInseparable := ⟨trivial, trivial, Iff.rfl, trivial⟩
  epiclesisFruitBeyondCelebration := ⟨trivial, trivial⟩
  actualizationMatchesPaschal := fun _ => rfl
  ecclesialFullnessHolds := Ω₀.ecclesial.catholicHasFullness
  newHeavensHolds := rfl

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Canonical *In Brief* `B34` target predicate bundle instantiated positively.
-/
def canonicalLiturgyInBriefPredicates :
    LiturgyWorkOfTrinityInBriefPredicates canonicalLiturgyWorkOfTrinityModel where
  inBrief1110_givesSpiritOfFilialAdoption :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧ Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  inBrief1111_churchLikeSacramentSignAndInstrument :=
    Ω₀.ecclesial.hasFullnessOfMeans Ω₀.ecclesial.catholicChurch
  inBrief1111_foretasteGroundsSacramentality :=
    Ω₀.eschatology.newHeavensAndNewEarth = true
  inBrief1112_preparesAssemblyAndCommunionBearsFruit :=
    canonicalLiturgyWorkOfTrinityModel.spiritOperationActive .prepareEncounter ∧
    canonicalLiturgyWorkOfTrinityModel.spiritOperationActive .uniteInCommunion

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Instantiated `IP-1680..IP-1683` bridge bundle closing `B34` over `Ω₀`.
-/
theorem canonicalLiturgyWorkOfTrinityBridges :
    LiturgyWorkOfTrinityBridges
      canonicalLiturgyWorkOfTrinityModel
      canonicalLiturgyInBriefPredicates where
  ip1680 :=
    { adoptionAndSpiritGiftYieldAdoptionSpirit := fun hfs hss _ _ => ⟨hfs, hss⟩ }
  ip1681 :=
    { greatCommunionSacramentImpliesSignAndInstrument := fun hfull _ _ => hfull }
  ip1682 :=
    { promotePastoralForetasteToOntologicalGround := fun _ hnew _ => hnew }
  ip1683 :=
    { bridgeChurchPrepAndUnionToAssemblyFruit := fun hp hu _ _ => ⟨hp, hu⟩ }

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Unbridged `B34` predicate instance where all four external target conclusions are false,
demonstrating that `CanonicalLiturgyWorkOfTrinityBody` alone does not collapse the bridges.
-/
def unbridgedLiturgyInBriefPredicates :
    LiturgyWorkOfTrinityInBriefPredicates canonicalLiturgyWorkOfTrinityModel where
  inBrief1110_givesSpiritOfFilialAdoption := False
  inBrief1111_churchLikeSacramentSignAndInstrument := False
  inBrief1111_foretasteGroundsSacramentality := False
  inBrief1112_preparesAssemblyAndCommunionBearsFruit := False

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Closed *In Brief* `B34` entailment instantiated on the concrete `Ω₀` model and bridges.
-/
theorem canonical_liturgy_entails_inBrief_B34 :
    (canonicalLiturgyWorkOfTrinityModel.trinitarianLiturgy.fatherSourceAndGoal = true ∧
      canonicalLiturgyInBriefPredicates.inBrief1110_givesSpiritOfFilialAdoption) ∧
    (canonicalLiturgyWorkOfTrinityModel.madePresentInAllTimes
        canonicalLiturgyWorkOfTrinityModel.paschalEvent ∧
      canonicalLiturgyInBriefPredicates.inBrief1111_churchLikeSacramentSignAndInstrument ∧
      canonicalLiturgyInBriefPredicates.inBrief1111_foretasteGroundsSacramentality) ∧
    (canonicalLiturgyWorkOfTrinityModel.spiritOperationActive .prepareEncounter ∧
      canonicalLiturgyWorkOfTrinityModel.spiritOperationActive .recallAndManifest ∧
      canonicalLiturgyWorkOfTrinityModel.spiritOperationActive .actualizeByPower ∧
      canonicalLiturgyWorkOfTrinityModel.spiritOperationActive .uniteInCommunion ∧
      canonicalLiturgyInBriefPredicates.inBrief1112_preparesAssemblyAndCommunionBearsFruit) :=
  body_entails_liturgyWorkOfTrinity_inBrief
    canonicalLiturgyWorkOfTrinityModel
    canonicalLiturgyWorkOfTrinityBody
    canonicalLiturgyInBriefPredicates
    canonicalLiturgyWorkOfTrinityBridges

/--
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
Non-redundancy witness confirming `unbridgedLiturgyInBriefPredicates` rejects the bridge
bundle while `canonicalLiturgyWorkOfTrinityBody` continues to hold.
-/
theorem unbridged_liturgy_blocks_bridges :
    CanonicalLiturgyWorkOfTrinityBody canonicalLiturgyWorkOfTrinityModel ∧
    (LiturgyWorkOfTrinityBridges
      canonicalLiturgyWorkOfTrinityModel
      unbridgedLiturgyInBriefPredicates → False) := by
  refine ⟨canonicalLiturgyWorkOfTrinityBody, ?_⟩
  intro hb
  exact hb.ip1680.adoptionAndSpiritGiftYieldAdoptionSpirit
    Ω₀.trinity.threeDistinctHypostases.1
    Ω₀.trinity.threeDistinctHypostases.2.1
    trivial trivial

/-! ## Section 4: Exact `= rfl` Projections onto `Ω₀` (Gate 3 Spine Contract) -/

/--
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1098 span=0..513 register=R2_SACRAMENTAL
Verifies that all shared ontological singletons, `Person`, grace/baptism ledgers,
and exemplar sacrament configuration project directly from `Ω₀` by `rfl`.
-/
theorem liturgyWorkOfTrinity_projects_omega0_rfl :
    canonicalLiturgyWorkOfTrinityModel.trinity = Ω₀.trinity ∧
    canonicalLiturgyWorkOfTrinityModel.analogical = Ω₀.analogical ∧
    canonicalLiturgyWorkOfTrinityModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalLiturgyWorkOfTrinityModel.ecclesial = Ω₀.ecclesial ∧
    canonicalLiturgyWorkOfTrinityModel.eschatology = Ω₀.eschatology ∧
    canonicalLiturgyWorkOfTrinityModel.trinitarianLiturgy = Ω₀.liturgicalEconomy.trinitarian ∧
    canonicalLiturgyWorkOfTrinityModel.Person = Ω₀.Person ∧
    canonicalLiturgyWorkOfTrinityModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) ∧
    canonicalLiturgyWorkOfTrinityModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized = true) ∧
    canonicalLiturgyWorkOfTrinityModel.exemplarSacramentCfg =
      Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Strict Non-Triviality Witnesses (`WIT-1680..WIT-1682`) -/

/--
@non_trivial_witness id=WIT-1680 register=R1_ONTOLOGY
Proves multi-element separation across blessing polarities (`CCC 1078`), Paschal vs.
ordinary events (`CCC 1085`), distinct repeated celebrations (`CCC 1104`), Jewish vs.
Christian Passover orientations (`CCC 1096`), and distinct Trinitarian hypostases
sharing one indivisible divine Ousia (`CCC 1077`).
-/
theorem witness_liturgy_blessing_paschal_and_passover_distinct :
    canonicalLiturgyWorkOfTrinityModel.divineBlessingSample ≠
      canonicalLiturgyWorkOfTrinityModel.humanBlessingSample ∧
    canonicalLiturgyWorkOfTrinityModel.paschalEvent ≠
      canonicalLiturgyWorkOfTrinityModel.ordinaryEvent ∧
    canonicalLiturgyWorkOfTrinityModel.celebrationFirst ≠
      canonicalLiturgyWorkOfTrinityModel.celebrationSecond ∧
    canonicalLiturgyWorkOfTrinityModel.jewishPassover ≠
      canonicalLiturgyWorkOfTrinityModel.christianPassover ∧
    canonicalLiturgyWorkOfTrinityModel.trinity.father ≠
      canonicalLiturgyWorkOfTrinityModel.trinity.son ∧
    canonicalLiturgyWorkOfTrinityModel.trinity.son ≠
      canonicalLiturgyWorkOfTrinityModel.trinity.holySpirit ∧
    canonicalLiturgyWorkOfTrinityModel.trinity.ousiaOf
        canonicalLiturgyWorkOfTrinityModel.trinity.father =
      canonicalLiturgyWorkOfTrinityModel.trinity.ousiaOf
        canonicalLiturgyWorkOfTrinityModel.trinity.son ∧
    canonicalLiturgyWorkOfTrinityModel.occurrenceCount
        canonicalLiturgyWorkOfTrinityModel.paschalEvent = 1 ∧
    1 < canonicalLiturgyWorkOfTrinityModel.celebrationCount
        canonicalLiturgyWorkOfTrinityModel.paschalEvent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, Nat.lt_succ_self 1⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1681 register=R2_SACRAMENTAL
Proves on `Ω₀.Person` that `disposedAdultSample` and `undisposedAdultSample`
(linked via `Ω₀.stepAct ... .calumnyAct`) share the identical persistent
`CanonicalPersonId` (`.adultConvert`), are distinct lifecycle states, are both
baptized with indelible character, yet diverge on `hasSanctifyingGrace` (`true` vs.
`false`), `HeartDisposition.isWellDisposed`, and open fruitful reception (`CCC 1098`).
-/
theorem witness_liturgy_omega0_disposed_vs_undisposed_person :
    disposedAdultSample ≠ undisposedAdultSample ∧
    disposedAdultSample.id = undisposedAdultSample.id ∧
    disposedAdultSample.id = .adultConvert ∧
    (Ω₀.personLedger disposedAdultSample).isBaptized = true ∧
    (Ω₀.personLedger undisposedAdultSample).isBaptized = true ∧
    (Ω₀.personLedger disposedAdultSample).hasSanctifyingGrace = true ∧
    (Ω₀.personLedger undisposedAdultSample).hasSanctifyingGrace = false ∧
    (canonicalLiturgyWorkOfTrinityModel.dispositionOf disposedAdultSample).isWellDisposed = true ∧
    (canonicalLiturgyWorkOfTrinityModel.dispositionOf undisposedAdultSample).isWellDisposed = false ∧
    (Ω₀.personLedger undisposedAdultSample).hasIndelibleBaptismalCharacter = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/--
@non_trivial_witness id=WIT-1682 register=R2_SACRAMENTAL
Proves non-collapse across the four apostolic mission stage agents (`CCC 1086..1087`),
Holy Orders succession, unique Eucharistic preeminence among the five presence modes
(`CCC 1088`), the two distinct communion axes (`CCC 1108`), and canonical `Ω₀`
liturgical economy flags.
-/
theorem witness_liturgy_five_presences_and_apostolic_stages_distinct :
    canonicalLiturgyWorkOfTrinityModel.stageAgent .fatherSendsSon ≠
      canonicalLiturgyWorkOfTrinityModel.stageAgent .sonSendsApostles ∧
    canonicalLiturgyWorkOfTrinityModel.stageAgent .sonSendsApostles ≠
      canonicalLiturgyWorkOfTrinityModel.stageAgent .apostlesTransmitToSuccessors ∧
    canonicalLiturgyWorkOfTrinityModel.stageAgent .apostlesTransmitToSuccessors ≠
      canonicalLiturgyWorkOfTrinityModel.stageAgent .successorsCelebrateSacraments ∧
    canonicalLiturgyWorkOfTrinityModel.successionSacrament = .holyOrders ∧
    canonicalLiturgyWorkOfTrinityModel.modeIsPreeminent .eucharisticSpecies = true ∧
    canonicalLiturgyWorkOfTrinityModel.modeIsPreeminent .proclaimedWord = false ∧
    canonicalLiturgyWorkOfTrinityModel.modeIsPreeminent .ministerInMass = false ∧
    canonicalLiturgyWorkOfTrinityModel.modeIsPreeminent .sacramentalPower = false ∧
    canonicalLiturgyWorkOfTrinityModel.modeIsPreeminent .prayingAndSingingAssembly = false ∧
    (.trinitarianVertical : CommunionAxis) ≠ .fraternalHorizontal ∧
    Ω₀.liturgicalEconomy.isCanonical = true := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩ <;> intro h <;> cases h

end FormalCCC.Models.Pillar2.LiturgyWorkOfTrinity
