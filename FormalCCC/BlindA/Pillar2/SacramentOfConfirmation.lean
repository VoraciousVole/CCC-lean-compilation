import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2

/-!
Blind Track A formalization of `P2_08_SacramentOfConfirmation` (`CCC 1285..1321`):
- Body paragraphs: `CCC 1285..1314` (30 paragraphs, all `R2_SACRAMENTAL`)
- *In Brief* block `B39`: `CCC 1315..1321` (7 paragraphs, all `R2_SACRAMENTAL`)
- Total: 37 paragraphs (`R1=0, R2=37, R3=0, R4=0`).

Formal design choices:
1. Built directly on `FormalCCC.Kernel.SacramentsExt.ConfirmationConfig` together with
   `FormalCCC.Kernel.Sacramental` (`SacramentKind`, `SacramentalConfig`, `MinisterialRole`,
   `evaluateSacrament`) and `FormalCCC.Kernel.Core` (`ClusterRef`, `ProvenanceSpan`).
2. Essential rite invariants across both Roman and Byzantine traditions:
   - Sacred chrism consecrated by bishop or patriarch (`CCC 1290, 1297, 1312`).
   - Laying on of hands with epiclesis and anointing with seal formula (`CCC 1299..1300, 1320`).
   - Ordinary minister (bishop) and extraordinary/delegated priest faculties, including
     the danger-of-death provision (`CCC 1312..1314`).
3. Recipient, effects, and non-repeatability invariants:
   - Eligibility requires baptismal status and non-confirmed state (`CCC 1306`).
   - Spiritual maturity is distinguished from natural biological age (`CCC 1308`).
   - State of grace governs fruitfulness without altering *ex opere operato* validity
     (`CCC 1310`, `Kernel.valid_independent_of_minister_holiness`, `isFruitful`).
   - Indelible character precludes valid repetition (`CCC 1304..1305, 1317`).
4. Explicit *In Brief* `B39` (`CCC 1315..1321`) entailment theorems from the body subsystems,
   exposing three transparent bridge premises rather than smuggling unstated assumptions:
   - `ScripturalNarrationBridge_1315`: identifies the Samaritan Acts narrative behind apostolic
     laying on of hands.
   - `CandidateIntentionBridge_1319`: supplies the confirmand's personal intention to receive.
   - `EucharisticSettingBridge_1321`: links celebration during the Eucharist to initiation unity.
5. Structural provenance verification anchors all 37 paragraphs against `p2Chunk04` and
   `p2Chunk05` via `Kernel.ProvenanceSpan.fitsNode`.
-/

namespace FormalCCC.BlindA.Pillar2.SacramentOfConfirmation

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Domain Enumerations -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
Cluster descriptor for `P2_08_SacramentOfConfirmation` (`CCC 1285..1321`).
-/
def clusterRef_P2_08 : ClusterRef :=
  { clusterId := "P2_08_SacramentOfConfirmation"
    pillar := 2
    startId := 1285
    endId := 1321
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
Structural validity check for the `P2_08_SacramentOfConfirmation` paragraph bounds.
-/
theorem clusterRef_P2_08_valid : clusterRef_P2_08.isValid = true := rfl

/--
@provenance ccc_id=1289 span=0..607 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1292 span=0..351 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
Historical liturgical rite families contrasted throughout the Confirmation treatise.
-/
inductive RiteTradition where
  | romanLatin
  | byzantineEastern
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1289 span=0..607 register=R2_SACRAMENTAL
Two classic designations highlighting anointing (East) and strengthening of baptism (West).
-/
inductive ConfirmationTitle where
  | chrismationMyron
  | confirmation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1297 span=0..911 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
Hierarchical ministers authorized to consecrate sacred chrism (myron).
-/
inductive ChrismConsecrator where
  | diocesanBishop
  | easternPatriarch
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1291 span=0..639 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
Distinct sacramental oil anointings across Christian initiation, healing, and ordination.
-/
inductive OilAnointingKind where
  | oilOfCatechumens
  | oilOfTheSick
  | priestlyPostBaptismalChrism
  | confirmationChrism
  | ordinationChrism
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1293 span=0..477 register=R2_SACRAMENTAL
Four symbolic facets of oil drawn from ancient and biblical imagery.
-/
inductive OilSymbolAspect where
  | abundanceAndJoy
  | cleansingAndLimbering
  | healingAndComfort
  | radianceBeautyStrength
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
Primary sacramental significance carried by each oil category.
-/
def OilAnointingKind.signifies : OilAnointingKind → String
  | .oilOfCatechumens => "pre_baptismal_cleansing_strength"
  | .oilOfTheSick => "healing_and_comfort"
  | .priestlyPostBaptismalChrism => "prophetic_priestly_kingly_share"
  | .confirmationChrism => "consecration_spirit_fullness"
  | .ordinationChrism => "ministerial_consecration"

/--
@provenance ccc_id=1295 span=0..338 register=R2_SACRAMENTAL
@provenance ccc_id=1296 span=0..446 register=R2_SACRAMENTAL
Three core theological dimensions conveyed by the spiritual seal.
-/
inductive SealSignification where
  | totalBelongingToChrist
  | perpetualEnrollmentInService
  | eschatologicalProtectionPromise
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1286 span=0..445 register=R2_SACRAMENTAL
@provenance ccc_id=1287 span=0..574 register=R2_SACRAMENTAL
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
Successive stages in the salvation-historical communication of the Spirit.
-/
inductive SpiritOutpouringStage where
  | propheticMessianicPromise
  | jordanDescentAndChristMission
  | easterAndPentecostOutpouring
  | apostolicLayingOnOfHands
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1299 span=0..672 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1301 span=0..148 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Ordered liturgical moments within the Confirmation celebration.
-/
inductive ConfirmationRiteStep where
  | baptismalPromiseRenewal
  | handsExtensionEpiclesis
  | chrismAnointingAndHandLaying
  | concludingSignOfPeace
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
Nine sensory and bodily locations anointed with myron in the Byzantine ritual.
-/
inductive ByzantineAnointingPart where
  | forehead
  | eyes
  | nose
  | ears
  | lips
  | chest
  | back
  | hands
  | feet
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
Verbal sacramental formulas paired with chrism anointing in Roman and Byzantine rites.
-/
inductive EssentialFormulaForm where
  | romanSealFormula
  | byzantineSealFormula
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1299 span=0..672 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
The seven gifts of the Holy Spirit invoked in the Confirmation epiclesis.
-/
inductive SevenfoldSpiritGift where
  | wisdom
  | understanding
  | rightJudgmentCounsel
  | courageFortitude
  | knowledge
  | reverencePiety
  | wonderAndAweFear
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
Five dimensions by which Confirmation deepens baptismal grace.
-/
inductive ConfirmationEffectItem where
  | deeperDivineFiliation
  | firmerUnionWithChrist
  | increasedSpiritGifts
  | perfectedEcclesialBond
  | strengthForWitnessAndDefense
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1305 span=0..213 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
Functional aspects of the indelible spiritual mark conferred in Confirmation.
-/
inductive CharacterAttribute where
  | nonRepeatableSingleReception
  | clothesWithPowerFromOnHigh
  | perfectsCommonPriesthood
  | quasiExOfficioPublicWitness
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
Conceptual separation between biological adulthood and spiritual maturity through grace.
-/
inductive MaturityDimension where
  | naturalBiologicalAge
  | spiritualMaturityByGrace
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1309 span=0..537 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1311 span=0..202 register=R2_SACRAMENTAL
Catechetical, spiritual, and ecclesial preparation elements preceding Confirmation.
-/
inductive PreparationElement where
  | intimateUnionAndSpiritFamiliarity
  | apostolicResponsibilityReadiness
  | universalAndParishBelonging
  | stateOfGraceViaPenanceIfNeeded
  | intensePrayerAndDocility
  | sponsorFromBaptismalGodparents
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Classification of minister cases for Confirmation validity and discipline.
-/
inductive MinisterCaseKind where
  | latinOrdinaryBishop
  | easternBaptizingPriestWithBlessedMyron
  | latinPriestWithEpiscopalFaculty
  | latinAdultBaptismOrReceptionPriest
  | anyPriestInDangerOfDeath
  | priestWithoutFacultyOutsideDanger
  | deaconOrLayPerson
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Validity predicate over minister cases matching canon-sacramental faculties.
-/
def MinisterCaseKind.canConfirmValidly : MinisterCaseKind → Bool
  | .latinOrdinaryBishop => true
  | .easternBaptizingPriestWithBlessedMyron => true
  | .latinPriestWithEpiscopalFaculty => true
  | .latinAdultBaptismOrReceptionPriest => true
  | .anyPriestInDangerOfDeath => true
  | .priestWithoutFacultyOutsideDanger => false
  | .deaconOrLayPerson => false

/--
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
Concrete state record for a candidate presenting for Confirmation.
-/
structure CandidateState where
  isBaptized : Bool
  alreadyConfirmed : Bool
  reachedAgeOfReason : Bool
  inDangerOfDeath : Bool
  inStateOfGrace : Bool
  professesFaith : Bool
  intendsToReceive : Bool
  preparedForWitness : Bool
  hasSponsor : Bool
  prayedWithDocility : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
Candidate eligibility for Confirmation: baptized and not yet confirmed.
-/
def CandidateState.isEligible (cs : CandidateState) : Bool :=
  cs.isBaptized && !cs.alreadyConfirmed

/--
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
Whether the candidate satisfies timing criteria under Latin discipline (age of reason or danger of death).
-/
def CandidateState.meetsLatinTiming (cs : CandidateState) : Bool :=
  cs.isEligible && (cs.reachedAgeOfReason || cs.inDangerOfDeath)

/--
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
Dispositional readiness for fruitful reception by a candidate who has reached the age of reason.
-/
def CandidateState.isFruitfullyDisposed (cs : CandidateState) : Bool :=
  cs.isEligible &&
  cs.inStateOfGrace &&
  cs.professesFaith &&
  cs.intendsToReceive &&
  cs.preparedForWitness

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
State tracker for the three sacraments of Christian initiation.
-/
structure InitiationProgress where
  baptized : Bool
  confirmed : Bool
  receivedEucharist : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
Christian initiation reaches completion only when all three initiation sacraments are received.
-/
def InitiationProgress.isComplete (p : InitiationProgress) : Bool :=
  p.baptized && p.confirmed && p.receivedEucharist

/--
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
Baptism remains valid even before Confirmation and Eucharist complete Christian initiation.
-/
theorem baptism_valid_yet_initiation_incomplete :
    let p : InitiationProgress := { baptized := true, confirmed := false, receivedEucharist := false }
    p.baptized = true ∧ p.isComplete = false := by
  decide

/-! ## Section 1: Economy, Apostolic Origin, & Dual Rite Development (`CCC 1285..1292`) -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1286 span=0..445 register=R2_SACRAMENTAL
@provenance ccc_id=1287 span=0..574 register=R2_SACRAMENTAL
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1289 span=0..607 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1291 span=0..639 register=R2_SACRAMENTAL
@provenance ccc_id=1292 span=0..351 register=R2_SACRAMENTAL
Salvation-historical, apostolic, and liturgical-development model for Confirmation.
-/
structure ConfirmationEconomy where
  initiationTriadUnified : Bool
  completesBaptismalGrace : Bool
  tightensEcclesialBond : Bool
  confersSpecialSpiritStrength : Bool
  obligesFaithWitnessAndDefense : Bool
  stageWitnessed : SpiritOutpouringStage → Bool
  allStagesWitnessed : ∀ s : SpiritOutpouringStage, stageWitnessed s = true
  hebrewsListsBaptismAndHands : Bool
  perpetuatesPentecostGrace : Bool
  chrismAddedEarlyToHands : Bool
  christianMeansAnointed : Bool
  titleForRite : RiteTradition → ConfirmationTitle
  easternUsesChrismation : titleForRite .byzantineEastern = .chrismationMyron
  westernUsesConfirmation : titleForRite .romanLatin = .confirmation
  earlyUnityDoubleSacrament : Bool
  temporalSeparationForBishop : Bool
  priestNeedsBishopConsecratedMyron : Bool
  romanPriestlyChrismSignifiesOffices : Bool
  romanAdultSinglePostBaptismalAnointing : Bool
  easternHighlightsInitiationUnity : Bool
  westernHighlightsApostolicEpiscopalBond : Bool

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1289 span=0..607 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1292 span=0..351 register=R2_SACRAMENTAL
Structural integrity predicate for Confirmation economy and East/West historical unity.
-/
def ConfirmationEconomy.isCoherent (e : ConfirmationEconomy) : Bool :=
  e.initiationTriadUnified &&
  e.completesBaptismalGrace &&
  e.tightensEcclesialBond &&
  e.confersSpecialSpiritStrength &&
  e.obligesFaithWitnessAndDefense &&
  e.hebrewsListsBaptismAndHands &&
  e.perpetuatesPentecostGrace &&
  e.chrismAddedEarlyToHands &&
  e.christianMeansAnointed &&
  e.earlyUnityDoubleSacrament &&
  e.temporalSeparationForBishop &&
  e.priestNeedsBishopConsecratedMyron &&
  e.romanPriestlyChrismSignifiesOffices &&
  e.romanAdultSinglePostBaptismalAnointing &&
  e.easternHighlightsInitiationUnity &&
  e.westernHighlightsApostolicEpiscopalBond

/--
@provenance ccc_id=1289 span=0..607 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1292 span=0..351 register=R2_SACRAMENTAL
Eastern and Western rites use distinct titles yet share the identical apostolic origin and episcopal chrism link.
-/
theorem dual_rites_share_apostolic_origin (e : ConfirmationEconomy)
    (hcoh : e.isCoherent = true) :
    e.titleForRite .byzantineEastern ≠ e.titleForRite .romanLatin ∧
    e.perpetuatesPentecostGrace = true ∧
    e.priestNeedsBishopConsecratedMyron = true ∧
    e.easternHighlightsInitiationUnity = true ∧
    e.westernHighlightsApostolicEpiscopalBond = true := by
  rw [e.easternUsesChrismation, e.westernUsesConfirmation]
  simp only [ConfirmationEconomy.isCoherent, Bool.and_eq_true] at hcoh
  rcases hcoh with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hpent⟩, _⟩, _⟩, _⟩, _⟩, hmyron⟩, _⟩, _⟩, heast⟩, hwest⟩
  exact ⟨by decide, hpent, hmyron, heast, hwest⟩

/-! ## Section 2: Symbolism of Oil, Spiritual Seal, & Chrism Consecration (`CCC 1293..1297`) -/

/--
@provenance ccc_id=1293 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1295 span=0..338 register=R2_SACRAMENTAL
@provenance ccc_id=1296 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1297 span=0..911 register=R2_SACRAMENTAL
Model of anointing symbolism, spiritual seal signification, and chrism consecration.
-/
structure AnointingAndSealSystem where
  oilAspectPresent : OilSymbolAspect → Bool
  allOilAspectsPresent : ∀ a : OilSymbolAspect, oilAspectPresent a = true
  distinctOilPurposes : OilAnointingKind → String
  oilPurposesMatchSpec : ∀ k : OilAnointingKind, distinctOilPurposes k = k.signifies
  fullerShareInChristMission : Bool
  lifeRadiatesChristAroma : Bool
  sealIndicatesAuthorityAndOwnership : Bool
  sealMarksSoldierOrServant : Bool
  sealAuthenticatesJuridicalAct : Bool
  christMarkedWithFathersSeal : Bool
  sealMeaning : SealSignification → Bool
  allSealMeaningsHold : ∀ s : SealSignification, sealMeaning s = true
  consecratorForRite : RiteTradition → ChrismConsecrator
  latinConsecratedByBishop : consecratorForRite .romanLatin = .diocesanBishop
  easternConsecratedByPatriarchOrBishop :
    consecratorForRite .byzantineEastern = .easternPatriarch ∨
    consecratorForRite .byzantineEastern = .diocesanBishop
  consecrationBelongsToCelebration : Bool
  holyThursdayChrismMass : Bool
  epiclesisConsecratesChrism : Bool
  antiocheneProtectiveIndelibleImagery : Bool

/--
@provenance ccc_id=1293 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1297 span=0..911 register=R2_SACRAMENTAL
Integrity predicate ensuring distinct oil semantics, seal significance, and episcopal chrism consecration.
-/
def AnointingAndSealSystem.isCoherent (a : AnointingAndSealSystem) : Bool :=
  a.fullerShareInChristMission &&
  a.lifeRadiatesChristAroma &&
  a.sealIndicatesAuthorityAndOwnership &&
  a.sealMarksSoldierOrServant &&
  a.sealAuthenticatesJuridicalAct &&
  a.christMarkedWithFathersSeal &&
  a.consecrationBelongsToCelebration &&
  a.holyThursdayChrismMass &&
  a.epiclesisConsecratesChrism &&
  a.antiocheneProtectiveIndelibleImagery

/--
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
Confirmation chrism carries a distinct sacramental signification from catechumenal oil and oil of the sick.
-/
theorem confirmation_chrism_distinct_from_other_oils (a : AnointingAndSealSystem) :
    a.distinctOilPurposes .confirmationChrism ≠ a.distinctOilPurposes .oilOfCatechumens ∧
    a.distinctOilPurposes .confirmationChrism ≠ a.distinctOilPurposes .oilOfTheSick ∧
    a.distinctOilPurposes .oilOfCatechumens ≠ a.distinctOilPurposes .oilOfTheSick := by
  rw [a.oilPurposesMatchSpec, a.oilPurposesMatchSpec, a.oilPurposesMatchSpec]
  decide

/-! ## Section 3: Liturgical Celebration & Essential Rite (`CCC 1298..1301`) -/

/--
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1299 span=0..672 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1301 span=0..148 register=R2_SACRAMENTAL
Celebration sequence and essential rite wrapping `Kernel.ConfirmationConfig` for both rites.
-/
structure ConfirmationCelebrationSystem where
  latinConfig : ConfirmationConfig
  byzantineConfig : ConfirmationConfig
  latinFormula : EssentialFormulaForm
  byzantineFormula : EssentialFormulaForm
  latinFormulaIsRoman : latinFormula = .romanSealFormula
  byzantineFormulaIsByzantine : byzantineFormula = .byzantineSealFormula
  byzantinePartAnointed : ByzantineAnointingPart → Bool
  allByzantinePartsAnointed : ∀ p : ByzantineAnointingPart, byzantinePartAnointed p = true
  renewsBaptismalPromisesWhenSeparate : Bool
  adultBaptismImmediateConfirmationEucharist : Bool
  extensionOfHandsGesture : Bool
  epiclesisInvokesGift : SevenfoldSpiritGift → Bool
  allEpiclesisGiftsInvoked : ∀ g : SevenfoldSpiritGift, epiclesisInvokesGift g = true
  concludingSignOfPeaceShowsCommunion : Bool
  riteStepPresent : ConfirmationRiteStep → Bool
  allRiteStepsPresent : ∀ st : ConfirmationRiteStep, riteStepPresent st = true
  latinConfigValid : latinConfig.isValid = true
  byzantineConfigValid : byzantineConfig.isValid = true

/--
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1301 span=0..148 register=R2_SACRAMENTAL
Integrity predicate over the liturgical sequence of Confirmation.
-/
def ConfirmationCelebrationSystem.isCoherent (c : ConfirmationCelebrationSystem) : Bool :=
  c.renewsBaptismalPromisesWhenSeparate &&
  c.adultBaptismImmediateConfirmationEucharist &&
  c.extensionOfHandsGesture &&
  c.concludingSignOfPeaceShowsCommunion &&
  c.latinConfig.isValid &&
  c.byzantineConfig.isValid

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
Essential-rite validity for both Latin and Byzantine celebrations entails capable ministry and indelible character.
-/
theorem celebration_entails_valid_ministers_and_character (c : ConfirmationCelebrationSystem) :
    (c.latinConfig.baseConfig.minister.role = .bishop ∨
      (c.latinConfig.baseConfig.minister.role = .priest ∧
        c.latinConfig.baseConfig.minister.hasCanonicalJurisdictionOrNecessity = true)) ∧
    (evaluateSacrament c.latinConfig.baseConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament c.byzantineConfig.baseConfig).character.indelible = true ∧
    (evaluateSacrament c.byzantineConfig.baseConfig).character.nonRepeatable = true ∧
    c.latinFormula ≠ c.byzantineFormula := by
  have hlm := confirmation_minister_bishop_or_faculty_priest c.latinConfigValid
  have hlc := confirmation_imprints_character c.latinConfigValid
  have hbc := confirmation_imprints_character c.byzantineConfigValid
  refine ⟨hlm, hlc.1, hbc.2.1, hbc.2.2, ?_⟩
  rw [c.latinFormulaIsRoman, c.byzantineFormulaIsByzantine]
  decide

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
Omitting sacred chrism renders `ConfirmationConfig.isValid` false.
-/
theorem missing_chrism_invalidates_confirmation (cfg : ConfirmationConfig)
    (h : cfg.sacredChrismAnointing = false) :
    cfg.isValid = false := by
  simp [ConfirmationConfig.isValid, h]

/--
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
Omitting laying on of hands renders `ConfirmationConfig.isValid` false.
-/
theorem missing_laying_on_of_hands_invalidates_confirmation (cfg : ConfirmationConfig)
    (h : cfg.layingOnOfHands = false) :
    cfg.isValid = false := by
  simp [ConfirmationConfig.isValid, h]

/-! ## Section 4: Effects, Indelible Character, & Non-Repeatability (`CCC 1302..1305`) -/

/--
@provenance ccc_id=1302 span=0..185 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1305 span=0..213 register=R2_SACRAMENTAL
Effects, Pentecost outpouring, and indelible character model for Confirmation.
-/
structure ConfirmationEffectsSystem where
  specialPentecostOutpouring : Bool
  increasesAndDeepensBaptismalGrace : Bool
  effectActive : ConfirmationEffectItem → Bool
  allEffectsActive : ∀ ef : ConfirmationEffectItem, effectActive ef = true
  giftIncreased : SevenfoldSpiritGift → Bool
  allGiftsIncreased : ∀ g : SevenfoldSpiritGift, giftIncreased g = true
  boldConfessionNotAshamedOfCross : Bool
  givenOnlyOnce : Bool
  imprintsIndelibleCharacter : Bool
  characterAttributeHolds : CharacterAttribute → Bool
  allCharacterAttributesHold : ∀ a : CharacterAttribute, characterAttributeHolds a = true
  perfectsCommonPriesthood : Bool
  quasiExOfficioPublicWitness : Bool

/--
@provenance ccc_id=1302 span=0..185 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1305 span=0..213 register=R2_SACRAMENTAL
Integrity predicate over Confirmation effects and indelible character invariants.
-/
def ConfirmationEffectsSystem.isCoherent (ef : ConfirmationEffectsSystem) : Bool :=
  ef.specialPentecostOutpouring &&
  ef.increasesAndDeepensBaptismalGrace &&
  ef.boldConfessionNotAshamedOfCross &&
  ef.givenOnlyOnce &&
  ef.imprintsIndelibleCharacter &&
  ef.perfectsCommonPriesthood &&
  ef.quasiExOfficioPublicWitness

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
Direct tie-in to `Kernel.SacramentsExt.character_imprinting_subset`: Confirmation carries character and cannot be repeated.
-/
theorem confirmation_is_non_repeatable_character_sacrament :
    SacramentKind.confirmation.hasCharacter = true ∧
    SacramentKind.confirmation.isRepeatable = false ∧
    SacramentKind.confirmation.category = .initiation := by
  have h := character_imprinting_subset .confirmation
  exact ⟨h.1.mpr (Or.inr (Or.inl rfl)), h.2 (by decide), rfl⟩

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
Attempting to re-confirm an already-confirmed person (ineligible recipient) fails validity.
-/
theorem reconfirmation_ineligible_invalid (cfg : ConfirmationConfig)
    (hinelig : cfg.baseConfig.recipient.eligibleRecipient = false) :
    cfg.isValid = false := by
  simp [ConfirmationConfig.isValid, SacramentalConfig.isValid, hinelig]

/-! ## Section 5: Recipient Eligibility, Maturity, Preparation, & Sponsor (`CCC 1306..1311`) -/

/--
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
@provenance ccc_id=1309 span=0..537 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1311 span=0..202 register=R2_SACRAMENTAL
Recipient eligibility, timing, maturity distinction, preparation, and sponsor model.
-/
structure ConfirmationRecipientSystem where
  baptizedNotYetConfirmedCanAndShould : Bool
  faithfulObligedAtAppropriateTime : Bool
  baptismValidWithoutConfirmation : Bool
  initiationIncompleteWithoutConfirmAndEuch : Bool
  latinCustomAgeOfDiscretion : Bool
  dangerOfDeathChildShouldBeConfirmed : Bool
  biologicalAgeDistinctFromSpiritualMaturity : Bool
  baptismalGraceNeedsNoRatification : Bool
  childrenCapableOfSpiritualMaturityAndMartyrdom : Bool
  prepPresent : PreparationElement → Bool
  allPrepElementsPresent : ∀ p : PreparationElement, prepPresent p = true
  mustBeInStateOfGraceForFruitfulReception : Bool
  penanceRecommendedForCleansing : Bool
  intensePrayerPreparesDocility : Bool
  sponsorFittinglySought : Bool
  baptismalGodparentPreferred : Bool
  sampleAgeOfReasonCandidate : CandidateState
  sampleAgeOfReasonDisposed : sampleAgeOfReasonCandidate.isFruitfullyDisposed = true
  sampleAgeOfReasonTiming : sampleAgeOfReasonCandidate.meetsLatinTiming = true
  sampleDangerChildCandidate : CandidateState
  sampleDangerChildTiming : sampleDangerChildCandidate.meetsLatinTiming = true
  sampleDangerChildUnderAge : sampleDangerChildCandidate.reachedAgeOfReason = false

/--
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
Integrity predicate over recipient eligibility, maturity, and preparation doctrine.
-/
def ConfirmationRecipientSystem.isCoherent (r : ConfirmationRecipientSystem) : Bool :=
  r.baptizedNotYetConfirmedCanAndShould &&
  r.faithfulObligedAtAppropriateTime &&
  r.baptismValidWithoutConfirmation &&
  r.initiationIncompleteWithoutConfirmAndEuch &&
  r.latinCustomAgeOfDiscretion &&
  r.dangerOfDeathChildShouldBeConfirmed &&
  r.biologicalAgeDistinctFromSpiritualMaturity &&
  r.baptismalGraceNeedsNoRatification &&
  r.childrenCapableOfSpiritualMaturityAndMartyrdom &&
  r.mustBeInStateOfGraceForFruitfulReception &&
  r.penanceRecommendedForCleansing &&
  r.intensePrayerPreparesDocility &&
  r.sponsorFittinglySought &&
  r.baptismalGodparentPreferred

/--
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
An unbaptized subject cannot validly receive Confirmation.
-/
theorem unbaptized_cannot_be_confirmed (cfg : ConfirmationConfig)
    (hunbap : cfg.subjectAlreadyBaptized = false) :
    cfg.isValid = false := by
  simp [ConfirmationConfig.isValid, hunbap]

/--
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
A baptized, unconfirmed child below the age of reason meets Latin timing criteria when in danger of death.
-/
theorem danger_of_death_overrides_age_of_reason (cs : CandidateState)
    (hbap : cs.isBaptized = true)
    (hnotc : cs.alreadyConfirmed = false)
    (hdanger : cs.inDangerOfDeath = true) :
    cs.meetsLatinTiming = true := by
  simp [CandidateState.meetsLatinTiming, CandidateState.isEligible, hbap, hnotc, hdanger]

/--
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
State-of-grace obstacle blocks fruitfulness (`isFruitful = false`) without negating validity (*ex opere operato*).
-/
theorem missing_grace_blocks_fruitfulness_not_validity (cfg : ConfirmationConfig)
    (hval : cfg.isValid = true)
    (hobst : cfg.baseConfig.recipient.freeOfMoralObstacle = false) :
    cfg.isValid = true ∧ cfg.isFruitful = false := by
  refine ⟨hval, ?_⟩
  simp [ConfirmationConfig.isFruitful, SacramentalConfig.isFruitful, hobst]

/-! ## Section 6: Ordinary & Extraordinary Ministers (`CCC 1312..1314`) -/

/--
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Ordinary and extraordinary minister doctrine across Eastern and Western Churches.
-/
structure ConfirmationMinisterSystem where
  originalMinisterIsBishop : Bool
  easternPriestConfirmsWithBlessedMyron : Bool
  latinAdultBaptismOrReceptionSameRule : Bool
  latinOrdinaryMinisterIsBishop : Bool
  bishopMayDelegateFacultyToPriest : Bool
  temporalSeparationHighlightsBishopRole : Bool
  bishopsAreApostolicSuccessorsFullOrders : Bool
  bishopAdministrationShowsApostolicBond : Bool
  anyPriestCanConfirmInDangerOfDeath : Bool
  churchDesiresNoChildDiesUnconfirmed : Bool
  dangerOfDeathConfig : ConfirmationConfig
  dangerOfDeathValid : dangerOfDeathConfig.isValid = true
  dangerOfDeathIsPriest : dangerOfDeathConfig.baseConfig.minister.role = .priest
  dangerOfDeathHasEmergency : dangerOfDeathConfig.baseConfig.context.isEmergencyNecessity = true

/--
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Integrity predicate over ordinary and extraordinary Confirmation ministry.
-/
def ConfirmationMinisterSystem.isCoherent (m : ConfirmationMinisterSystem) : Bool :=
  m.originalMinisterIsBishop &&
  m.easternPriestConfirmsWithBlessedMyron &&
  m.latinAdultBaptismOrReceptionSameRule &&
  m.latinOrdinaryMinisterIsBishop &&
  m.bishopMayDelegateFacultyToPriest &&
  m.temporalSeparationHighlightsBishopRole &&
  m.bishopsAreApostolicSuccessorsFullOrders &&
  m.bishopAdministrationShowsApostolicBond &&
  m.anyPriestCanConfirmInDangerOfDeath &&
  m.churchDesiresNoChildDiesUnconfirmed &&
  m.dangerOfDeathConfig.isValid

/--
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
A priest lacking canonical jurisdiction/faculty (and not in emergency danger of death) fails validity.
-/
theorem priest_without_faculty_cannot_confirm (cfg : ConfirmationConfig)
    (hsac : cfg.baseConfig.sacrament = .confirmation)
    (hpriest : cfg.baseConfig.minister.role = .priest)
    (hnofac : cfg.baseConfig.minister.hasCanonicalJurisdictionOrNecessity = false) :
    cfg.isValid = false := by
  simp [ConfirmationConfig.isValid, SacramentalConfig.isValid,
    SacramentalConfig.ministerCapable, hsac, hpriest, hnofac,
    show (MinisterialRole.priest == .bishop) = false by decide]

/--
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
A deacon or layperson can never validly administer Confirmation.
-/
theorem deacon_or_lay_cannot_confirm (cfg : ConfirmationConfig)
    (hsac : cfg.baseConfig.sacrament = .confirmation)
    (hrole : cfg.baseConfig.minister.role = .deacon ∨ cfg.baseConfig.minister.role = .layOrUnbaptized) :
    cfg.isValid = false := by
  rcases hrole with hd | hl
  · simp [ConfirmationConfig.isValid, SacramentalConfig.isValid,
      SacramentalConfig.ministerCapable, hsac, hd,
      show (MinisterialRole.deacon == .bishop) = false by decide,
      show (MinisterialRole.deacon == .priest) = false by decide]
  · simp [ConfirmationConfig.isValid, SacramentalConfig.isValid,
      SacramentalConfig.ministerCapable, hsac, hl,
      show (MinisterialRole.layOrUnbaptized == .bishop) = false by decide,
      show (MinisterialRole.layOrUnbaptized == .priest) = false by decide]

/--
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Minister case classifier separates valid episcopal/delegated/danger-of-death cases from invalid ones.
-/
theorem minister_case_classification_sound :
    MinisterCaseKind.latinOrdinaryBishop.canConfirmValidly = true ∧
    MinisterCaseKind.easternBaptizingPriestWithBlessedMyron.canConfirmValidly = true ∧
    MinisterCaseKind.latinPriestWithEpiscopalFaculty.canConfirmValidly = true ∧
    MinisterCaseKind.anyPriestInDangerOfDeath.canConfirmValidly = true ∧
    MinisterCaseKind.priestWithoutFacultyOutsideDanger.canConfirmValidly = false ∧
    MinisterCaseKind.deaconOrLayPerson.canConfirmValidly = false := by
  decide

/-! ## Section 7: Combined Model & `B39` (`CCC 1315..1321`) *In Brief* Entailments -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Complete doctrinal model aggregating all six substantive subsections of `CCC 1285..1314`.
-/
structure ConfirmationModel where
  economy : ConfirmationEconomy
  anointing : AnointingAndSealSystem
  celebration : ConfirmationCelebrationSystem
  effects : ConfirmationEffectsSystem
  recipients : ConfirmationRecipientSystem
  ministers : ConfirmationMinisterSystem
  economyCoherent : economy.isCoherent = true
  anointingCoherent : anointing.isCoherent = true
  celebrationCoherent : celebration.isCoherent = true
  effectsCoherent : effects.isCoherent = true
  recipientsCoherent : recipients.isCoherent = true
  ministersCoherent : ministers.isCoherent = true

/--
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
Explicit bridge premise capturing the specific Acts 8:14-17 Samaritan narrative cited in `In Brief` `1315`.
-/
def ScripturalNarrationBridge_1315 : Prop :=
  ∃ st : SpiritOutpouringStage, st = .apostolicLayingOnOfHands

/--
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
Explicit bridge premise capturing the confirmand's personal reception intention in `In Brief` `1319`.
-/
def CandidateIntentionBridge_1319 (m : ConfirmationModel) : Prop :=
  m.recipients.sampleAgeOfReasonCandidate.intendsToReceive = true ∧
  m.recipients.sampleAgeOfReasonCandidate.professesFaith = true

/--
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Explicit bridge premise linking celebration inside the Eucharistic liturgy to initiation unity in `In Brief` `1321`.
-/
def EucharisticSettingBridge_1321 (m : ConfirmationModel) : Prop :=
  m.economy.initiationTriadUnified = true ∧
  m.celebration.adultBaptismImmediateConfirmationEucharist = true

/--
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
Target predicate for `In Brief` `1315`: apostolic prayer and laying on of hands impart the Spirit after Baptism.
-/
def InBrief_1315 (m : ConfirmationModel) : Prop :=
  m.economy.stageWitnessed .apostolicLayingOnOfHands = true ∧
  m.economy.hebrewsListsBaptismAndHands = true ∧
  m.economy.perpetuatesPentecostGrace = true ∧
  ScripturalNarrationBridge_1315

/--
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
Target predicate for `In Brief` `1316`: perfection of baptismal grace, deeper filiation, Christ union, ecclesial bond, mission, and witness.
-/
def InBrief_1316 (m : ConfirmationModel) : Prop :=
  m.economy.completesBaptismalGrace = true ∧
  m.effects.effectActive .deeperDivineFiliation = true ∧
  m.effects.effectActive .firmerUnionWithChrist = true ∧
  m.effects.effectActive .perfectedEcclesialBond = true ∧
  m.effects.effectActive .strengthForWitnessAndDefense = true ∧
  m.anointing.fullerShareInChristMission = true

/--
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
Target predicate for `In Brief` `1317`: indelible spiritual character imprinting once in a lifetime.
-/
def InBrief_1317 (m : ConfirmationModel) : Prop :=
  m.effects.imprintsIndelibleCharacter = true ∧
  m.effects.givenOnlyOnce = true ∧
  m.effects.characterAttributeHolds .nonRepeatableSingleReception = true ∧
  SacramentKind.confirmation.hasCharacter = true ∧
  SacramentKind.confirmation.isRepeatable = false

/--
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
Target predicate for `In Brief` `1318`: Eastern immediate sequence emphasizing initiation unity vs. Latin age of reason and ordinary bishop minister.
-/
def InBrief_1318 (m : ConfirmationModel) : Prop :=
  m.economy.easternHighlightsInitiationUnity = true ∧
  m.economy.westernHighlightsApostolicEpiscopalBond = true ∧
  m.recipients.latinCustomAgeOfDiscretion = true ∧
  m.ministers.latinOrdinaryMinisterIsBishop = true ∧
  m.ministers.bishopAdministrationShowsApostolicBond = true

/--
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
Target predicate for `In Brief` `1319`: age-of-reason candidate requirements (faith, grace, intention, witness readiness).
-/
def InBrief_1319 (m : ConfirmationModel) : Prop :=
  m.recipients.sampleAgeOfReasonCandidate.professesFaith = true ∧
  m.recipients.sampleAgeOfReasonCandidate.inStateOfGrace = true ∧
  m.recipients.sampleAgeOfReasonCandidate.intendsToReceive = true ∧
  m.recipients.sampleAgeOfReasonCandidate.preparedForWitness = true ∧
  m.recipients.prepPresent .apostolicResponsibilityReadiness = true

/--
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
Target predicate for `In Brief` `1320`: essential rite across Roman and Byzantine formulas, chrism anointing, and laying on of hand.
-/
def InBrief_1320 (m : ConfirmationModel) : Prop :=
  m.celebration.latinConfig.sacredChrismAnointing = true ∧
  m.celebration.latinConfig.layingOnOfHands = true ∧
  m.celebration.latinConfig.isValid = true ∧
  m.celebration.byzantineConfig.isValid = true ∧
  m.celebration.latinFormula = .romanSealFormula ∧
  m.celebration.byzantineFormula = .byzantineSealFormula ∧
  (∀ p : ByzantineAnointingPart, m.celebration.byzantinePartAnointed p = true)

/--
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Target predicate for `In Brief` `1321`: baptismal promise renewal when separate and Eucharistic context expressing initiation unity.
-/
def InBrief_1321 (m : ConfirmationModel) : Prop :=
  m.celebration.renewsBaptismalPromisesWhenSeparate = true ∧
  m.economy.initiationTriadUnified = true ∧
  m.celebration.adultBaptismImmediateConfirmationEucharist = true

/--
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1315` (with explicit Samaritan-narrative bridge premise).
-/
theorem entails_InBrief_1315 (m : ConfirmationModel)
    (hbridge : ScripturalNarrationBridge_1315) : InBrief_1315 m := by
  have hec := m.economyCoherent
  simp only [ConfirmationEconomy.isCoherent, Bool.and_eq_true] at hec
  rcases hec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hheb⟩, hpent⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨m.economy.allStagesWitnessed .apostolicLayingOnOfHands, hheb, hpent, hbridge⟩

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1316`.
-/
theorem entails_InBrief_1316 (m : ConfirmationModel) : InBrief_1316 m := by
  have hec := m.economyCoherent
  simp only [ConfirmationEconomy.isCoherent, Bool.and_eq_true] at hec
  rcases hec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hcomp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have han := m.anointingCoherent
  simp only [AnointingAndSealSystem.isCoherent, Bool.and_eq_true] at han
  rcases han with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmiss, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hcomp,
    m.effects.allEffectsActive .deeperDivineFiliation,
    m.effects.allEffectsActive .firmerUnionWithChrist,
    m.effects.allEffectsActive .perfectedEcclesialBond,
    m.effects.allEffectsActive .strengthForWitnessAndDefense,
    hmiss⟩

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1317`.
-/
theorem entails_InBrief_1317 (m : ConfirmationModel) : InBrief_1317 m := by
  have hef := m.effectsCoherent
  simp only [ConfirmationEffectsSystem.isCoherent, Bool.and_eq_true] at hef
  rcases hef with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, honce⟩, hind⟩, _⟩, _⟩
  have hchar := confirmation_is_non_repeatable_character_sacrament
  exact ⟨hind, honce, m.effects.allCharacterAttributesHold .nonRepeatableSingleReception,
    hchar.1, hchar.2.1⟩

/--
@provenance ccc_id=1292 span=0..351 register=R2_SACRAMENTAL
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1318`.
-/
theorem entails_InBrief_1318 (m : ConfirmationModel) : InBrief_1318 m := by
  have hec := m.economyCoherent
  simp only [ConfirmationEconomy.isCoherent, Bool.and_eq_true] at hec
  rcases hec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, heast⟩, hwest⟩
  have hrec := m.recipientsCoherent
  simp only [ConfirmationRecipientSystem.isCoherent, Bool.and_eq_true] at hrec
  rcases hrec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hage⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hmin := m.ministersCoherent
  simp only [ConfirmationMinisterSystem.isCoherent, Bool.and_eq_true] at hmin
  rcases hmin with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlord⟩, _⟩, _⟩, _⟩, hapost⟩, _⟩, _⟩, _⟩
  exact ⟨heast, hwest, hage, hlord, hapost⟩

/--
@provenance ccc_id=1309 span=0..537 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1319` (exposing personal intention bridge explicitly).
-/
theorem entails_InBrief_1319 (m : ConfirmationModel)
    (hbridge : CandidateIntentionBridge_1319 m) : InBrief_1319 m := by
  have hdisp := m.recipients.sampleAgeOfReasonDisposed
  simp only [CandidateState.isFruitfullyDisposed, Bool.and_eq_true] at hdisp
  rcases hdisp with ⟨⟨⟨⟨_, hgrace⟩, _⟩, _⟩, hwit⟩
  exact ⟨hbridge.2, hgrace, hbridge.1, hwit,
    m.recipients.allPrepElementsPresent .apostolicResponsibilityReadiness⟩

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1320`.
-/
theorem entails_InBrief_1320 (m : ConfirmationModel) : InBrief_1320 m := by
  have hlv := m.celebration.latinConfigValid
  simp only [ConfirmationConfig.isValid, Bool.and_eq_true] at hlv
  rcases hlv with ⟨⟨⟨⟨⟨_, _⟩, hchr⟩, hhands⟩, _⟩, _⟩
  exact ⟨hchr, hhands, m.celebration.latinConfigValid, m.celebration.byzantineConfigValid,
    m.celebration.latinFormulaIsRoman, m.celebration.byzantineFormulaIsByzantine,
    m.celebration.allByzantinePartsAnointed⟩

/--
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1321` (with explicit Eucharistic-setting bridge).
-/
theorem entails_InBrief_1321 (m : ConfirmationModel)
    (hbridge : EucharisticSettingBridge_1321 m) : InBrief_1321 m := by
  have hcel := m.celebrationCoherent
  simp only [ConfirmationCelebrationSystem.isCoherent, Bool.and_eq_true] at hcel
  rcases hcel with ⟨⟨⟨⟨⟨hren, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hren, hbridge.1, hbridge.2⟩

/--
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Complete `B39` (`CCC 1315..1321`) body-to-*In Brief* entailment bundle.
-/
theorem entails_B39_complete (m : ConfirmationModel)
    (hb15 : ScripturalNarrationBridge_1315)
    (hb19 : CandidateIntentionBridge_1319 m)
    (hb21 : EucharisticSettingBridge_1321 m) :
    InBrief_1315 m ∧ InBrief_1316 m ∧ InBrief_1317 m ∧ InBrief_1318 m ∧
    InBrief_1319 m ∧ InBrief_1320 m ∧ InBrief_1321 m :=
  ⟨entails_InBrief_1315 m hb15,
   entails_InBrief_1316 m,
   entails_InBrief_1317 m,
   entails_InBrief_1318 m,
   entails_InBrief_1319 m hb19,
   entails_InBrief_1320 m,
   entails_InBrief_1321 m hb21⟩

/-! ## Section 8: Non-Degenerate Constructive Model Witness & Adversarial Checks -/

private def witnessConfirmationIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "confirm_with_chrism"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
Concrete valid Roman-rite episcopal Confirmation configuration.
-/
def witnessLatinBishopConfig : ConfirmationConfig :=
  { baseConfig :=
      { sacrament := .confirmation
        matter := { kind := .confirmation, isProperMatter := true, physicalSign := "sacred_chrism" }
        form := { kind := .confirmation, isProperForm := true, trinitarianInvocation := false }
        minister := { role := .bishop, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        intention := witnessConfirmationIntention
        recipient :=
          { isLivingHuman := true
            eligibleRecipient := true
            hasFaithOrEcclesialProxy := true
            freeOfMoralObstacle := true
            openToGrace := true }
        context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
    sacredChrismAnointing := true
    layingOnOfHands := true
    ministerIsBishopOrDelegatedPriest := true
    subjectAlreadyBaptized := true
    perfectsBaptismalGrace := true
    bestowsSevenfoldSpiritGifts := true
    imprintsIndelibleCharacter := true
    strengthensMissionaryWitness := true }

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
Concrete valid Byzantine-rite Confirmation configuration (baptizing priest with consecrated myron).
-/
def witnessByzantinePriestConfig : ConfirmationConfig :=
  { baseConfig :=
      { sacrament := .confirmation
        matter := { kind := .confirmation, isProperMatter := true, physicalSign := "consecrated_myron" }
        form := { kind := .confirmation, isProperForm := true, trinitarianInvocation := false }
        minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        intention := witnessConfirmationIntention
        recipient :=
          { isLivingHuman := true
            eligibleRecipient := true
            hasFaithOrEcclesialProxy := true
            freeOfMoralObstacle := true
            openToGrace := true }
        context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
    sacredChrismAnointing := true
    layingOnOfHands := true
    ministerIsBishopOrDelegatedPriest := true
    subjectAlreadyBaptized := true
    perfectsBaptismalGrace := true
    bestowsSevenfoldSpiritGifts := true
    imprintsIndelibleCharacter := true
    strengthensMissionaryWitness := true }

/--
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Concrete valid danger-of-death Confirmation configuration administered by any priest.
-/
def witnessDangerOfDeathPriestConfig : ConfirmationConfig :=
  { baseConfig :=
      { sacrament := .confirmation
        matter := { kind := .confirmation, isProperMatter := true, physicalSign := "sacred_chrism" }
        form := { kind := .confirmation, isProperForm := true, trinitarianInvocation := false }
        minister := { role := .priest, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
        intention := witnessConfirmationIntention
        recipient :=
          { isLivingHuman := true
            eligibleRecipient := true
            hasFaithOrEcclesialProxy := true
            freeOfMoralObstacle := true
            openToGrace := true }
        context := { isEmergencyNecessity := true, followsLiturgicalNorms := true } }
    sacredChrismAnointing := true
    layingOnOfHands := true
    ministerIsBishopOrDelegatedPriest := true
    subjectAlreadyBaptized := true
    perfectsBaptismalGrace := true
    bestowsSevenfoldSpiritGifts := true
    imprintsIndelibleCharacter := true
    strengthensMissionaryWitness := true }

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Constructive non-degenerate witness of the entire `ConfirmationModel`.
-/
def canonicalConfirmationModel : ConfirmationModel :=
  { economy :=
      { initiationTriadUnified := true
        completesBaptismalGrace := true
        tightensEcclesialBond := true
        confersSpecialSpiritStrength := true
        obligesFaithWitnessAndDefense := true
        stageWitnessed := fun _ => true
        allStagesWitnessed := fun _ => rfl
        hebrewsListsBaptismAndHands := true
        perpetuatesPentecostGrace := true
        chrismAddedEarlyToHands := true
        christianMeansAnointed := true
        titleForRite := fun
          | .byzantineEastern => .chrismationMyron
          | .romanLatin => .confirmation
        easternUsesChrismation := rfl
        westernUsesConfirmation := rfl
        earlyUnityDoubleSacrament := true
        temporalSeparationForBishop := true
        priestNeedsBishopConsecratedMyron := true
        romanPriestlyChrismSignifiesOffices := true
        romanAdultSinglePostBaptismalAnointing := true
        easternHighlightsInitiationUnity := true
        westernHighlightsApostolicEpiscopalBond := true }
    anointing :=
      { oilAspectPresent := fun _ => true
        allOilAspectsPresent := fun _ => rfl
        distinctOilPurposes := OilAnointingKind.signifies
        oilPurposesMatchSpec := fun _ => rfl
        fullerShareInChristMission := true
        lifeRadiatesChristAroma := true
        sealIndicatesAuthorityAndOwnership := true
        sealMarksSoldierOrServant := true
        sealAuthenticatesJuridicalAct := true
        christMarkedWithFathersSeal := true
        sealMeaning := fun _ => true
        allSealMeaningsHold := fun _ => rfl
        consecratorForRite := fun
          | .romanLatin => .diocesanBishop
          | .byzantineEastern => .easternPatriarch
        latinConsecratedByBishop := rfl
        easternConsecratedByPatriarchOrBishop := Or.inl rfl
        consecrationBelongsToCelebration := true
        holyThursdayChrismMass := true
        epiclesisConsecratesChrism := true
        antiocheneProtectiveIndelibleImagery := true }
    celebration :=
      { latinConfig := witnessLatinBishopConfig
        byzantineConfig := witnessByzantinePriestConfig
        latinFormula := .romanSealFormula
        byzantineFormula := .byzantineSealFormula
        latinFormulaIsRoman := rfl
        byzantineFormulaIsByzantine := rfl
        byzantinePartAnointed := fun _ => true
        allByzantinePartsAnointed := fun _ => rfl
        renewsBaptismalPromisesWhenSeparate := true
        adultBaptismImmediateConfirmationEucharist := true
        extensionOfHandsGesture := true
        epiclesisInvokesGift := fun _ => true
        allEpiclesisGiftsInvoked := fun _ => rfl
        concludingSignOfPeaceShowsCommunion := true
        riteStepPresent := fun _ => true
        allRiteStepsPresent := fun _ => rfl
        latinConfigValid := by decide
        byzantineConfigValid := by decide }
    effects :=
      { specialPentecostOutpouring := true
        increasesAndDeepensBaptismalGrace := true
        effectActive := fun _ => true
        allEffectsActive := fun _ => rfl
        giftIncreased := fun _ => true
        allGiftsIncreased := fun _ => rfl
        boldConfessionNotAshamedOfCross := true
        givenOnlyOnce := true
        imprintsIndelibleCharacter := true
        characterAttributeHolds := fun _ => true
        allCharacterAttributesHold := fun _ => rfl
        perfectsCommonPriesthood := true
        quasiExOfficioPublicWitness := true }
    recipients :=
      { baptizedNotYetConfirmedCanAndShould := true
        faithfulObligedAtAppropriateTime := true
        baptismValidWithoutConfirmation := true
        initiationIncompleteWithoutConfirmAndEuch := true
        latinCustomAgeOfDiscretion := true
        dangerOfDeathChildShouldBeConfirmed := true
        biologicalAgeDistinctFromSpiritualMaturity := true
        baptismalGraceNeedsNoRatification := true
        childrenCapableOfSpiritualMaturityAndMartyrdom := true
        prepPresent := fun _ => true
        allPrepElementsPresent := fun _ => rfl
        mustBeInStateOfGraceForFruitfulReception := true
        penanceRecommendedForCleansing := true
        intensePrayerPreparesDocility := true
        sponsorFittinglySought := true
        baptismalGodparentPreferred := true
        sampleAgeOfReasonCandidate :=
          { isBaptized := true
            alreadyConfirmed := false
            reachedAgeOfReason := true
            inDangerOfDeath := false
            inStateOfGrace := true
            professesFaith := true
            intendsToReceive := true
            preparedForWitness := true
            hasSponsor := true
            prayedWithDocility := true }
        sampleAgeOfReasonDisposed := by decide
        sampleAgeOfReasonTiming := by decide
        sampleDangerChildCandidate :=
          { isBaptized := true
            alreadyConfirmed := false
            reachedAgeOfReason := false
            inDangerOfDeath := true
            inStateOfGrace := true
            professesFaith := false
            intendsToReceive := false
            preparedForWitness := false
            hasSponsor := true
            prayedWithDocility := false }
        sampleDangerChildTiming := by decide
        sampleDangerChildUnderAge := rfl }
    ministers :=
      { originalMinisterIsBishop := true
        easternPriestConfirmsWithBlessedMyron := true
        latinAdultBaptismOrReceptionSameRule := true
        latinOrdinaryMinisterIsBishop := true
        bishopMayDelegateFacultyToPriest := true
        temporalSeparationHighlightsBishopRole := true
        bishopsAreApostolicSuccessorsFullOrders := true
        bishopAdministrationShowsApostolicBond := true
        anyPriestCanConfirmInDangerOfDeath := true
        churchDesiresNoChildDiesUnconfirmed := true
        dangerOfDeathConfig := witnessDangerOfDeathPriestConfig
        dangerOfDeathValid := by decide
        dangerOfDeathIsPriest := rfl
        dangerOfDeathHasEmergency := rfl }
    economyCoherent := by decide
    anointingCoherent := by decide
    celebrationCoherent := by decide
    effectsCoherent := by decide
    recipientsCoherent := by decide
    ministersCoherent := by decide }

/--
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
Valid Confirmation configuration with a moral obstacle blocking fruitfulness (*ex opere operantis*).
-/
def witnessUnfruitfulConfig : ConfirmationConfig :=
  { witnessLatinBishopConfig with
      baseConfig :=
        { witnessLatinBishopConfig.baseConfig with
            recipient :=
              { witnessLatinBishopConfig.baseConfig.recipient with
                  freeOfMoralObstacle := false } } }

/--
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Attempted Confirmation by a priest lacking canonical faculty outside emergency danger of death.
-/
def witnessNoFacultyPriestConfig : ConfirmationConfig :=
  { witnessLatinBishopConfig with
      baseConfig :=
        { witnessLatinBishopConfig.baseConfig with
            minister :=
              { role := .priest
                isInStateOfGrace := true
                hasCanonicalJurisdictionOrNecessity := false } } }

/--
@provenance ccc_id=1289 span=0..607 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Non-degeneracy witness theorem: proves multi-element separation across all major carriers,
valid/invalid/unfruitful separation on `ConfirmationConfig`, and full `B39` entailment on
`canonicalConfirmationModel`.
-/
theorem canonicalConfirmationModel_nondegenerate :
    (RiteTradition.romanLatin ≠ RiteTradition.byzantineEastern) ∧
    (ConfirmationTitle.chrismationMyron ≠ ConfirmationTitle.confirmation) ∧
    (OilAnointingKind.confirmationChrism ≠ OilAnointingKind.oilOfCatechumens ∧
      OilAnointingKind.confirmationChrism ≠ OilAnointingKind.oilOfTheSick) ∧
    (EssentialFormulaForm.romanSealFormula ≠ EssentialFormulaForm.byzantineSealFormula) ∧
    (MaturityDimension.naturalBiologicalAge ≠ MaturityDimension.spiritualMaturityByGrace) ∧
    (ByzantineAnointingPart.forehead ≠ ByzantineAnointingPart.feet) ∧
    (SevenfoldSpiritGift.wisdom ≠ SevenfoldSpiritGift.wonderAndAweFear) ∧
    (witnessLatinBishopConfig.isValid = true ∧ witnessLatinBishopConfig.isFruitful = true) ∧
    (witnessDangerOfDeathPriestConfig.isValid = true ∧
      witnessDangerOfDeathPriestConfig.isFruitful = true) ∧
    (witnessUnfruitfulConfig.isValid = true ∧ witnessUnfruitfulConfig.isFruitful = false) ∧
    ({ witnessLatinBishopConfig with sacredChrismAnointing := false }.isValid = false) ∧
    ({ witnessLatinBishopConfig with layingOnOfHands := false }.isValid = false) ∧
    ({ witnessLatinBishopConfig with subjectAlreadyBaptized := false }.isValid = false) ∧
    (witnessNoFacultyPriestConfig.isValid = false) ∧
    (InBrief_1315 canonicalConfirmationModel ∧
      InBrief_1316 canonicalConfirmationModel ∧
      InBrief_1317 canonicalConfirmationModel ∧
      InBrief_1318 canonicalConfirmationModel ∧
      InBrief_1319 canonicalConfirmationModel ∧
      InBrief_1320 canonicalConfirmationModel ∧
      InBrief_1321 canonicalConfirmationModel) := by
  have hb39 := entails_B39_complete canonicalConfirmationModel
    ⟨.apostolicLayingOnOfHands, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  refine ⟨by decide, by decide, ⟨by decide, by decide⟩, by decide, by decide,
    by decide, by decide,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by decide,
    hb39⟩

/-! ## Section 9: Structural Provenance Anchoring for All 37 Paragraphs (`CCC 1285..1321`) -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1286 span=0..445 register=R2_SACRAMENTAL
@provenance ccc_id=1287 span=0..574 register=R2_SACRAMENTAL
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1289 span=0..607 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1291 span=0..639 register=R2_SACRAMENTAL
@provenance ccc_id=1292 span=0..351 register=R2_SACRAMENTAL
@provenance ccc_id=1293 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1295 span=0..338 register=R2_SACRAMENTAL
@provenance ccc_id=1296 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1297 span=0..911 register=R2_SACRAMENTAL
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1299 span=0..672 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1301 span=0..148 register=R2_SACRAMENTAL
@provenance ccc_id=1302 span=0..185 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1305 span=0..213 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
@provenance ccc_id=1309 span=0..537 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1311 span=0..202 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Exhaustive list of all 37 `ProvenanceSpan` records for `P2_08_SacramentOfConfirmation`.
-/
def confirmationSpans : List ProvenanceSpan :=
  [ { cccId := 1285, spanStart := 0, spanEnd := 564, register := .R2_SACRAMENTAL }
  , { cccId := 1286, spanStart := 0, spanEnd := 445, register := .R2_SACRAMENTAL }
  , { cccId := 1287, spanStart := 0, spanEnd := 574, register := .R2_SACRAMENTAL }
  , { cccId := 1288, spanStart := 0, spanEnd := 541, register := .R2_SACRAMENTAL }
  , { cccId := 1289, spanStart := 0, spanEnd := 607, register := .R2_SACRAMENTAL }
  , { cccId := 1290, spanStart := 0, spanEnd := 676, register := .R2_SACRAMENTAL }
  , { cccId := 1291, spanStart := 0, spanEnd := 639, register := .R2_SACRAMENTAL }
  , { cccId := 1292, spanStart := 0, spanEnd := 351, register := .R2_SACRAMENTAL }
  , { cccId := 1293, spanStart := 0, spanEnd := 477, register := .R2_SACRAMENTAL }
  , { cccId := 1294, spanStart := 0, spanEnd := 557, register := .R2_SACRAMENTAL }
  , { cccId := 1295, spanStart := 0, spanEnd := 338, register := .R2_SACRAMENTAL }
  , { cccId := 1296, spanStart := 0, spanEnd := 446, register := .R2_SACRAMENTAL }
  , { cccId := 1297, spanStart := 0, spanEnd := 911, register := .R2_SACRAMENTAL }
  , { cccId := 1298, spanStart := 0, spanEnd := 364, register := .R2_SACRAMENTAL }
  , { cccId := 1299, spanStart := 0, spanEnd := 672, register := .R2_SACRAMENTAL }
  , { cccId := 1300, spanStart := 0, spanEnd := 667, register := .R2_SACRAMENTAL }
  , { cccId := 1301, spanStart := 0, spanEnd := 148, register := .R2_SACRAMENTAL }
  , { cccId := 1302, spanStart := 0, spanEnd := 185, register := .R2_SACRAMENTAL }
  , { cccId := 1303, spanStart := 0, spanEnd := 903, register := .R2_SACRAMENTAL }
  , { cccId := 1304, spanStart := 0, spanEnd := 301, register := .R2_SACRAMENTAL }
  , { cccId := 1305, spanStart := 0, spanEnd := 213, register := .R2_SACRAMENTAL }
  , { cccId := 1306, spanStart := 0, spanEnd := 373, register := .R2_SACRAMENTAL }
  , { cccId := 1307, spanStart := 0, spanEnd := 226, register := .R2_SACRAMENTAL }
  , { cccId := 1308, spanStart := 0, spanEnd := 659, register := .R2_SACRAMENTAL }
  , { cccId := 1309, spanStart := 0, spanEnd := 537, register := .R2_SACRAMENTAL }
  , { cccId := 1310, spanStart := 0, spanEnd := 286, register := .R2_SACRAMENTAL }
  , { cccId := 1311, spanStart := 0, spanEnd := 202, register := .R2_SACRAMENTAL }
  , { cccId := 1312, spanStart := 0, spanEnd := 584, register := .R2_SACRAMENTAL }
  , { cccId := 1313, spanStart := 0, spanEnd := 648, register := .R2_SACRAMENTAL }
  , { cccId := 1314, spanStart := 0, spanEnd := 257, register := .R2_SACRAMENTAL }
  , { cccId := 1315, spanStart := 0, spanEnd := 384, register := .R2_SACRAMENTAL }
  , { cccId := 1316, spanStart := 0, spanEnd := 343, register := .R2_SACRAMENTAL }
  , { cccId := 1317, spanStart := 0, spanEnd := 173, register := .R2_SACRAMENTAL }
  , { cccId := 1318, spanStart := 0, spanEnd := 422, register := .R2_SACRAMENTAL }
  , { cccId := 1319, spanStart := 0, spanEnd := 291, register := .R2_SACRAMENTAL }
  , { cccId := 1320, spanStart := 0, spanEnd := 410, register := .R2_SACRAMENTAL }
  , { cccId := 1321, spanStart := 0, spanEnd := 276, register := .R2_SACRAMENTAL } ]

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
All 37 `confirmationSpans` match exact `ParagraphNode` bounds and registers inside `p2Chunk04 ++ p2Chunk05`.
-/
theorem confirmationSpans_fit_pillar2 :
    confirmationSpans.length = 37 ∧
    confirmationSpans.all (fun s => (p2Chunk04 ++ p2Chunk05).any (fun n => s.fitsNode n)) = true := by
  decide

end FormalCCC.BlindA.Pillar2.SacramentOfConfirmation
