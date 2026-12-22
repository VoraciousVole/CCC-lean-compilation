import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.SacramentOfConfirmation
import FormalCCC.ImplicitPremises.Pillar2.SacramentOfConfirmation

/-!
Adjudicated canonical formalization of Cluster `P2_08_SacramentOfConfirmation`
(`CCC 1285..1321`, `37` paragraphs, all `R2_SACRAMENTAL`, `inBriefBlock_39` / `B39`).

Independent audit against `data/normalized/paragraphs.jsonl`, `structural_index.json`,
`FormalCCC/Kernel/SacramentsExt.lean`, and `FormalCCC/BlindA/Pillar2/SacramentOfConfirmation.lean`:
1. Verifies all `37` structural nodes (`1285..1321`), exact primary register counts
   (`0 R1_ONTOLOGY`, `37 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `0 R4_PASTORAL`), exact
   secondary register counts (`6 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`, `5 R3_DEONTIC`,
   `3 R4_PASTORAL`), universal node validity, and impossibility of any primary
   `PastoralAnchor`.
2. Refines `BlindA` on structural and textual rigor:
   - `BlindA`'s `ConfirmationModel` embedded `economyCoherent`, `celebrationCoherent`,
     `allStagesWitnessed`, etc. inside the model structure, locking out counterfeit
     `M_heretic` mutants without `Body`. Here we separate `CanonicalConfirmationModel`
     (unconstrained carriers and toggleable flags) from `CanonicalConfirmationBody`.
   - `CCC 1304` explicitly affirms character imprinting on the soul and single reception,
     so `1317` closes directly with zero bridge premise (alongside `1316` and `1320`).
   - `CCC 1315` (`IP-1800`: Acts 8:14-17 Samaria), `CCC 1318` (`IP-1801`: Eastern
     immediate Eucharist generalization), `CCC 1319` (`IP-1802`: personal intention;
     `IP-1803`: ecclesial and temporal witness scope), and `CCC 1321` (`IP-1804`:
     general norm of celebrating Confirmation during the Eucharist) are isolated
     cleanly in `FormalCCC.ImplicitPremises.Pillar2.SacramentOfConfirmation`.
3. Tightened Option B alignment:
   - Projects all shared `Ω₀` ontological singletons for exact `= rfl` binding.
   - Keeps `Person` abstract with `personHasSanctifyingGrace` (downstream `Ω₀` models
     bind `fun p => (Ω₀.personLedger p).hasSanctifyingGrace`, never `isBaptized` for grace).
   - Factors all `ConfirmationConfig.baseConfig` instances cleanly for `Ω₀.toSacramentalConfig`
     binding.
4. Zero vacuous `True` theorems; zero forbidden tokens; zero verbatim CCC prose overlaps.
-/

namespace FormalCCC.Adjudicated.Pillar2.SacramentOfConfirmation

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.SacramentOfConfirmation
open FormalCCC.BlindA.Pillar2.SacramentOfConfirmation
  (RiteTradition ConfirmationTitle ChrismConsecrator OilAnointingKind OilSymbolAspect
   SealSignification SpiritOutpouringStage ConfirmationRiteStep ByzantineAnointingPart
   EssentialFormulaForm SevenfoldSpiritGift ConfirmationEffectItem CharacterAttribute
   MaturityDimension PreparationElement MinisterCaseKind CandidateState InitiationProgress
   ConfirmationModel)

/-! ## Section 1: Cluster Reference, Block `B39` Alignment, & Zero `R4_PASTORAL` Proof -/

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Verified cluster descriptor for `P2_08_SacramentOfConfirmation` (`CCC 1285..1321`).
-/
def adjClusterRef_P2_08 : ClusterRef :=
  { clusterId := "P2_08_SacramentOfConfirmation"
    pillar := 2
    startId := 1285
    endId := 1321
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Ordered slice of all `37` structural nodes (`CCC 1285..1321`) from `p2Chunk04` and `p2Chunk05`.
-/
def adjConfirmationNodes : List ParagraphNode :=
  p2Chunk04.drop 19 ++ p2Chunk05.take 6

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Structural alignment theorem verifying `inBriefBlock_39` (`B39`), exact `37`-node sequence
(`1285..1321`), exact primary register counts (`0 R1`, `37 R2`, `0 R3`, `0 R4`), exact
secondary register counts (`6 R1`, `0 R2`, `5 R3`, `3 R4`), universal node validity, and
impossibility of any primary `PastoralAnchor`.
-/
theorem adjudicated_inBriefBlock_B39_aligned :
    adjClusterRef_P2_08.isValid = true ∧
    inBriefBlock_39.blockId = "B39" ∧
    inBriefBlock_39.pillar = 2 ∧
    blockValid inBriefBlock_39 = true ∧
    inBriefBlock_39.isCrossArticle = false ∧
    inBriefBlock_39.bodyIds = List.range' 1285 30 ∧
    inBriefBlock_39.inBriefIds = List.range' 1315 7 ∧
    adjConfirmationNodes.length = 37 ∧
    adjConfirmationNodes.map (·.cccId) = List.range' 1285 37 ∧
    adjConfirmationNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 0 ∧
    adjConfirmationNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 37 ∧
    adjConfirmationNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjConfirmationNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    adjConfirmationNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 6 ∧
    adjConfirmationNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 0 ∧
    adjConfirmationNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 5 ∧
    adjConfirmationNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 3 ∧
    adjConfirmationNodes.all nodeValid = true ∧
    (∀ pa : PastoralAnchor, pa.node ∈ adjConfirmationNodes → False) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro pa hmem
  have hsac :
      adjConfirmationNodes.all (fun n => n.primaryRegister == .R2_SACRAMENTAL) = true := rfl
  have hchk := List.all_eq_true.mp hsac pa.node hmem
  rw [pa.isPastoral] at hchk
  cases hchk

/-! ## Section 2: Frozen Canonical Structures (Tightened Option B & Counterfeit-Satisfiable) -/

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
Canonical adjudicated model for `P2_08_SacramentOfConfirmation` (`CCC 1285..1321`).

Tightened Option B & Counterfeit-Satisfiability invariants:
- Projects all shared ontological singletons for exact `= rfl` binding to `Ω₀`.
- Keeps `Person` abstract with `personHasSanctifyingGrace` (downstream `Ω₀` models bind
  `fun p => (Ω₀.personLedger p).hasSanctifyingGrace`, never `isBaptized` for grace).
- Leaves every carrier, configuration, and toggleable flag completely unconstrained outside
  `CanonicalConfirmationBody`, guaranteeing explicit `M_heretic` witnesses without `Body`.
-/
structure CanonicalConfirmationModel where
  -- Shared `Ω₀`-alignable ontological singletons
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  analogical : AnalogicalPredicationSystem
  primaryCausality : PrimaryCausality
  creationGoodness : CreationGoodness
  privatio : PrivatioBoni
  humanNature : CompositeHumanNature
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  -- Shared `Ω₀`-alignable person carrier (read `hasSanctifyingGrace`, NOT `isBaptized`)
  Person : Type
  preConfirmPerson : Person
  postConfirmPerson : Person
  unbaptizedPerson : Person
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personHasConfirmCharacter : Person → Bool
  personReachedAgeOfReason : Person → Bool
  -- Unconstrained rite & formula carriers (counterfeit-satisfiable without `Body`)
  RiteCarrier : Type
  latinRite : RiteCarrier
  easternRite : RiteCarrier
  titleForRite : RiteTradition → ConfirmationTitle
  consecratorForRite : RiteTradition → ChrismConsecrator
  latinFormula : EssentialFormulaForm
  byzantineFormula : EssentialFormulaForm
  -- Kernel `ConfirmationConfig` instances covering valid, emergency, unfruitful, and invalid cases
  latinBishopCfg : ConfirmationConfig
  byzantinePriestCfg : ConfirmationConfig
  delegatedPriestCfg : ConfirmationConfig
  dangerOfDeathPriestCfg : ConfirmationConfig
  unfruitfulCfg : ConfirmationConfig
  noFacultyPriestCfg : ConfirmationConfig
  deaconAttemptCfg : ConfirmationConfig
  layAttemptCfg : ConfirmationConfig
  unbaptizedAttemptCfg : ConfirmationConfig
  reconfirmAttemptCfg : ConfirmationConfig
  missingChrismCfg : ConfirmationConfig
  missingHandsCfg : ConfirmationConfig
  -- Economy, apostolic origin, & dual rite development (`1285..1292`)
  initiationTriadUnified : Bool
  completesBaptismalGrace : Bool
  tightensEcclesialBond : Bool
  confersSpecialSpiritStrength : Bool
  obligesFaithWitnessAndDefense : Bool
  stageWitnessed : SpiritOutpouringStage → Bool
  hebrewsListsBaptismAndHands : Bool
  perpetuatesPentecostGrace : Bool
  chrismAddedEarlyToHands : Bool
  christianMeansAnointed : Bool
  earlyUnityDoubleSacrament : Bool
  temporalSeparationForBishop : Bool
  priestNeedsBishopConsecratedMyron : Bool
  romanPriestlyChrismSignifiesOffices : Bool
  romanAdultSinglePostBaptismalAnointing : Bool
  easternHighlightsInitiationUnity : Bool
  westernHighlightsApostolicEpiscopalBond : Bool
  -- Anointing, seal, & chrism consecration (`1293..1297`)
  oilAspectPresent : OilSymbolAspect → Bool
  distinctOilPurposes : OilAnointingKind → String
  fullerShareInChristMission : Bool
  lifeRadiatesChristAroma : Bool
  sealIndicatesAuthorityAndOwnership : Bool
  sealMarksSoldierOrServant : Bool
  sealAuthenticatesJuridicalAct : Bool
  christMarkedWithFathersSeal : Bool
  sealMeaning : SealSignification → Bool
  consecrationBelongsToCelebration : Bool
  holyThursdayChrismMass : Bool
  epiclesisConsecratesChrism : Bool
  antiocheneProtectiveIndelibleImagery : Bool
  -- Celebration & essential rite (`1298..1301`)
  byzantinePartAnointed : ByzantineAnointingPart → Bool
  renewsBaptismalPromisesWhenSeparate : Bool
  adultImmediateConfirmationEucharist : Bool
  extensionOfHandsGesture : Bool
  epiclesisInvokesGift : SevenfoldSpiritGift → Bool
  concludingSignOfPeaceShowsCommunion : Bool
  riteStepPresent : ConfirmationRiteStep → Bool
  -- Effects & indelible character (`1302..1305`)
  specialPentecostOutpouring : Bool
  increasesAndDeepensBaptismalGrace : Bool
  effectActive : ConfirmationEffectItem → Bool
  giftIncreased : SevenfoldSpiritGift → Bool
  boldConfessionNotAshamedOfCross : Bool
  givenOnlyOnce : Bool
  imprintsIndelibleCharacterOnSoul : Bool
  characterAttributeHolds : CharacterAttribute → Bool
  perfectsCommonPriesthood : Bool
  quasiExOfficioPublicWitness : Bool
  -- Toggleable anti-error flags (constrained strictly in `CanonicalConfirmationBody`)
  biologicalAgeEqualsSpiritualMaturity : Bool
  baptismalGraceNeedsRatification : Bool
  exOpereOperatoDependsOnMinisterHoliness : Bool
  confirmationIsRepeatable : Bool
  -- Recipient eligibility, preparation, & sponsor (`1306..1311`)
  baptizedNotYetConfirmedCanAndShould : Bool
  faithfulObligedAtAppropriateTime : Bool
  baptismValidWithoutConfirmation : Bool
  initiationIncompleteWithoutConfirmAndEuch : Bool
  latinCustomAgeOfDiscretion : Bool
  dangerOfDeathChildShouldBeConfirmed : Bool
  childrenCapableOfSpiritualMaturityAndMartyrdom : Bool
  prepPresent : PreparationElement → Bool
  mustBeInStateOfGraceForFruitfulReception : Bool
  penanceRecommendedForCleansing : Bool
  intensePrayerPreparesDocility : Bool
  sponsorFittinglySought : Bool
  baptismalGodparentPreferred : Bool
  sampleAgeOfReasonCandidate : CandidateState
  sampleDangerChildCandidate : CandidateState
  -- Ordinary & extraordinary ministers (`1312..1314`)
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
  -- Unassumed `B39` bridge targets (isolated for `IP-1800..IP-1804`, unconstrained in `Body`)
  /-- @provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL -/
  actsSamaritanNarration : Prop
  /-- @provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL -/
  easternImmediateEucharist : Prop
  /-- @provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL -/
  confirmandPersonalIntention : Person → Prop
  witnessInEcclesialAndTemporalAffairs : Prop
  /-- @provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL -/
  celebratedDuringEucharist : Prop

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Canonical body doctrine scoped strictly to `CCC 1285..1314` (`inBriefBlock_39.bodyIds`),
leaving all `5` unstated `B39` bridge targets (`IP-1800..IP-1804`) external.
-/
structure CanonicalConfirmationBody (M : CanonicalConfirmationModel) : Prop where
  ontologicalAndPersonIntegrity :
    M.trinity.father ≠ M.trinity.son ∧
    M.ecclesial.isCanonical = true ∧
    M.latinRite ≠ M.easternRite ∧
    M.preConfirmPerson ≠ M.postConfirmPerson ∧
    M.preConfirmPerson ≠ M.unbaptizedPerson ∧
    M.personIsBaptized M.preConfirmPerson = true ∧
    M.personIsBaptized M.postConfirmPerson = true ∧
    M.personIsBaptized M.unbaptizedPerson = false ∧
    M.personHasSanctifyingGrace M.preConfirmPerson = true ∧
    M.personHasSanctifyingGrace M.postConfirmPerson = true ∧
    M.personHasConfirmCharacter M.preConfirmPerson = false ∧
    M.personHasConfirmCharacter M.postConfirmPerson = true ∧
    M.personReachedAgeOfReason M.preConfirmPerson = true
  economyValid :
    M.initiationTriadUnified = true ∧
    M.completesBaptismalGrace = true ∧
    M.tightensEcclesialBond = true ∧
    M.confersSpecialSpiritStrength = true ∧
    M.obligesFaithWitnessAndDefense = true ∧
    (∀ s : SpiritOutpouringStage, M.stageWitnessed s = true) ∧
    M.hebrewsListsBaptismAndHands = true ∧
    M.perpetuatesPentecostGrace = true ∧
    M.chrismAddedEarlyToHands = true ∧
    M.christianMeansAnointed = true ∧
    M.titleForRite .byzantineEastern = .chrismationMyron ∧
    M.titleForRite .romanLatin = .confirmation ∧
    M.earlyUnityDoubleSacrament = true ∧
    M.temporalSeparationForBishop = true ∧
    M.priestNeedsBishopConsecratedMyron = true ∧
    M.romanPriestlyChrismSignifiesOffices = true ∧
    M.romanAdultSinglePostBaptismalAnointing = true ∧
    M.easternHighlightsInitiationUnity = true ∧
    M.westernHighlightsApostolicEpiscopalBond = true
  anointingAndSealValid :
    (∀ a : OilSymbolAspect, M.oilAspectPresent a = true) ∧
    (∀ k : OilAnointingKind, M.distinctOilPurposes k = k.signifies) ∧
    M.fullerShareInChristMission = true ∧
    M.lifeRadiatesChristAroma = true ∧
    M.sealIndicatesAuthorityAndOwnership = true ∧
    M.sealMarksSoldierOrServant = true ∧
    M.sealAuthenticatesJuridicalAct = true ∧
    M.christMarkedWithFathersSeal = true ∧
    (∀ s : SealSignification, M.sealMeaning s = true) ∧
    M.consecratorForRite .romanLatin = .diocesanBishop ∧
    (M.consecratorForRite .byzantineEastern = .easternPatriarch ∨
      M.consecratorForRite .byzantineEastern = .diocesanBishop) ∧
    M.consecrationBelongsToCelebration = true ∧
    M.holyThursdayChrismMass = true ∧
    M.epiclesisConsecratesChrism = true ∧
    M.antiocheneProtectiveIndelibleImagery = true
  celebrationAndEssentialRiteValid :
    M.latinBishopCfg.isValid = true ∧
    M.latinBishopCfg.isFruitful = true ∧
    M.latinBishopCfg.baseConfig.minister.role = .bishop ∧
    M.byzantinePriestCfg.isValid = true ∧
    M.byzantinePriestCfg.isFruitful = true ∧
    M.byzantinePriestCfg.baseConfig.minister.role = .priest ∧
    M.delegatedPriestCfg.isValid = true ∧
    M.delegatedPriestCfg.baseConfig.minister.role = .priest ∧
    M.delegatedPriestCfg.baseConfig.minister.hasCanonicalJurisdictionOrNecessity = true ∧
    M.dangerOfDeathPriestCfg.isValid = true ∧
    M.dangerOfDeathPriestCfg.baseConfig.minister.role = .priest ∧
    M.dangerOfDeathPriestCfg.baseConfig.minister.isInStateOfGrace = false ∧
    M.dangerOfDeathPriestCfg.baseConfig.context.isEmergencyNecessity = true ∧
    M.unfruitfulCfg.isValid = true ∧
    M.unfruitfulCfg.isFruitful = false ∧
    M.noFacultyPriestCfg.baseConfig.sacrament = .confirmation ∧
    M.noFacultyPriestCfg.baseConfig.minister.role = .priest ∧
    M.noFacultyPriestCfg.baseConfig.minister.hasCanonicalJurisdictionOrNecessity = false ∧
    M.noFacultyPriestCfg.isValid = false ∧
    M.deaconAttemptCfg.baseConfig.sacrament = .confirmation ∧
    M.deaconAttemptCfg.baseConfig.minister.role = .deacon ∧
    M.deaconAttemptCfg.isValid = false ∧
    M.layAttemptCfg.baseConfig.sacrament = .confirmation ∧
    M.layAttemptCfg.baseConfig.minister.role = .layOrUnbaptized ∧
    M.layAttemptCfg.isValid = false ∧
    M.unbaptizedAttemptCfg.subjectAlreadyBaptized = false ∧
    M.unbaptizedAttemptCfg.isValid = false ∧
    M.reconfirmAttemptCfg.baseConfig.recipient.eligibleRecipient = false ∧
    M.reconfirmAttemptCfg.isValid = false ∧
    M.missingChrismCfg.sacredChrismAnointing = false ∧
    M.missingChrismCfg.isValid = false ∧
    M.missingHandsCfg.layingOnOfHands = false ∧
    M.missingHandsCfg.isValid = false ∧
    M.latinFormula = .romanSealFormula ∧
    M.byzantineFormula = .byzantineSealFormula ∧
    (∀ p : ByzantineAnointingPart, M.byzantinePartAnointed p = true) ∧
    M.renewsBaptismalPromisesWhenSeparate = true ∧
    M.adultImmediateConfirmationEucharist = true ∧
    M.extensionOfHandsGesture = true ∧
    (∀ g : SevenfoldSpiritGift, M.epiclesisInvokesGift g = true) ∧
    M.concludingSignOfPeaceShowsCommunion = true ∧
    (∀ st : ConfirmationRiteStep, M.riteStepPresent st = true)
  effectsAndCharacterValid :
    M.specialPentecostOutpouring = true ∧
    M.increasesAndDeepensBaptismalGrace = true ∧
    (∀ ef : ConfirmationEffectItem, M.effectActive ef = true) ∧
    (∀ g : SevenfoldSpiritGift, M.giftIncreased g = true) ∧
    M.boldConfessionNotAshamedOfCross = true ∧
    M.givenOnlyOnce = true ∧
    M.imprintsIndelibleCharacterOnSoul = true ∧
    (∀ a : CharacterAttribute, M.characterAttributeHolds a = true) ∧
    M.perfectsCommonPriesthood = true ∧
    M.quasiExOfficioPublicWitness = true ∧
    M.biologicalAgeEqualsSpiritualMaturity = false ∧
    M.baptismalGraceNeedsRatification = false ∧
    M.exOpereOperatoDependsOnMinisterHoliness = false ∧
    M.confirmationIsRepeatable = false
  recipientsAndMinistersValid :
    M.baptizedNotYetConfirmedCanAndShould = true ∧
    M.faithfulObligedAtAppropriateTime = true ∧
    M.baptismValidWithoutConfirmation = true ∧
    M.initiationIncompleteWithoutConfirmAndEuch = true ∧
    M.latinCustomAgeOfDiscretion = true ∧
    M.dangerOfDeathChildShouldBeConfirmed = true ∧
    M.childrenCapableOfSpiritualMaturityAndMartyrdom = true ∧
    (∀ p : PreparationElement, M.prepPresent p = true) ∧
    M.mustBeInStateOfGraceForFruitfulReception = true ∧
    M.penanceRecommendedForCleansing = true ∧
    M.intensePrayerPreparesDocility = true ∧
    M.sponsorFittinglySought = true ∧
    M.baptismalGodparentPreferred = true ∧
    M.sampleAgeOfReasonCandidate.isFruitfullyDisposed = true ∧
    M.sampleAgeOfReasonCandidate.meetsLatinTiming = true ∧
    M.sampleDangerChildCandidate.meetsLatinTiming = true ∧
    M.sampleDangerChildCandidate.reachedAgeOfReason = false ∧
    M.originalMinisterIsBishop = true ∧
    M.easternPriestConfirmsWithBlessedMyron = true ∧
    M.latinAdultBaptismOrReceptionSameRule = true ∧
    M.latinOrdinaryMinisterIsBishop = true ∧
    M.bishopMayDelegateFacultyToPriest = true ∧
    M.temporalSeparationHighlightsBishopRole = true ∧
    M.bishopsAreApostolicSuccessorsFullOrders = true ∧
    M.bishopAdministrationShowsApostolicBond = true ∧
    M.anyPriestCanConfirmInDangerOfDeath = true ∧
    M.churchDesiresNoChildDiesUnconfirmed = true

/--
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Frozen target predicates for all `7` *In Brief* `B39` paragraphs (`CCC 1315..1321`).
-/
structure ConfirmationInBriefPredicates (M : CanonicalConfirmationModel) : Prop where
  ib1315 :
    M.stageWitnessed .apostolicLayingOnOfHands = true ∧
    M.hebrewsListsBaptismAndHands = true ∧
    M.perpetuatesPentecostGrace = true ∧
    M.actsSamaritanNarration
  ib1316 :
    M.completesBaptismalGrace = true ∧
    M.effectActive .deeperDivineFiliation = true ∧
    M.effectActive .firmerUnionWithChrist = true ∧
    M.effectActive .perfectedEcclesialBond = true ∧
    M.effectActive .strengthForWitnessAndDefense = true ∧
    M.fullerShareInChristMission = true
  ib1317 :
    M.imprintsIndelibleCharacterOnSoul = true ∧
    M.givenOnlyOnce = true ∧
    M.characterAttributeHolds .nonRepeatableSingleReception = true ∧
    M.confirmationIsRepeatable = false ∧
    SacramentKind.confirmation.hasCharacter = true ∧
    SacramentKind.confirmation.isRepeatable = false
  ib1318 :
    M.easternHighlightsInitiationUnity = true ∧
    M.easternImmediateEucharist ∧
    M.westernHighlightsApostolicEpiscopalBond = true ∧
    M.latinCustomAgeOfDiscretion = true ∧
    M.latinOrdinaryMinisterIsBishop = true ∧
    M.bishopAdministrationShowsApostolicBond = true
  ib1319 :
    M.sampleAgeOfReasonCandidate.professesFaith = true ∧
    M.personHasSanctifyingGrace M.preConfirmPerson = true ∧
    M.confirmandPersonalIntention M.preConfirmPerson ∧
    M.sampleAgeOfReasonCandidate.preparedForWitness = true ∧
    M.witnessInEcclesialAndTemporalAffairs
  ib1320 :
    M.latinBishopCfg.sacredChrismAnointing = true ∧
    M.latinBishopCfg.layingOnOfHands = true ∧
    M.latinBishopCfg.isValid = true ∧
    M.byzantinePriestCfg.isValid = true ∧
    M.latinFormula = .romanSealFormula ∧
    M.byzantineFormula = .byzantineSealFormula ∧
    (∀ p : ByzantineAnointingPart, M.byzantinePartAnointed p = true)
  ib1321 :
    M.renewsBaptismalPromisesWhenSeparate = true ∧
    M.initiationTriadUnified = true ∧
    M.celebratedDuringEucharist

/-! ## Section 3: Key Non-Collapse Doctrinal Theorems & `BlindA` Correspondence -/

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Separates valid bishop, delegated/Eastern/emergency priest from invalid no-faculty, deacon, and lay attempts.
-/
theorem confirmation_minister_separation_under_body {M : CanonicalConfirmationModel}
    (hb : CanonicalConfirmationBody M) :
    M.latinBishopCfg.isValid = true ∧
    M.byzantinePriestCfg.isValid = true ∧
    M.delegatedPriestCfg.isValid = true ∧
    M.dangerOfDeathPriestCfg.isValid = true ∧
    M.noFacultyPriestCfg.isValid = false ∧
    M.deaconAttemptCfg.isValid = false ∧
    M.layAttemptCfg.isValid = false := by
  have hc := hb.celebrationAndEssentialRiteValid
  exact ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1306 span=0..373 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
Verifies *ex opere operato* independence of minister holiness, valid-but-unfruitful separation,
essential matter/form requirements, and non-repeatability.
-/
theorem confirmation_ex_opere_operato_and_character_under_body {M : CanonicalConfirmationModel}
    (hb : CanonicalConfirmationBody M) :
    M.dangerOfDeathPriestCfg.isValid = true ∧
    M.dangerOfDeathPriestCfg.baseConfig.minister.isInStateOfGrace = false ∧
    M.unfruitfulCfg.isValid = true ∧
    M.unfruitfulCfg.isFruitful = false ∧
    M.unbaptizedAttemptCfg.isValid = false ∧
    M.reconfirmAttemptCfg.isValid = false ∧
    M.missingChrismCfg.isValid = false ∧
    M.missingHandsCfg.isValid = false ∧
    M.exOpereOperatoDependsOnMinisterHoliness = false ∧
    M.confirmationIsRepeatable = false := by
  have hc := hb.celebrationAndEssentialRiteValid
  have he := hb.effectsAndCharacterValid
  refine ⟨hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1308 span=0..659 register=R2_SACRAMENTAL
Separates spiritual maturity by grace from biological age and rejects baptismal ratificationism.
-/
theorem confirmation_maturity_distinct_from_age_under_body {M : CanonicalConfirmationModel}
    (hb : CanonicalConfirmationBody M) :
    M.biologicalAgeEqualsSpiritualMaturity = false ∧
    M.baptismalGraceNeedsRatification = false ∧
    M.personHasSanctifyingGrace M.preConfirmPerson = true ∧
    M.personHasSanctifyingGrace M.postConfirmPerson = true ∧
    M.personHasConfirmCharacter M.preConfirmPerson = false ∧
    M.personHasConfirmCharacter M.postConfirmPerson = true :=
  ⟨hb.effectsAndCharacterValid.2.2.2.2.2.2.2.2.2.2.1,
   hb.effectsAndCharacterValid.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.ontologicalAndPersonIntegrity.2.2.2.2.2.2.2.2.1,
   hb.ontologicalAndPersonIntegrity.2.2.2.2.2.2.2.2.2.1,
   hb.ontologicalAndPersonIntegrity.2.2.2.2.2.2.2.2.2.2.1,
   hb.ontologicalAndPersonIntegrity.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
Constructs `BlindA.Pillar2.SacramentOfConfirmation.ConfirmationModel` from any
`CanonicalConfirmationModel` satisfying `CanonicalConfirmationBody`, proving full
backward compatibility while lifting `Body` locks out of the adjudicated model structure.
-/
def toBlindAConfirmationModel (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M) : ConfirmationModel :=
  have hec := hb.economyValid
  have han := hb.anointingAndSealValid
  have hcl := hb.celebrationAndEssentialRiteValid
  have hef := hb.effectsAndCharacterValid
  have hrm := hb.recipientsAndMinistersValid
  { economy :=
      { initiationTriadUnified := M.initiationTriadUnified
        completesBaptismalGrace := M.completesBaptismalGrace
        tightensEcclesialBond := M.tightensEcclesialBond
        confersSpecialSpiritStrength := M.confersSpecialSpiritStrength
        obligesFaithWitnessAndDefense := M.obligesFaithWitnessAndDefense
        stageWitnessed := M.stageWitnessed
        allStagesWitnessed := hec.2.2.2.2.2.1
        hebrewsListsBaptismAndHands := M.hebrewsListsBaptismAndHands
        perpetuatesPentecostGrace := M.perpetuatesPentecostGrace
        chrismAddedEarlyToHands := M.chrismAddedEarlyToHands
        christianMeansAnointed := M.christianMeansAnointed
        titleForRite := M.titleForRite
        easternUsesChrismation := hec.2.2.2.2.2.2.2.2.2.2.1
        westernUsesConfirmation := hec.2.2.2.2.2.2.2.2.2.2.2.1
        earlyUnityDoubleSacrament := M.earlyUnityDoubleSacrament
        temporalSeparationForBishop := M.temporalSeparationForBishop
        priestNeedsBishopConsecratedMyron := M.priestNeedsBishopConsecratedMyron
        romanPriestlyChrismSignifiesOffices := M.romanPriestlyChrismSignifiesOffices
        romanAdultSinglePostBaptismalAnointing := M.romanAdultSinglePostBaptismalAnointing
        easternHighlightsInitiationUnity := M.easternHighlightsInitiationUnity
        westernHighlightsApostolicEpiscopalBond := M.westernHighlightsApostolicEpiscopalBond }
    anointing :=
      { oilAspectPresent := M.oilAspectPresent
        allOilAspectsPresent := han.1
        distinctOilPurposes := M.distinctOilPurposes
        oilPurposesMatchSpec := han.2.1
        fullerShareInChristMission := M.fullerShareInChristMission
        lifeRadiatesChristAroma := M.lifeRadiatesChristAroma
        sealIndicatesAuthorityAndOwnership := M.sealIndicatesAuthorityAndOwnership
        sealMarksSoldierOrServant := M.sealMarksSoldierOrServant
        sealAuthenticatesJuridicalAct := M.sealAuthenticatesJuridicalAct
        christMarkedWithFathersSeal := M.christMarkedWithFathersSeal
        sealMeaning := M.sealMeaning
        allSealMeaningsHold := han.2.2.2.2.2.2.2.2.1
        consecratorForRite := M.consecratorForRite
        latinConsecratedByBishop := han.2.2.2.2.2.2.2.2.2.1
        easternConsecratedByPatriarchOrBishop := han.2.2.2.2.2.2.2.2.2.2.1
        consecrationBelongsToCelebration := M.consecrationBelongsToCelebration
        holyThursdayChrismMass := M.holyThursdayChrismMass
        epiclesisConsecratesChrism := M.epiclesisConsecratesChrism
        antiocheneProtectiveIndelibleImagery := M.antiocheneProtectiveIndelibleImagery }
    celebration :=
      { latinConfig := M.latinBishopCfg
        byzantineConfig := M.byzantinePriestCfg
        latinFormula := M.latinFormula
        byzantineFormula := M.byzantineFormula
        latinFormulaIsRoman := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        byzantineFormulaIsByzantine := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        byzantinePartAnointed := M.byzantinePartAnointed
        allByzantinePartsAnointed := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        renewsBaptismalPromisesWhenSeparate := M.renewsBaptismalPromisesWhenSeparate
        adultBaptismImmediateConfirmationEucharist := M.adultImmediateConfirmationEucharist
        extensionOfHandsGesture := M.extensionOfHandsGesture
        epiclesisInvokesGift := M.epiclesisInvokesGift
        allEpiclesisGiftsInvoked := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        concludingSignOfPeaceShowsCommunion := M.concludingSignOfPeaceShowsCommunion
        riteStepPresent := M.riteStepPresent
        allRiteStepsPresent := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        latinConfigValid := hcl.1
        byzantineConfigValid := hcl.2.2.2.1 }
    effects :=
      { specialPentecostOutpouring := M.specialPentecostOutpouring
        increasesAndDeepensBaptismalGrace := M.increasesAndDeepensBaptismalGrace
        effectActive := M.effectActive
        allEffectsActive := hef.2.2.1
        giftIncreased := M.giftIncreased
        allGiftsIncreased := hef.2.2.2.1
        boldConfessionNotAshamedOfCross := M.boldConfessionNotAshamedOfCross
        givenOnlyOnce := M.givenOnlyOnce
        imprintsIndelibleCharacter := M.imprintsIndelibleCharacterOnSoul
        characterAttributeHolds := M.characterAttributeHolds
        allCharacterAttributesHold := hef.2.2.2.2.2.2.2.1
        perfectsCommonPriesthood := M.perfectsCommonPriesthood
        quasiExOfficioPublicWitness := M.quasiExOfficioPublicWitness }
    recipients :=
      { baptizedNotYetConfirmedCanAndShould := M.baptizedNotYetConfirmedCanAndShould
        faithfulObligedAtAppropriateTime := M.faithfulObligedAtAppropriateTime
        baptismValidWithoutConfirmation := M.baptismValidWithoutConfirmation
        initiationIncompleteWithoutConfirmAndEuch := M.initiationIncompleteWithoutConfirmAndEuch
        latinCustomAgeOfDiscretion := M.latinCustomAgeOfDiscretion
        dangerOfDeathChildShouldBeConfirmed := M.dangerOfDeathChildShouldBeConfirmed
        biologicalAgeDistinctFromSpiritualMaturity := !M.biologicalAgeEqualsSpiritualMaturity
        baptismalGraceNeedsNoRatification := !M.baptismalGraceNeedsRatification
        childrenCapableOfSpiritualMaturityAndMartyrdom := M.childrenCapableOfSpiritualMaturityAndMartyrdom
        prepPresent := M.prepPresent
        allPrepElementsPresent := hrm.2.2.2.2.2.2.2.1
        mustBeInStateOfGraceForFruitfulReception := M.mustBeInStateOfGraceForFruitfulReception
        penanceRecommendedForCleansing := M.penanceRecommendedForCleansing
        intensePrayerPreparesDocility := M.intensePrayerPreparesDocility
        sponsorFittinglySought := M.sponsorFittinglySought
        baptismalGodparentPreferred := M.baptismalGodparentPreferred
        sampleAgeOfReasonCandidate := M.sampleAgeOfReasonCandidate
        sampleAgeOfReasonDisposed := hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sampleAgeOfReasonTiming := hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sampleDangerChildCandidate := M.sampleDangerChildCandidate
        sampleDangerChildTiming := hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sampleDangerChildUnderAge := hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
    ministers :=
      { originalMinisterIsBishop := M.originalMinisterIsBishop
        easternPriestConfirmsWithBlessedMyron := M.easternPriestConfirmsWithBlessedMyron
        latinAdultBaptismOrReceptionSameRule := M.latinAdultBaptismOrReceptionSameRule
        latinOrdinaryMinisterIsBishop := M.latinOrdinaryMinisterIsBishop
        bishopMayDelegateFacultyToPriest := M.bishopMayDelegateFacultyToPriest
        temporalSeparationHighlightsBishopRole := M.temporalSeparationHighlightsBishopRole
        bishopsAreApostolicSuccessorsFullOrders := M.bishopsAreApostolicSuccessorsFullOrders
        bishopAdministrationShowsApostolicBond := M.bishopAdministrationShowsApostolicBond
        anyPriestCanConfirmInDangerOfDeath := M.anyPriestCanConfirmInDangerOfDeath
        churchDesiresNoChildDiesUnconfirmed := M.churchDesiresNoChildDiesUnconfirmed
        dangerOfDeathConfig := M.dangerOfDeathPriestCfg
        dangerOfDeathValid := hcl.2.2.2.2.2.2.2.2.2.1
        dangerOfDeathIsPriest := hcl.2.2.2.2.2.2.2.2.2.2.1
        dangerOfDeathHasEmergency := hcl.2.2.2.2.2.2.2.2.2.2.2.2.1 }
    economyCoherent := by
      simp [FormalCCC.BlindA.Pillar2.SacramentOfConfirmation.ConfirmationEconomy.isCoherent,
        hec.1, hec.2.1, hec.2.2.1, hec.2.2.2.1, hec.2.2.2.2.1, hec.2.2.2.2.2.2.1,
        hec.2.2.2.2.2.2.2.1, hec.2.2.2.2.2.2.2.2.1, hec.2.2.2.2.2.2.2.2.2.1,
        hec.2.2.2.2.2.2.2.2.2.2.2.2.1, hec.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    anointingCoherent := by
      simp [FormalCCC.BlindA.Pillar2.SacramentOfConfirmation.AnointingAndSealSystem.isCoherent,
        han.2.2.1, han.2.2.2.1, han.2.2.2.2.1, han.2.2.2.2.2.1, han.2.2.2.2.2.2.1,
        han.2.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.2.2.2.1,
        han.2.2.2.2.2.2.2.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    celebrationCoherent := by
      simp [FormalCCC.BlindA.Pillar2.SacramentOfConfirmation.ConfirmationCelebrationSystem.isCoherent,
        hcl.1, hcl.2.2.2.1, hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    effectsCoherent := by
      simp [FormalCCC.BlindA.Pillar2.SacramentOfConfirmation.ConfirmationEffectsSystem.isCoherent,
        hef.1, hef.2.1, hef.2.2.2.2.1, hef.2.2.2.2.2.1, hef.2.2.2.2.2.2.1,
        hef.2.2.2.2.2.2.2.2.1, hef.2.2.2.2.2.2.2.2.2.1]
    recipientsCoherent := by
      simp [FormalCCC.BlindA.Pillar2.SacramentOfConfirmation.ConfirmationRecipientSystem.isCoherent,
        hrm.1, hrm.2.1, hrm.2.2.1, hrm.2.2.2.1, hrm.2.2.2.2.1, hrm.2.2.2.2.2.1,
        hef.2.2.2.2.2.2.2.2.2.2.1, hef.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.1, hrm.2.2.2.2.2.2.2.2.1, hrm.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.1, hrm.2.2.2.2.2.2.2.2.2.2.2.1, hrm.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ministersCoherent := by
      simp [FormalCCC.BlindA.Pillar2.SacramentOfConfirmation.ConfirmationMinisterSystem.isCoherent,
        hcl.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] }

/-! ## Section 4: Complete `B39` (`1315..1321`) Entailments Consuming `IP-1800..IP-1804` -/

/--
@provenance ccc_id=1288 span=0..541 register=R2_SACRAMENTAL
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
`B39` entailment for `CCC 1315` consuming `IP-1800` (Acts 8:14-17 Samaria narrative).
-/
theorem adjudicated_entails_1315 (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M)
    (ip1800 : IP1800_ActsSamaritanNarration
      (M.stageWitnessed .apostolicLayingOnOfHands = true) M.actsSamaritanNarration) :
    M.stageWitnessed .apostolicLayingOnOfHands = true ∧
    M.hebrewsListsBaptismAndHands = true ∧
    M.perpetuatesPentecostGrace = true ∧
    M.actsSamaritanNarration := by
  have hec := hb.economyValid
  have hs := hec.2.2.2.2.2.1 .apostolicLayingOnOfHands
  exact ⟨hs, hec.2.2.2.2.2.2.1, hec.2.2.2.2.2.2.2.1,
    ip1800.apostolicOriginInstantiatedByActs8 hs⟩

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
Zero-bridge `B39` entailment for `CCC 1316`.
-/
theorem adjudicated_entails_1316 (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M) :
    M.completesBaptismalGrace = true ∧
    M.effectActive .deeperDivineFiliation = true ∧
    M.effectActive .firmerUnionWithChrist = true ∧
    M.effectActive .perfectedEcclesialBond = true ∧
    M.effectActive .strengthForWitnessAndDefense = true ∧
    M.fullerShareInChristMission = true :=
  ⟨hb.economyValid.2.1,
   hb.effectsAndCharacterValid.2.2.1 .deeperDivineFiliation,
   hb.effectsAndCharacterValid.2.2.1 .firmerUnionWithChrist,
   hb.effectsAndCharacterValid.2.2.1 .perfectedEcclesialBond,
   hb.effectsAndCharacterValid.2.2.1 .strengthForWitnessAndDefense,
   hb.anointingAndSealValid.2.2.1⟩

/--
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
Zero-bridge `B39` entailment for `CCC 1317` (`1304` explicitly states soul and single reception).
-/
theorem adjudicated_entails_1317 (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M) :
    M.imprintsIndelibleCharacterOnSoul = true ∧
    M.givenOnlyOnce = true ∧
    M.characterAttributeHolds .nonRepeatableSingleReception = true ∧
    M.confirmationIsRepeatable = false ∧
    SacramentKind.confirmation.hasCharacter = true ∧
    SacramentKind.confirmation.isRepeatable = false := by
  have hef := hb.effectsAndCharacterValid
  have hchar := character_imprinting_subset .confirmation
  exact ⟨hef.2.2.2.2.2.2.1,
    hef.2.2.2.2.2.1,
    hef.2.2.2.2.2.2.2.1 .nonRepeatableSingleReception,
    hef.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hchar.1.mpr (Or.inr (Or.inl rfl)),
    hchar.2 (by decide)⟩

/--
@provenance ccc_id=1290 span=0..676 register=R2_SACRAMENTAL
@provenance ccc_id=1292 span=0..351 register=R2_SACRAMENTAL
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1307 span=0..226 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
`B39` entailment for `CCC 1318` consuming `IP-1801` (Eastern immediate Eucharist sequence).
-/
theorem adjudicated_entails_1318 (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M)
    (ip1801 : IP1801_EasternImmediateEucharistSequence
      (M.earlyUnityDoubleSacrament = true)
      (M.adultImmediateConfirmationEucharist = true)
      M.easternImmediateEucharist) :
    M.easternHighlightsInitiationUnity = true ∧
    M.easternImmediateEucharist ∧
    M.westernHighlightsApostolicEpiscopalBond = true ∧
    M.latinCustomAgeOfDiscretion = true ∧
    M.latinOrdinaryMinisterIsBishop = true ∧
    M.bishopAdministrationShowsApostolicBond = true := by
  have hec := hb.economyValid
  have hcl := hb.celebrationAndEssentialRiteValid
  have hrm := hb.recipientsAndMinistersValid
  exact ⟨hec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ip1801.easternTriadUnityExtendsEucharist
      hec.2.2.2.2.2.2.2.2.2.2.2.2.1
      hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hrm.2.2.2.2.1,
    hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1309 span=0..537 register=R2_SACRAMENTAL
@provenance ccc_id=1310 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
`B39` entailment for `CCC 1319` consuming `IP-1802` and `IP-1803`.
-/
theorem adjudicated_entails_1319 (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M)
    (ip1802 : IP1802_ConfirmandPersonalIntention M.Person
      (fun p => M.personHasSanctifyingGrace p = true ∧ M.personReachedAgeOfReason p = true)
      M.confirmandPersonalIntention)
    (ip1803 : IP1803_EcclesialAndTemporalWitnessScope
      (M.effectActive .strengthForWitnessAndDefense = true)
      M.witnessInEcclesialAndTemporalAffairs) :
    M.sampleAgeOfReasonCandidate.professesFaith = true ∧
    M.personHasSanctifyingGrace M.preConfirmPerson = true ∧
    M.confirmandPersonalIntention M.preConfirmPerson ∧
    M.sampleAgeOfReasonCandidate.preparedForWitness = true ∧
    M.witnessInEcclesialAndTemporalAffairs := by
  have hdisp := hb.recipientsAndMinistersValid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [CandidateState.isFruitfullyDisposed, Bool.and_eq_true] at hdisp
  have hgrace := hb.ontologicalAndPersonIntegrity.2.2.2.2.2.2.2.2.1
  have hage := hb.ontologicalAndPersonIntegrity.2.2.2.2.2.2.2.2.2.2.2.2
  have hstr := hb.effectsAndCharacterValid.2.2.1 .strengthForWitnessAndDefense
  exact ⟨hdisp.1.1.2, hgrace,
    ip1802.disposedAgeOfReasonHoldsIntention M.preConfirmPerson ⟨hgrace, hage⟩,
    hdisp.2,
    ip1803.witnessAppliesBothAdIntraAndAdExtra hstr⟩

/--
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
Zero-bridge `B39` entailment for `CCC 1320`.
-/
theorem adjudicated_entails_1320 (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M) :
    M.latinBishopCfg.sacredChrismAnointing = true ∧
    M.latinBishopCfg.layingOnOfHands = true ∧
    M.latinBishopCfg.isValid = true ∧
    M.byzantinePriestCfg.isValid = true ∧
    M.latinFormula = .romanSealFormula ∧
    M.byzantineFormula = .byzantineSealFormula ∧
    (∀ p : ByzantineAnointingPart, M.byzantinePartAnointed p = true) := by
  have hcl := hb.celebrationAndEssentialRiteValid
  have hlv := hcl.1
  simp only [ConfirmationConfig.isValid, Bool.and_eq_true] at hlv
  exact ⟨hlv.1.1.1.2, hlv.1.1.2, hcl.1, hcl.2.2.2.1,
    hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1298 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
`B39` entailment for `CCC 1321` consuming `IP-1804` (celebration during the Eucharist norm).
-/
theorem adjudicated_entails_1321 (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M)
    (ip1804 : IP1804_CelebrationDuringEucharistNorm
      (M.initiationTriadUnified = true)
      (M.adultImmediateConfirmationEucharist = true)
      M.celebratedDuringEucharist) :
    M.renewsBaptismalPromisesWhenSeparate = true ∧
    M.initiationTriadUnified = true ∧
    M.celebratedDuringEucharist := by
  have hcl := hb.celebrationAndEssentialRiteValid
  have hren := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadult := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hren, hb.economyValid.1,
    ip1804.triadUnityGroundsEucharisticSetting hb.economyValid.1 hadult⟩

/--
@provenance ccc_id=1315 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1318 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1319 span=0..291 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
Complete `B39` (`CCC 1315..1321`) entailment bundle closing all `7` summary predicates
from `CanonicalConfirmationBody` plus `ConfirmationImplicitPremiseBundle`
(`IP-1800..IP-1804`).
-/
theorem adjudicated_entails_B39_complete (M : CanonicalConfirmationModel)
    (hb : CanonicalConfirmationBody M)
    (ips : ConfirmationImplicitPremiseBundle M.Person
      (M.stageWitnessed .apostolicLayingOnOfHands = true) M.actsSamaritanNarration
      (M.earlyUnityDoubleSacrament = true)
      (M.adultImmediateConfirmationEucharist = true)
      M.easternImmediateEucharist
      (fun p => M.personHasSanctifyingGrace p = true ∧ M.personReachedAgeOfReason p = true)
      M.confirmandPersonalIntention
      (M.effectActive .strengthForWitnessAndDefense = true)
      M.witnessInEcclesialAndTemporalAffairs
      (M.initiationTriadUnified = true)
      M.celebratedDuringEucharist) :
    ConfirmationInBriefPredicates M :=
  { ib1315 := adjudicated_entails_1315 M hb ips.ip1800
    ib1316 := adjudicated_entails_1316 M hb
    ib1317 := adjudicated_entails_1317 M hb
    ib1318 := adjudicated_entails_1318 M hb ips.ip1801
    ib1319 := adjudicated_entails_1319 M hb ips.ip1802 ips.ip1803
    ib1320 := adjudicated_entails_1320 M hb
    ib1321 := adjudicated_entails_1321 M hb ips.ip1804 }

end FormalCCC.Adjudicated.Pillar2.SacramentOfConfirmation
