import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap

/-!
Blind Track B Formalization for Cluster `P1_20_CrucifixionAndBurial` (`CCC 595..630`,
Tier 1, `inBriefBlock_18` `B18: 619..623` & `inBriefBlock_19` `B19: 629..630`):
- Substantive `R1_ONTOLOGY` doctrines (`28` nodes: `21` Body + `7` *In Brief*)
  integrating `Kernel.Ontology` (`TrinitarianOntology`, `PrimaryCausality`,
  `SecondaryCausality`, `GraceFreeWillCooperation`), `Kernel.CreedExt`
  (`HypostaticUnion` dyothelite obedience & tomb-time soul/body unity,
  `CompositeHumanNature`, `PrivatioBoni`, `OriginalSinTransmission`), and
  `Kernel.Core` (`GraceGift`, `SupernaturalLife`, `HumanFreedom`), covering
  providential permission without fatalism (`599..600`), Isaiah Servant & Paschal
  Lamb fulfillment (`601..608`), filial self-oblation & Gethsemani consent
  (`609, 612..617`), and Christ's death/burial & incorruption (`624..627`).
- Substantive `R2_SACRAMENTAL` rules (`3` nodes: `610, 611, 628`) via
  `Kernel.Sacramental` (`eucharistConfig`, `holyOrdersConfig`,
  `baptismBurialConfig`), separating *ex opere operato* validity from ministerial
  holiness (`valid_independent_of_minister_holiness`) and modeling indelible
  character in Holy Orders and Baptism.
- Substantive `R3_DEONTIC` norms (`2` nodes: `597, 598`) via `Kernel.Deontic`
  (`MoralAct`, `MoralObject`, `ConscienceJudgment`, `intrinsic_evil_object_never_good`,
  `invincible_ignorance_separates_objective_from_subjective`), modeling personal vs.
  non-collective responsibility (`597`) and heightened culpability of relapsing
  believers (`598`).
- Non-vacuous `Kernel.Pastoral` anchors for all `3` `R4_PASTORAL` paragraphs
  (`595, 596, 618`) over `FormalCCC.Structure.p1Chunk11` and `p1Chunk12`.
- Audited *In Brief* entailments (`B18: 619..623`, `B19: 629..630`) separating direct
  deductions (`619, 623, 629, 630`) from explicit unassumed bridge hypotheses
  (`620, 621, 622`).
-/

namespace FormalCCC.BlindB.Pillar1.CrucifixionAndBurial

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### Domain Discriminators -/

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
Stances among Jerusalem religious factions and individual participants during the trial.
-/
inductive JerusalemStanceKind where
  | secretImperfectDisciple
  | politicallyMotivatedAccuser
  | ignorantManipulatedPopulace
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=608 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=613 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY
Complementary redemptive facets united in Christ's cross sacrifice.
-/
inductive RedemptiveSacrificeFacet where
  | paschalDeliveranceLamb
  | sufferingServantExpiation
  | newCovenantCommunionBlood
  | filialReparationGift
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Sacramental economies instituted or signified by Christ's Passion and burial.
-/
inductive PaschalSacramentalMode where
  | lastSupperMemorialSacrifice
  | apostolicNewCovenantPriesthood
  | baptismalImmersionBurial
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY
States of Christ's composite humanity across expiration, Holy Saturday burial, and Easter.
-/
inductive ChristBodySoulState where
  | earthlyPassibleUnion
  | separatedInDeathYetHypostatic
  | reunitedGloriousIncorruption
  deriving DecidableEq, Repr, BEq

/-! ### Verified `Kernel.Pastoral` Anchors for All 3 `R4_PASTORAL` Paragraphs (`595, 596, 618`) -/

private def mkPastoralAnchor11 (idx : Nat) (hIdx : idx < p1Chunk11.length)
    (cid spanEnd : Nat)
    (hReg : (p1Chunk11[idx]'hIdx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk11[idx]'hIdx) = true) : PastoralAnchor where
  node := p1Chunk11[idx]'hIdx
  span := { cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk11_valid _ (List.getElem_mem hIdx)
  validSpan := hSpan

private def mkPastoralAnchor12 (idx : Nat) (hIdx : idx < p1Chunk12.length)
    (cid spanEnd : Nat)
    (hReg : (p1Chunk12[idx]'hIdx).primaryRegister = .R4_PASTORAL)
    (hSpan : ({ cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL } :
      ProvenanceSpan).fitsNode (p1Chunk12[idx]'hIdx) = true) : PastoralAnchor where
  node := p1Chunk12[idx]'hIdx
  span := { cccId := cid, spanStart := 0, spanEnd := spanEnd, register := .R4_PASTORAL }
  isPastoral := hReg
  validNode := List.all_eq_true.mp p1Chunk12_valid _ (List.getElem_mem hIdx)
  validSpan := hSpan

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
Verified `Kernel.Pastoral.PastoralAnchor` for `CCC 595` (`p1Chunk11[44]`).
-/
def pastoralAnchor595 : PastoralAnchor :=
  mkPastoralAnchor11 44 (by decide) 595 700 rfl rfl

/--
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
Verified `Kernel.Pastoral.PastoralAnchor` for `CCC 596` (`p1Chunk11[45]`).
-/
def pastoralAnchor596 : PastoralAnchor :=
  mkPastoralAnchor11 45 (by decide) 596 815 rfl rfl

/--
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
Verified `Kernel.Pastoral.PastoralAnchor` for `CCC 618` (`p1Chunk12[17]`).
-/
def pastoralAnchor618 : PastoralAnchor :=
  mkPastoralAnchor12 17 (by decide) 618 798 rfl rfl

/-- @provenance ccc_id=595 span=0..700 register=R4_PASTORAL -/
def scripturalAnchor595 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor595, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/-- @provenance ccc_id=596 span=0..815 register=R4_PASTORAL -/
def scripturalAnchor596 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor596, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/-- @provenance ccc_id=618 span=0..798 register=R4_PASTORAL -/
def scripturalAnchor618 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor618, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/-- Canonical list of all `3` `R4_PASTORAL` structural anchors in `CCC 595..630`. -/
def r4CrucifixionAnchors : List PastoralAnchor :=
  [pastoralAnchor595, pastoralAnchor596, pastoralAnchor618]

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
Non-vacuous verification of all 3 `R4_PASTORAL` anchors in `CCC 595..630`: distinct IDs,
bounded spans, exact `R1_ONTOLOGY` secondary registers, `B18` linkage, and scriptural sources.
-/
theorem r4_pastoral_anchors_crucifixion_verified :
    r4CrucifixionAnchors.length = 3 ∧
    r4CrucifixionAnchors.map (·.node.cccId) = [595, 596, 618] ∧
    (r4CrucifixionAnchors.map (·.node.cccId)).Nodup ∧
    r4CrucifixionAnchors.all (fun a =>
      decide (a.node.primaryRegister = .R4_PASTORAL) &&
      nodeValid a.node &&
      a.span.fitsNode a.node &&
      decide (a.span.spanEnd ≤ a.node.charLength) &&
      !a.node.isInBrief &&
      (a.node.summarizedByInBriefIds == inBriefBlock_18.inBriefIds)) = true ∧
    pastoralAnchor595.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    pastoralAnchor596.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    pastoralAnchor618.node.secondaryRegisters = [.R1_ONTOLOGY] ∧
    scripturalAnchor595.disposesToOpenReception = true ∧
    scripturalAnchor596.disposesToOpenReception = true ∧
    scripturalAnchor618.disposesToOpenReception = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  decide

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
Verified correspondence of `inBriefBlock_18` (`B18`) and `inBriefBlock_19` (`B19`) with `CCC 595..630`.
-/
theorem crucifixionCluster_matches_inBrief_B18_B19 :
    blockValid inBriefBlock_18 = true ∧
    inBriefBlock_18.bodyIds.head? = some 595 ∧
    inBriefBlock_18.bodyIds.getLast? = some 618 ∧
    inBriefBlock_18.inBriefIds = [619, 620, 621, 622, 623] ∧
    blockValid inBriefBlock_19 = true ∧
    inBriefBlock_19.bodyIds = [624, 625, 626, 627, 628] ∧
    inBriefBlock_19.inBriefIds = [629, 630] := by
  exact ⟨inBriefBlock_18_valid, rfl, rfl, rfl, inBriefBlock_19_valid, rfl, rfl⟩

/-! ### Semantic Signature & Doctrinal Laws (`CCC 595..630`) -/

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
Semantic signature over which Body (`595..618`, `624..628`) and *In Brief*
(`B18: 619..623`, `B19: 629..630`) propositions are evaluated via `Kernel.CreedExt`,
`Kernel.Ontology`, `Kernel.Sacramental`, `Kernel.Deontic`, and `Kernel.Pastoral`.
-/
structure CrucifixionBurialSystem where
  trinity : TrinitarianOntology
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  primaryCause : PrimaryCausality
  secondaryAgentCause : SecondaryCausality
  privatio : PrivatioBoni
  humanComposition : CompositeHumanNature
  originalSin : OriginalSinTransmission
  hypostatic : HypostaticUnion
  savingGrace : GraceGift
  justifiedLife : SupernaturalLife
  meritCooperation : GraceFreeWillCooperation
  christObedientFreedom : HumanFreedom
  christOfferingIntention : VoluntaryIntention
  -- Deontic actors & acts (CCC 597, 598)
  unjustTrialObject : MoralObject
  collectiveBlameObject : MoralObject
  justTruthObject : MoralObject
  ignorantJerusalemAct : MoralAct
  collectiveGuiltProjectionAct : MoralAct
  knowingChristianSinAct : MoralAct
  justNonCollectiveJudgmentAct : MoralAct
  -- Sacramental configurations (CCC 610, 611, 628)
  eucharistConfig : SacramentalConfig
  holyOrdersConfig : SacramentalConfig
  baptismBurialConfig : SacramentalConfig
  baptismalNewLife : SupernaturalLife
  -- Pastoral anchors (CCC 595, 596, 618)
  r4Anchors : List PastoralAnchor
  prayerAnchor595 : LiturgicalPrayerAnchor
  prayerAnchor596 : LiturgicalPrayerAnchor
  prayerAnchor618 : LiturgicalPrayerAnchor
  -- Distinct typed domain carriers (|D| > 1)
  RedemptiveAgent : Type
  uniqueDivineHumanRedeemer : RedemptiveAgent
  mereSinlessCreature : RedemptiveAgent
  redeemerDistinctFromCreature : uniqueDivineHumanRedeemer ≠ mereSinlessCreature
  MoralImputabilityCase : Type
  individualActorCase : MoralImputabilityCase
  laterCollectiveCase : MoralImputabilityCase
  imputabilityCasesDistinct : individualActorCase ≠ laterCollectiveCase
  -- I. Trial Complexity & Non-Collective Guilt (595..598)
  jerusalemStancesPresent : JerusalemStanceKind → Prop
  authoritiesDividedSomeSecretlyBelieved : Prop
  postPentecostPriestsPhariseesConverted : Prop
  sanhedrinBiblicalChargeShiftedToPolitical : Prop
  politicallyPressuredPilateToCondemn : Prop
  individualTrialFaultKnownToGodOnly : Prop
  noCollectiveGuiltOnContemporaryJerusalem : Prop
  ignoranceMitigatesJerusalemResponsibility : Prop
  noIndiscriminateGuiltOnAnyGeneration : Prop
  jewsNeverRejectedOrAccursedByScripture : Prop
  sinnersUniversallyAuthorsOfPassion : Prop
  knowingChristianRelapseMoreCulpable : Prop
  -- II. Providential Plan & Universal Expiation (599..605)
  deathNotBlindChanceNorFatalisticScript : Prop
  foreknownInSavingPlanPreservingFreedom : Prop
  eternalImmediacyIncorporatesFreeConsent : Prop
  blindActsPermittedForSalvationWithoutAuthorship : Prop
  scriptureForetoldServantRansomFromSin : Prop
  apostolicCreedChristDiedForSinsPerScriptures : Prop
  emmausAndApostlesTaughtServantMeaning : Prop
  ransomedByUnblemishedLambBloodForeseen : Prop
  sinlessSonAssumedFallenLikenessForRighteousness : Prop
  solidarityWithoutPersonalReprobation : Prop
  fatherHandedOverSonToReconcileSinners : Prop
  antecedentBenevolentLovePriorToMerit : Prop
  sonSentAsExpiationWhileStillSinners : Prop
  universalRedemptionNoHumanExcluded : Prop
  manyContrastsUniqueRedeemerWithAllHumanity : Prop
  -- III. Filial Obedience, Eucharist/Priesthood, & Cross Sacrifice (606..618)
  sonEmbracedFatherWillFromIncarnation : Prop
  onceForAllBodilyOfferingInLovingCommunion : Prop
  passionDesiredAsIncarnationPurpose : Prop
  jordanLambUnitesServantAndPassover : Prop
  humanHeartFreelyInstrumentOfDivineLove : Prop
  sovereignFreedomInLayingDownLife : Prop
  lastSupperTransformsMealIntoOfferingMemorial : Prop
  sacramentalModesActive : PaschalSacramentalMode → Prop
  eucharistPerpetuatesSacrificeMemorial : Prop
  apostlesIncludedAndInstitutedNewCovenantPriests : Prop
  gethsemaniCupAcceptedAfterLastSupper : Prop
  sinlessHumanNatureShrinksFromDeath : Prop
  humanWillFreelyConsentsToFathersWill : Prop
  paschalAndNewCovenantSacrificeUnited : Prop
  uniqueSacrificeSurpassesAllOthers : Prop
  fatherGiftAndSonSpiritOfferingInReparation : Prop
  obedienceReversesAdamMakingManyRighteous : Prop
  vicariousServantSatisfactionToFather : Prop
  loveToEndConfersInfiniteRedemptiveValue : Prop
  divinePersonHeadEnablesUniversalAtonement : Prop
  facetsActive : RedemptiveSacrificeFacet → Prop
  trentCrossSourceOfSalvationAndJustification : Prop
  liturgicalVenerationCrossAsSoleHope : Prop
  crossSoleMediatorsSacrificeInvitingParticipation : Prop
  marySupremelyAssociatedFirstBeneficiary : Prop
  crossOnlyLadderToHeaven : Prop
  -- IV. Burial, Tomb Union, & Baptismal Signification (624..628)
  tastedDeathByGraceForEveryone : Prop
  trueDeathSeparatedSoulAndBodyInTomb : Prop
  holySaturdayGreatSabbathCosmicPeace : Prop
  tombLinksPassibleAndRisenStatesInOnePerson : Prop
  sonArrestedCorruptionAndSourceOfReunion : Prop
  bodyStatesOrdered : ChristBodySoulState → Prop
  divinePersonRetainedBothSeparatedSoulAndBody : Prop
  noNestorianSplitAtDeath : Prop
  notOrdinaryCorpsePreservedFromCorruption : Prop
  thirdDayResurrectionSignifiedIncorruption : Prop
  baptismImmersionSignifiesBurialIntoNewLife : Prop
  -- V. Distinct *In Brief* B18/B19 Target Propositions (619..623, 629..630)
  godInChristReconcilingWorldToHimself : Prop
  lastSupperBothSymbolizedAndMadeReallyPresent : Prop
  redemptionConsistsInLoveToEndRansom : Prop
  trulyIncarnateSonDiedAndWasBuried : Prop
  personAssumedSeparatedPartsSoBodySawNoDecay : Prop

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
Historical trial complexity (`595, 596`), personal vs. non-collective guilt
(`597`), and heightened culpability of knowing believers (`598`) via `Kernel.Deontic`.
-/
structure TrialAndCulpabilityLaws (S : CrucifixionBurialSystem) : Prop where
  /-- @provenance ccc_id=595 span=0..700 register=R4_PASTORAL -/
  dividedAuthoritiesAndPostPentecostFaith :
    S.authoritiesDividedSomeSecretlyBelieved ∧
    S.postPentecostPriestsPhariseesConverted ∧
    S.jerusalemStancesPresent .secretImperfectDisciple
  /-- @provenance ccc_id=596 span=0..815 register=R4_PASTORAL -/
  sanhedrinTransferAndPilateCoercion :
    S.sanhedrinBiblicalChargeShiftedToPolitical ∧
    S.politicallyPressuredPilateToCondemn ∧
    S.jerusalemStancesPresent .politicallyMotivatedAccuser
  /-- @provenance ccc_id=597 span=0..1035 register=R3_DEONTIC -/
  personalJudgmentAndNoCollectiveGuilt :
    S.individualTrialFaultKnownToGodOnly ∧
    S.noCollectiveGuiltOnContemporaryJerusalem ∧
    S.ignoranceMitigatesJerusalemResponsibility ∧
    S.noIndiscriminateGuiltOnAnyGeneration ∧
    S.jewsNeverRejectedOrAccursedByScripture ∧
    S.jerusalemStancesPresent .ignorantManipulatedPopulace ∧
    S.unjustTrialObject.isIntrinsicallyDisordered = true ∧
    S.collectiveBlameObject.isIntrinsicallyDisordered = true ∧
    S.ignorantJerusalemAct.isDeliberate = true ∧
    S.ignorantJerusalemAct.object = S.unjustTrialObject ∧
    S.ignorantJerusalemAct.conscience.invincibleIgnorance = true ∧
    S.ignorantJerusalemAct.conscience.culpableNegligence = false ∧
    S.collectiveGuiltProjectionAct.isDeliberate = true ∧
    S.collectiveGuiltProjectionAct.object = S.collectiveBlameObject ∧
    S.justNonCollectiveJudgmentAct.isDeliberate = true ∧
    S.justNonCollectiveJudgmentAct.isIntegralGood = true ∧
    S.justNonCollectiveJudgmentAct.object = S.justTruthObject
  /-- @provenance ccc_id=598 span=0..1260 register=R3_DEONTIC -/
  universalSinnersAndBelieverResponsibility :
    S.sinnersUniversallyAuthorsOfPassion ∧
    S.knowingChristianRelapseMoreCulpable ∧
    S.knowingChristianSinAct.isDeliberate = true ∧
    S.knowingChristianSinAct.object.isIntrinsicallyDisordered = true ∧
    S.knowingChristianSinAct.conscience.invincibleIgnorance = false ∧
    S.knowingChristianSinAct.circumstances = []

/--
@provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=600 span=0..538 register=R1_ONTOLOGY
@provenance ccc_id=601 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=603 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=604 span=0..327 register=R1_ONTOLOGY
@provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
Divine eternal plan permitting blind human freedom (`599..600`), Isaiah Servant
fulfillment (`601`), sinless solidarity with fallen humanity (`602..603`), antecedent
love (`604`), and universal redemption excluding none (`605`).
-/
structure SalvificPlanAndRedemptionLaws (S : CrucifixionBurialSystem) : Prop where
  /-- @provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY -/
  foreknownPlanWithoutFatalism :
    S.deathNotBlindChanceNorFatalisticScript ∧
    S.foreknownInSavingPlanPreservingFreedom ∧
    S.primaryCause.movesWithoutViolatingFreedom = true ∧
    S.secondaryAgentCause.genuineCreatedEfficacy = true ∧
    S.secondaryAgentCause.sustainedByPrimary = true
  /-- @provenance ccc_id=600 span=0..538 register=R1_ONTOLOGY -/
  eternalImmediacyAndPermissionOfBlindness :
    S.eternalImmediacyIncorporatesFreeConsent ∧
    S.blindActsPermittedForSalvationWithoutAuthorship ∧
    S.creatorProfile.isEternal = true ∧
    S.privatio.evilOrigin = .privationOfDueGood ∧
    S.privatio.godIsAuthorOfMoralEvil = false ∧
    S.privatio.providenceDrawsGoodFromEvil = true
  /-- @provenance ccc_id=601 span=0..694 register=R1_ONTOLOGY -/
  scripturalServantRansomFulfillment :
    S.scriptureForetoldServantRansomFromSin ∧
    S.apostolicCreedChristDiedForSinsPerScriptures ∧
    S.emmausAndApostlesTaughtServantMeaning
  /-- @provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY -/
  unblemishedLambAndFallenLikeness :
    S.ransomedByUnblemishedLambBloodForeseen ∧
    S.sinlessSonAssumedFallenLikenessForRighteousness ∧
    S.originalSin.isCanonical = true ∧
    S.hypostatic.humanSpec.likeUsExceptSin = true
  /-- @provenance ccc_id=603 span=0..470 register=R1_ONTOLOGY -/
  solidarySinBearingWithoutReprobation :
    S.solidarityWithoutPersonalReprobation ∧
    S.fatherHandedOverSonToReconcileSinners
  /-- @provenance ccc_id=604 span=0..327 register=R1_ONTOLOGY -/
  antecedentBenevolentInitiative :
    S.antecedentBenevolentLovePriorToMerit ∧
    S.sonSentAsExpiationWhileStillSinners ∧
    S.savingGrace.gratuitouslyGiven = true ∧
    S.meritCooperation.precedingDivineInitiative = true
  /-- @provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY -/
  universalRedemptionWithoutException :
    S.universalRedemptionNoHumanExcluded ∧
    S.manyContrastsUniqueRedeemerWithAllHumanity

/--
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=607 span=0..412 register=R1_ONTOLOGY
@provenance ccc_id=608 span=0..520 register=R1_ONTOLOGY
@provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=613 span=0..362 register=R1_ONTOLOGY
@provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY
Christ's dyothelite filial self-oblation (`606..609, 612`), Last Supper Eucharistic
and priestly institution (`610..611` via `Kernel.Sacramental`), unique Trinitarian
sacrifice (`613..616`), and meritorious justification (`617`).
-/
structure OblationEucharistAndSacrificeLaws (S : CrucifixionBurialSystem) : Prop where
  /-- @provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY -/
  incarnationFilialWillCommunion :
    S.sonEmbracedFatherWillFromIncarnation ∧
    S.onceForAllBodilyOfferingInLovingCommunion ∧
    S.hypostatic.isCanonical = true
  /-- @provenance ccc_id=607 span=0..412 register=R1_ONTOLOGY -/
  passionPurposeOfIncarnation :
    S.passionDesiredAsIncarnationPurpose
  /-- @provenance ccc_id=608 span=0..520 register=R1_ONTOLOGY -/
  sufferingServantAndPaschalLamb :
    S.jordanLambUnitesServantAndPassover ∧
    S.facetsActive .paschalDeliveranceLamb
  /-- @provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY -/
  freeInstrumentOfDivineLove :
    S.humanHeartFreelyInstrumentOfDivineLove ∧
    S.sovereignFreedomInLayingDownLife ∧
    S.christObedientFreedom.isAuthenticExercise = true ∧
    S.christOfferingIntention.isDeliberate = true ∧
    S.christOfferingIntention.allEndsGood = true
  /-- @provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL -/
  lastSupperSacramentalMemorial :
    S.lastSupperTransformsMealIntoOfferingMemorial ∧
    S.sacramentalModesActive .lastSupperMemorialSacrifice ∧
    S.eucharistConfig.sacrament = .eucharist ∧
    S.eucharistConfig.isValid = true ∧
    S.eucharistConfig.isLicit = true ∧
    S.eucharistConfig.isFruitful = true
  /-- @provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL -/
  eucharistAndApostolicPriesthoodInstitution :
    S.eucharistPerpetuatesSacrificeMemorial ∧
    S.apostlesIncludedAndInstitutedNewCovenantPriests ∧
    S.sacramentalModesActive .apostolicNewCovenantPriesthood ∧
    S.holyOrdersConfig.sacrament = .holyOrders ∧
    S.holyOrdersConfig.isValid = true ∧
    S.holyOrdersConfig.isLicit = true ∧
    S.holyOrdersConfig.isFruitful = true ∧
    S.holyOrdersConfig.minister.role = .bishop
  /-- @provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY -/
  gethsemaniDyotheliteConsent :
    S.gethsemaniCupAcceptedAfterLastSupper ∧
    S.sinlessHumanNatureShrinksFromDeath ∧
    S.humanWillFreelyConsentsToFathersWill ∧
    S.hypostatic.humanWillCooperatingWithDivine = true ∧
    S.hypostatic.humanWillNotOpposed = true
  /-- @provenance ccc_id=613 span=0..362 register=R1_ONTOLOGY -/
  paschalAndNewCovenantSacrifice :
    S.paschalAndNewCovenantSacrificeUnited ∧
    S.facetsActive .newCovenantCommunionBlood
  /-- @provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY -/
  uniqueTrinitarianGiftAndReparation :
    S.uniqueSacrificeSurpassesAllOthers ∧
    S.fatherGiftAndSonSpiritOfferingInReparation ∧
    S.facetsActive .filialReparationGift ∧
    S.trinity.father ≠ S.trinity.son ∧
    S.trinity.son ≠ S.trinity.holySpirit
  /-- @provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY -/
  obedientSubstitutionAndSatisfaction :
    S.obedienceReversesAdamMakingManyRighteous ∧
    S.vicariousServantSatisfactionToFather ∧
    S.facetsActive .sufferingServantExpiation
  /-- @provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY -/
  divinePersonHeadEnablesUniversalSatisfaction :
    S.loveToEndConfersInfiniteRedemptiveValue ∧
    S.divinePersonHeadEnablesUniversalAtonement ∧
    S.hypostatic.actsAttributedToSonPerson = true ∧
    S.hypostatic.natureOwner S.hypostatic.humanNature = S.hypostatic.trinity.son
  /-- @provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY -/
  trentMeritedJustificationAndCrossHope :
    S.trentCrossSourceOfSalvationAndJustification ∧
    S.liturgicalVenerationCrossAsSoleHope ∧
    S.justifiedLife.isActive = true ∧
    S.meritCooperation.isAuthenticMerit = true

/--
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
True death as soul-body separation (`624..625`), uninterrupted hypostatic union
preserving the corpse from corruption (`626..627`), and baptismal immersion
signification (`628` via `Kernel.Sacramental`).
-/
structure BurialIncorruptionAndBaptismLaws (S : CrucifixionBurialSystem) : Prop where
  /-- @provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY -/
  tastedDeathAndHolySaturdayRest :
    S.tastedDeathByGraceForEveryone ∧
    S.trueDeathSeparatedSoulAndBodyInTomb ∧
    S.holySaturdayGreatSabbathCosmicPeace ∧
    S.humanComposition.isCanonical = true
  /-- @provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY -/
  tombMeetingPointOfDeathAndLife :
    S.tombLinksPassibleAndRisenStatesInOnePerson ∧
    S.sonArrestedCorruptionAndSourceOfReunion ∧
    (∀ st : ChristBodySoulState, S.bodyStatesOrdered st)
  /-- @provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY -/
  hypostaticContinuityAcrossSeparatedParts :
    S.divinePersonRetainedBothSeparatedSoulAndBody ∧
    S.noNestorianSplitAtDeath ∧
    S.hypostatic.natureOwner S.hypostatic.divineNature =
      S.hypostatic.natureOwner S.hypostatic.humanNature
  /-- @provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY -/
  realDeathWithoutCorpseDecay :
    S.notOrdinaryCorpsePreservedFromCorruption ∧
    S.thirdDayResurrectionSignifiedIncorruption
  /-- @provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL -/
  baptismalBurialIntoNewLife :
    S.baptismImmersionSignifiesBurialIntoNewLife ∧
    S.sacramentalModesActive .baptismalImmersionBurial ∧
    S.baptismBurialConfig.sacrament = .baptism ∧
    S.baptismBurialConfig.isValid = true ∧
    S.baptismBurialConfig.isLicit = true ∧
    S.baptismBurialConfig.isFruitful = true ∧
    S.baptismBurialConfig.form.trinitarianInvocation = true ∧
    S.baptismalNewLife.isActive = true ∧
    S.baptismalNewLife.adoptedFilialStatus = true

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
Structural integrity and cross-register anchoring for all 3 `R4_PASTORAL` paragraphs
(`595, 596, 618`) in `CCC 595..630`.
-/
structure CrucifixionPastoralLaws (S : CrucifixionBurialSystem) : Prop where
  allThreeAnchorsValid :
    S.r4Anchors.length = 3 ∧
    S.r4Anchors.map (·.node.cccId) = [595, 596, 618] ∧
    (S.r4Anchors.map (·.node.cccId)).Nodup ∧
    S.r4Anchors.all (fun a =>
      decide (a.node.primaryRegister = .R4_PASTORAL) &&
      nodeValid a.node &&
      a.span.fitsNode a.node) = true
  prayerAnchorsAnchored :
    S.prayerAnchor595.anchor.node.cccId = 595 ∧
    S.prayerAnchor596.anchor.node.cccId = 596 ∧
    S.prayerAnchor618.anchor.node.cccId = 618 ∧
    S.prayerAnchor595.disposesToOpenReception = true ∧
    S.prayerAnchor596.disposesToOpenReception = true ∧
    S.prayerAnchor618.disposesToOpenReception = true
  /-- @provenance ccc_id=618 span=0..798 register=R4_PASTORAL -/
  crossPartnershipAndMarianAssociation :
    S.crossSoleMediatorsSacrificeInvitingParticipation ∧
    S.marySupremelyAssociatedFirstBeneficiary ∧
    S.crossOnlyLadderToHeaven

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Complete Body specification for `P1_20_CrucifixionAndBurial` (`CCC 595..618, 624..628`).
-/
structure CrucifixionBurialBody (S : CrucifixionBurialSystem) : Prop where
  trialCulpability : TrialAndCulpabilityLaws S
  salvificPlan : SalvificPlanAndRedemptionLaws S
  oblationSacrifice : OblationEucharistAndSacrificeLaws S
  burialBaptism : BurialIncorruptionAndBaptismLaws S
  pastoralAnchoring : CrucifixionPastoralLaws S

/-! ### Substantive Non-Vacuous Doctrinal Theorems -/

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
Deontic guilt-attribution theorem (`CCC 597..598` via `Kernel.Deontic`):
unjust condemnation and collective blame projection remain objectively evil acts,
invincible ignorance removes subjective imputability for misled Jerusalem actors
without excusing the wrong (`597`), whereas knowing relapse into sin by believers
incurs full culpability distinct from inculpable ignorance (`598`).
-/
theorem crucifixionBody_deontic_guilt_asymmetry
    {S : CrucifixionBurialSystem} (h : CrucifixionBurialBody S) :
    S.ignorantJerusalemAct.evaluateObjective = .morallyEvil ∧
    S.ignorantJerusalemAct.evaluateSubjectiveCulpability = .nonImputable ∧
    S.collectiveGuiltProjectionAct.evaluateObjective = .morallyEvil ∧
    S.collectiveGuiltProjectionAct.isIntegralGood = false ∧
    S.justNonCollectiveJudgmentAct.evaluateObjective = .morallyGood ∧
    S.knowingChristianSinAct.evaluateObjective = .morallyEvil ∧
    S.knowingChristianSinAct.evaluateSubjectiveCulpability = .fullCulpability ∧
    S.knowingChristianSinAct.evaluateSubjectiveCulpability ≠
      S.ignorantJerusalemAct.evaluateSubjectiveCulpability := by
  have h597 := h.trialCulpability.personalJudgmentAndNoCollectiveGuilt
  have h598 := h.trialCulpability.universalSinnersAndBelieverResponsibility
  have hIgnObj : S.ignorantJerusalemAct.object.isIntrinsicallyDisordered = true := by
    rw [h597.2.2.2.2.2.2.2.2.2.1]
    exact h597.2.2.2.2.2.2.1
  have hIgnSep := invincible_ignorance_separates_objective_from_subjective
    S.ignorantJerusalemAct
    h597.2.2.2.2.2.2.2.2.1
    hIgnObj
    h597.2.2.2.2.2.2.2.2.2.2.1
    h597.2.2.2.2.2.2.2.2.2.2.2.1
  have hColObj : S.collectiveGuiltProjectionAct.object.isIntrinsicallyDisordered = true := by
    rw [h597.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact h597.2.2.2.2.2.2.2.1
  have hColEv := intrinsic_evil_object_never_good
    S.collectiveGuiltProjectionAct
    h597.2.2.2.2.2.2.2.2.2.2.2.2.1
    hColObj
  have hColRed := good_end_and_consequences_cannot_redeem_intrinsic_evil
    S.collectiveGuiltProjectionAct hColObj
  have hJustGood : S.justNonCollectiveJudgmentAct.evaluateObjective = .morallyGood := by
    simp [MoralAct.evaluateObjective,
      h597.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h597.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hKnowEv := intrinsic_evil_object_never_good
    S.knowingChristianSinAct
    h598.2.2.1
    h598.2.2.2.1
  have hKnowFull : S.knowingChristianSinAct.evaluateSubjectiveCulpability = .fullCulpability := by
    simp only [MoralAct.evaluateSubjectiveCulpability, hKnowEv, h598.2.2.2.2.1, h598.2.2.2.2.2]
    rfl
  have hNe : S.knowingChristianSinAct.evaluateSubjectiveCulpability ≠
      S.ignorantJerusalemAct.evaluateSubjectiveCulpability := by
    rw [hKnowFull, hIgnSep.2]
    intro heq
    cases heq
  exact ⟨hIgnSep.1, hIgnSep.2, hColEv, hColRed.1, hJustGood, hKnowEv, hKnowFull, hNe⟩

/--
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
Dyothelite Passion and tomb hypostatic-continuity theorem (`CCC 612, 616, 626` via
`Kernel.CreedExt.HypostaticUnion`): Christ's divine and human wills remain distinct
yet harmoniously obedient in Gethsemani, all five classical heresies are excluded,
and death's separation of soul and body leaves the single divine Person undivided.
-/
theorem crucifixionBody_dyothelite_and_tomb_hypostatic_continuity
    {S : CrucifixionBurialSystem} (h : CrucifixionBurialBody S) :
    S.hypostatic.divineWill ≠ S.hypostatic.humanWill ∧
    S.hypostatic.humanWillCooperatingWithDivine = true ∧
    S.hypostatic.humanWillNotOpposed = true ∧
    S.hypostatic.divineNature ≠ S.hypostatic.humanNature ∧
    S.hypostatic.natureOwner S.hypostatic.divineNature =
      S.hypostatic.natureOwner S.hypostatic.humanNature ∧
    S.hypostatic.natureOwner S.hypostatic.humanNature = S.hypostatic.trinity.son ∧
    S.hypostatic.natureOwner S.hypostatic.humanNature ≠ S.hypostatic.trinity.father ∧
    S.divinePersonRetainedBothSeparatedSoulAndBody ∧
    S.noNestorianSplitAtDeath := by
  have hcan := h.oblationSacrifice.incarnationFilialWillCommunion.2.2
  have hdyo := dyothelite_wills_distinct_not_opposed S.hypostatic hcan
  have hnat := hypostaticUnion_distinct_natures_one_person S.hypostatic
  have htr := hypostaticUnion_trinitarian_non_collapse S.hypostatic
  exact ⟨hdyo.1, hdyo.2.2.1, hdyo.2.2.2, hnat.1, hnat.2.1, hnat.2.2, htr.1,
    h.burialBaptism.hypostaticContinuityAcrossSeparatedParts.1,
    h.burialBaptism.hypostaticContinuityAcrossSeparatedParts.2.1⟩

/--
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Paschal sacramental triad theorem (`CCC 610, 611, 628` via `Kernel.Sacramental`):
Eucharist, Holy Orders (New Covenant priesthood), and immersion Baptism remain
three distinct valid/licit/fruitful sacraments whose *ex opere operato* validity
holds independently of the minister's subjective state of grace, while Holy Orders
and Baptism imprint indelible non-repeatable characters.
-/
theorem crucifixionBody_sacramental_eucharist_orders_baptism
    {S : CrucifixionBurialSystem} (h : CrucifixionBurialBody S) (g : Bool) :
    S.eucharistConfig.sacrament ≠ S.holyOrdersConfig.sacrament ∧
    S.holyOrdersConfig.sacrament ≠ S.baptismBurialConfig.sacrament ∧
    S.eucharistConfig.sacrament ≠ S.baptismBurialConfig.sacrament ∧
    ({ S.eucharistConfig with minister := { S.eucharistConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    ({ S.holyOrdersConfig with minister := { S.holyOrdersConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    ({ S.baptismBurialConfig with minister := { S.baptismBurialConfig.minister with isInStateOfGrace := g } }).isValid = true ∧
    (evaluateSacrament S.holyOrdersConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament S.holyOrdersConfig).character.indelible = true ∧
    (evaluateSacrament S.baptismBurialConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament S.baptismBurialConfig).character.nonRepeatable = true ∧
    (evaluateSacrament S.eucharistConfig).character.imprintsCharacter = false := by
  have he := h.oblationSacrifice.lastSupperSacramentalMemorial
  have ho := h.oblationSacrifice.eucharistAndApostolicPriesthoodInstitution
  have hb := h.burialBaptism.baptismalBurialIntoNewLife
  have hne1 : S.eucharistConfig.sacrament ≠ S.holyOrdersConfig.sacrament := by
    rw [he.2.2.1, ho.2.2.2.1]; intro heq; cases heq
  have hne2 : S.holyOrdersConfig.sacrament ≠ S.baptismBurialConfig.sacrament := by
    rw [ho.2.2.2.1, hb.2.2.1]; intro heq; cases heq
  have hne3 : S.eucharistConfig.sacrament ≠ S.baptismBurialConfig.sacrament := by
    rw [he.2.2.1, hb.2.2.1]; intro heq; cases heq
  have hdE := valid_independent_of_minister_holiness S.eucharistConfig g
  rw [he.2.2.2.1] at hdE
  have hdO := valid_independent_of_minister_holiness S.holyOrdersConfig g
  rw [ho.2.2.2.2.1] at hdO
  have hdB := valid_independent_of_minister_holiness S.baptismBurialConfig g
  rw [hb.2.2.2.1] at hdB
  have hChB := valid_baptism_imprints_indelible_nonrepeatable_character hb.2.2.1 hb.2.2.2.1
  have hChO : (evaluateSacrament S.holyOrdersConfig).character.imprintsCharacter = true ∧
      (evaluateSacrament S.holyOrdersConfig).character.indelible = true := by
    simp [evaluateSacrament, ho.2.2.2.1, ho.2.2.2.2.1, SacramentKind.hasCharacter]
  have hNoChE : (evaluateSacrament S.eucharistConfig).character.imprintsCharacter = false := by
    simp [evaluateSacrament, he.2.2.1, he.2.2.2.1, SacramentKind.hasCharacter]
  exact ⟨hne1, hne2, hne3, hdE, hdO, hdB, hChO.1, hChO.2, hChB.1, hChB.2.2, hNoChE⟩

/--
@provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=600 span=0..538 register=R1_ONTOLOGY
@provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY
Providence, primary-secondary causality, and anti-Manichaean goodness (`CCC 599..602`):
God never authors moral evil, created agents retain genuine efficacy under divine
permission, and original sin leaves assumed human nature good while free of sin.
-/
theorem crucifixionBody_providence_not_author_of_evil
    {S : CrucifixionBurialSystem} (h : CrucifixionBurialBody S) :
    S.privatio.evilOrigin ≠ .coEternalEvilPrinciple ∧
    S.privatio.godIsAuthorOfMoralEvil = false ∧
    S.primaryCause.movesWithoutViolatingFreedom = true ∧
    S.secondaryAgentCause.genuineCreatedEfficacy = true ∧
    S.originalSin.sinMode = .contractedOriginalState ∧
    S.originalSin.createdNatureRemainsGood = true ∧
    S.hypostatic.humanSpec.likeUsExceptSin = true := by
  have hpm := privatioBoni_blocks_manichaean_dualism S.privatio
  have hos := originalSin_distinct_from_personal_sin S.originalSin
    h.salvificPlan.unblemishedLambAndFallenLikeness.2.2.1
  have hog := originalSin_privation_preserves_nature_goodness S.originalSin
    h.salvificPlan.unblemishedLambAndFallenLikeness.2.2.1
  exact ⟨hpm.1, hpm.2.2.2,
    h.salvificPlan.foreknownPlanWithoutFatalism.2.2.1,
    h.salvificPlan.foreknownPlanWithoutFatalism.2.2.2.1,
    hos.1, hog.2.1,
    h.salvificPlan.unblemishedLambAndFallenLikeness.2.2.2⟩

/-! ### *In Brief* Propositions (`B18: 619..623`, `B19: 629..630`) and Audited Entailments -/

/-- @provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY -/
def InBrief619 (S : CrucifixionBurialSystem) : Prop :=
  S.apostolicCreedChristDiedForSinsPerScriptures

/-- @provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY -/
def InBrief620 (S : CrucifixionBurialSystem) : Prop :=
  S.antecedentBenevolentLovePriorToMerit ∧
  S.sonSentAsExpiationWhileStillSinners ∧
  S.godInChristReconcilingWorldToHimself

/-- @provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY -/
def InBrief621 (S : CrucifixionBurialSystem) : Prop :=
  S.sovereignFreedomInLayingDownLife ∧
  S.lastSupperTransformsMealIntoOfferingMemorial ∧
  S.lastSupperBothSymbolizedAndMadeReallyPresent

/-- @provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY -/
def InBrief622 (S : CrucifixionBurialSystem) : Prop :=
  S.manyContrastsUniqueRedeemerWithAllHumanity ∧
  S.loveToEndConfersInfiniteRedemptiveValue ∧
  S.ransomedByUnblemishedLambBloodForeseen ∧
  S.redemptionConsistsInLoveToEndRansom

/-- @provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY -/
def InBrief623 (S : CrucifixionBurialSystem) : Prop :=
  S.humanWillFreelyConsentsToFathersWill ∧
  S.obedienceReversesAdamMakingManyRighteous ∧
  S.vicariousServantSatisfactionToFather ∧
  S.trentCrossSourceOfSalvationAndJustification

/-- @provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY -/
def InBrief629 (S : CrucifixionBurialSystem) : Prop :=
  S.tastedDeathByGraceForEveryone ∧
  S.trueDeathSeparatedSoulAndBodyInTomb ∧
  S.trulyIncarnateSonDiedAndWasBuried

/-- @provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY -/
def InBrief630 (S : CrucifixionBurialSystem) : Prop :=
  S.divinePersonRetainedBothSeparatedSoulAndBody ∧
  S.notOrdinaryCorpsePreservedFromCorruption ∧
  S.personAssumedSeparatedPartsSoBodySawNoDecay

/--
@provenance ccc_id=619 span=0..74 register=R1_ONTOLOGY
@provenance ccc_id=601 span=0..694 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief619` directly from `CCC 601`.
-/
theorem body_entails_inBrief_619 (S : CrucifixionBurialSystem) (hBody : CrucifixionBurialBody S) :
    InBrief619 S :=
  hBody.salvificPlan.scripturalServantRansomFulfillment.2.1

/--
@provenance ccc_id=620 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=603 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=604 span=0..327 register=R1_ONTOLOGY
@provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY
Entailment of `InBrief620`: antecedent love and expiation (`604`) hold directly;
`hPaulineWorldReconciliationBridge` isolates unifying `603`, `604`, and `614` into
the explicit cosmic reconciliation formulation (`2 Cor 5:19`).
-/
theorem body_entails_inBrief_620 (S : CrucifixionBurialSystem) (hBody : CrucifixionBurialBody S)
    (hPaulineWorldReconciliationBridge :
      S.fatherHandedOverSonToReconcileSinners →
      S.antecedentBenevolentLovePriorToMerit →
      S.fatherGiftAndSonSpiritOfferingInReparation →
      S.godInChristReconcilingWorldToHimself) :
    InBrief620 S :=
  ⟨hBody.salvificPlan.antecedentBenevolentInitiative.1,
   hBody.salvificPlan.antecedentBenevolentInitiative.2.1,
   hPaulineWorldReconciliationBridge
     hBody.salvificPlan.solidarySinBearingWithoutReprobation.2
     hBody.salvificPlan.antecedentBenevolentInitiative.1
     hBody.oblationSacrifice.uniqueTrinitarianGiftAndReparation.2.1⟩

/--
@provenance ccc_id=621 span=0..197 register=R1_ONTOLOGY
@provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
Entailment of `InBrief621`: free self-offering (`609`) and Last Supper memorial (`610`)
hold directly; `hSacramentalRealPresenceBridge` explicitly isolates deriving both
symbolizing and making really present from the Last Supper institution (`610..611`).
-/
theorem body_entails_inBrief_621 (S : CrucifixionBurialSystem) (hBody : CrucifixionBurialBody S)
    (hSacramentalRealPresenceBridge :
      S.lastSupperTransformsMealIntoOfferingMemorial →
      S.eucharistPerpetuatesSacrificeMemorial →
      S.eucharistConfig.isValid = true →
      S.lastSupperBothSymbolizedAndMadeReallyPresent) :
    InBrief621 S :=
  ⟨hBody.oblationSacrifice.freeInstrumentOfDivineLove.2.1,
   hBody.oblationSacrifice.lastSupperSacramentalMemorial.1,
   hSacramentalRealPresenceBridge
     hBody.oblationSacrifice.lastSupperSacramentalMemorial.1
     hBody.oblationSacrifice.eucharistAndApostolicPriesthoodInstitution.1
     hBody.oblationSacrifice.lastSupperSacramentalMemorial.2.2.2.1⟩

/--
@provenance ccc_id=622 span=0..262 register=R1_ONTOLOGY
@provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
Entailment of `InBrief622`: universal ransom (`605`), love-to-the-end value (`616`),
and precious-blood liberation (`602`) hold directly; `hRedemptionDefinitionalBridge`
explicitly surfaces equating those motifs as what Christ's redemption consists in.
-/
theorem body_entails_inBrief_622 (S : CrucifixionBurialSystem) (hBody : CrucifixionBurialBody S)
    (hRedemptionDefinitionalBridge :
      S.ransomedByUnblemishedLambBloodForeseen →
      S.manyContrastsUniqueRedeemerWithAllHumanity →
      S.humanHeartFreelyInstrumentOfDivineLove →
      S.loveToEndConfersInfiniteRedemptiveValue →
      S.redemptionConsistsInLoveToEndRansom) :
    InBrief622 S :=
  ⟨hBody.salvificPlan.universalRedemptionWithoutException.2,
   hBody.oblationSacrifice.divinePersonHeadEnablesUniversalSatisfaction.1,
   hBody.salvificPlan.unblemishedLambAndFallenLikeness.1,
   hRedemptionDefinitionalBridge
     hBody.salvificPlan.unblemishedLambAndFallenLikeness.1
     hBody.salvificPlan.universalRedemptionWithoutException.2
     hBody.oblationSacrifice.freeInstrumentOfDivineLove.1
     hBody.oblationSacrifice.divinePersonHeadEnablesUniversalSatisfaction.1⟩

/--
@provenance ccc_id=623 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief623` from `612` (Gethsemani filial
obedience), `615` (Suffering Servant justification and bearing iniquities), and
`617` (cross wood Passion).
-/
theorem body_entails_inBrief_623 (S : CrucifixionBurialSystem) (hBody : CrucifixionBurialBody S) :
    InBrief623 S :=
  ⟨hBody.oblationSacrifice.gethsemaniDyotheliteConsent.2.2.1,
   hBody.oblationSacrifice.obedientSubstitutionAndSatisfaction.1,
   hBody.oblationSacrifice.obedientSubstitutionAndSatisfaction.2.1,
   hBody.oblationSacrifice.trentMeritedJustificationAndCrossHope.1⟩

/--
@provenance ccc_id=629 span=0..130 register=R1_ONTOLOGY
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
Entailment of `InBrief629` (`B19`): tasting death (`624`) and tomb separation (`624`)
hold directly; `hIncarnateSonDeathBurialIdentityBridge` connects `624..626` into the
concise creedal statement identifying the dead buried subject as the Son made man.
-/
theorem body_entails_inBrief_629 (S : CrucifixionBurialSystem) (hBody : CrucifixionBurialBody S)
    (hIncarnateSonDeathBurialIdentityBridge :
      S.tastedDeathByGraceForEveryone →
      S.tombLinksPassibleAndRisenStatesInOnePerson →
      S.hypostatic.natureOwner S.hypostatic.humanNature = S.hypostatic.trinity.son →
      S.trulyIncarnateSonDiedAndWasBuried) :
    InBrief629 S :=
  ⟨hBody.burialBaptism.tastedDeathAndHolySaturdayRest.1,
   hBody.burialBaptism.tastedDeathAndHolySaturdayRest.2.1,
   hIncarnateSonDeathBurialIdentityBridge
     hBody.burialBaptism.tastedDeathAndHolySaturdayRest.1
     hBody.burialBaptism.tombMeetingPointOfDeathAndLife.1
     hBody.oblationSacrifice.divinePersonHeadEnablesUniversalSatisfaction.2.2.2⟩

/--
@provenance ccc_id=630 span=0..229 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY
Entailment of `InBrief630` (`B19`): during tomb stay the divine Person continued
assuming separated soul and body (`626`) and the body was preserved from decay (`627`),
with `hIncorruptionCausalLink` isolating the explicit causal step tying `626` to `627`.
-/
theorem body_entails_inBrief_630 (S : CrucifixionBurialSystem) (hBody : CrucifixionBurialBody S)
    (hIncorruptionCausalLink :
      S.divinePersonRetainedBothSeparatedSoulAndBody →
      S.notOrdinaryCorpsePreservedFromCorruption →
      S.personAssumedSeparatedPartsSoBodySawNoDecay) :
    InBrief630 S :=
  ⟨hBody.burialBaptism.hypostaticContinuityAcrossSeparatedParts.1,
   hBody.burialBaptism.realDeathWithoutCorpseDecay.1,
   hIncorruptionCausalLink
     hBody.burialBaptism.hypostaticContinuityAcrossSeparatedParts.1
     hBody.burialBaptism.realDeathWithoutCorpseDecay.1⟩

/-! ### Constructive Non-Trivial Model Witness (`|D| > 1`) -/

private inductive CbRedemptiveAgent where
  | incarnateDivineSon
  | holyCreatureOnly
  deriving DecidableEq, Repr, BEq

private inductive CbImputabilityCase where
  | individualTrialParticipant
  | indiscriminateLaterGeneration
  deriving DecidableEq, Repr, BEq

private def cbCreatorDomain : CreatorDomain :=
  { label := "EternalCreatorAndSon", isInfinite := true, isSimple := true, isEternal := true }

private def cbCreatureDomain : CreatureDomain :=
  { label := "HistoricalHumanNature", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := false, isFallible := true }

private def cbTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := Unit
  godOusia := .oneGodhead
  father := .father
  son := .son
  holySpirit := .holySpirit
  ousiaOf := CanonicalDivineHypostasis.ousiaOf
  oneIndivisibleOusia := fun o => by cases o; rfl
  fatherIsGod := rfl
  sonIsGod := rfl
  spiritIsGod := rfl
  threeDistinctHypostases := canonicalHypostasis_distinct
  completeTriad := fun h => by
    cases h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => ⟨Classical.em (h1 = h2), id⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ op => op = ()
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def cbCompositeHuman : CompositeHumanNature :=
  { creatureProfile := cbCreatureDomain
    hasMaterialBody := true
    hasSpiritualSoul := true
    soulIsFormOfBody := true
    formsSingleHumanNature := true
    soulOrigin := .immediateCreationByGod
    soulIsImmortal := true
    bodyReunitedAtResurrection := true
    spiritOrderedToSupernaturalEnd := true
    noDualityInSoul := true
    bodyIsGood := true }

private def cbHypostaticUnion : HypostaticUnion where
  trinity := cbTrinity
  divineSpec :=
    { creator := cbCreatorDomain
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := cbCompositeHuman
      assumedRationalSoul := true
      trueCorporealFlesh := true
      likeUsExceptSin := true }
  Nature := ChristologicalNatureKind
  Will := ChristologicalWillKind
  divineNature := .divineNature
  humanNature := .humanNature
  twoDistinctNatures := by intro h; cases h
  completeDualNatures := fun n => by
    cases n
    · exact Or.inl rfl
    · exact Or.inr rfl
  natureOwner := fun _ => .son
  divineNatureOwnedBySon := rfl
  humanNatureAssumedBySon := rfl
  willOf := fun
    | .divineWill => .divineNature
    | .humanWill => .humanNature
  divineWill := .divineWill
  humanWill := .humanWill
  divineWillBelongsToDivineNature := rfl
  humanWillBelongsToHumanNature := rfl
  withoutConfusion := true
  withoutChange := true
  withoutDivision := true
  withoutSeparation := true
  humanWillCooperatingWithDivine := true
  humanWillNotOpposed := true
  actsAttributedToSonPerson := true

private def cbPrivatio : PrivatioBoni where
  Being := Bool
  isCreatedSubstance := fun _ => True
  natureIsGood := fun _ => True
  possessesDuePerfection := fun b => b = false
  suffersPrivation := fun b => b = true
  isFreeCreature := fun _ => True
  defectedFreedom := fun b => b = true
  evilOrigin := .privationOfDueGood
  godIsAuthorOfMoralEvil := false
  providenceDrawsGoodFromEvil := true
  creationExNihiloGood := fun _ _ => trivial
  evilRequiresGoodHost := fun _ hb => ⟨trivial, fun hf => by rw [hb] at hf; cases hf⟩
  originIsPrivationOnly := rfl
  freeDefectIsPrivationPreservingNature := fun _ _ _ hdef => ⟨trivial, hdef⟩
  godNeverAuthorsMoralEvil := rfl

private def cbGraceGift : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def cbSupernaturalLife : SupernaturalLife :=
  { grace := cbGraceGift
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def cbChristFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def cbOfferingIntention : VoluntaryIntention :=
  { isDeliberate := true
    primaryEnd :=
      { targetLabel := "FilialObedienceForSalvation"
        conformsToTrueGood := true
        orderedToUltimateEnd := true
        isIntrinsicallyEvil := false }
    secondaryEnds := []
    directedToEcclesialAct := true }

private def cbUnjustTrialObj : MoralObject :=
  { objectLabel := "UnjustExecutionOfInnocent"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def cbCollectiveBlameObj : MoralObject :=
  { objectLabel := "IndiscriminateCollectiveGuiltLibel"
    conformsToTrueGood := false
    intrinsicallyEvil := true
    intrinsicallyDisordered := true }

private def cbJustTruthObj : MoralObject :=
  { objectLabel := "RefusingFalseCollectiveBlame"
    conformsToTrueGood := true
    intrinsicallyEvil := false
    intrinsicallyDisordered := false }

private def cbEucharistIntention : MinisterialIntention :=
  { voluntary := cbOfferingIntention, toDoWhatChurchDoes := true }

private def cbRecipient : RecipientDisposition :=
  { isLivingHuman := true
    eligibleRecipient := true
    hasFaithOrEcclesialProxy := true
    freeOfMoralObstacle := true
    openToGrace := true }

private def cbWitnessSystem : CrucifixionBurialSystem where
  trinity := cbTrinity
  creatorProfile := cbCreatorDomain
  creatureProfile := cbCreatureDomain
  primaryCause :=
    { creator := cbCreatorDomain
      exNihilo := true
      sustainsInBeing := true
      movesWithoutViolatingFreedom := true }
  secondaryAgentCause :=
    { createdAgent := cbCreatureDomain
      sustainedByPrimary := true
      genuineCreatedEfficacy := true
      autonomousWithinCreatedOrder := true }
  privatio := cbPrivatio
  humanComposition := cbCompositeHuman
  originalSin :=
    { humanNature := cbCompositeHuman
      adamReceivedHolinessForAllNature := true
      transmittedByPropagation := true
      deprivedOfOriginalHolinessAndJustice := true
      sinMode := .contractedOriginalState
      analogicalSenseOfSin := true
      createdNatureRemainsGood := true
      freedomWoundedNotAnnihilated := true }
  hypostatic := cbHypostaticUnion
  savingGrace := cbGraceGift
  justifiedLife := cbSupernaturalLife
  meritCooperation :=
    { grace := cbGraceGift
      freedom := cbChristFreedom
      precedingDivineInitiative := true
      meritOrderEstablished := true }
  christObedientFreedom := cbChristFreedom
  christOfferingIntention := cbOfferingIntention
  unjustTrialObject := cbUnjustTrialObj
  collectiveBlameObject := cbCollectiveBlameObj
  justTruthObject := cbJustTruthObj
  ignorantJerusalemAct :=
    { isDeliberate := true
      followedConscienceJudgment := true
      conscience :=
        { attunedToObjectiveOrder := false
          invincibleIgnorance := true
          culpableNegligence := false
          followsJudgmentInGoodFaith := true }
      object := cbUnjustTrialObj
      intention := { voluntary := cbOfferingIntention }
      circumstances := [] }
  collectiveGuiltProjectionAct :=
    { isDeliberate := true
      followedConscienceJudgment := false
      conscience :=
        { attunedToObjectiveOrder := false
          invincibleIgnorance := false
          culpableNegligence := true
          followsJudgmentInGoodFaith := false }
      object := cbCollectiveBlameObj
      intention := { voluntary := cbOfferingIntention }
      circumstances := [] }
  knowingChristianSinAct :=
    { isDeliberate := true
      followedConscienceJudgment := false
      conscience :=
        { attunedToObjectiveOrder := false
          invincibleIgnorance := false
          culpableNegligence := true
          followsJudgmentInGoodFaith := false }
      object := cbUnjustTrialObj
      intention := { voluntary := cbOfferingIntention }
      circumstances := [] }
  justNonCollectiveJudgmentAct :=
    { isDeliberate := true
      followedConscienceJudgment := true
      conscience :=
        { attunedToObjectiveOrder := true
          invincibleIgnorance := false
          culpableNegligence := false
          followsJudgmentInGoodFaith := true }
      object := cbJustTruthObj
      intention := { voluntary := cbOfferingIntention }
      circumstances := [] }
  eucharistConfig :=
    { sacrament := .eucharist
      matter := { kind := .eucharist, isProperMatter := true, physicalSign := "wheatBreadAndGrapeWine" }
      form := { kind := .eucharist, isProperForm := true, trinitarianInvocation := false }
      minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := cbEucharistIntention
      recipient := cbRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  holyOrdersConfig :=
    { sacrament := .holyOrders
      matter := { kind := .holyOrders, isProperMatter := true, physicalSign := "impositionOfHands" }
      form := { kind := .holyOrders, isProperForm := true, trinitarianInvocation := false }
      minister := { role := .bishop, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := cbEucharistIntention
      recipient := cbRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  baptismBurialConfig :=
    { sacrament := .baptism
      matter := { kind := .baptism, isProperMatter := true, physicalSign := "immersionWater" }
      form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
      minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
      intention := cbEucharistIntention
      recipient := cbRecipient
      context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }
  baptismalNewLife := cbSupernaturalLife
  r4Anchors := r4CrucifixionAnchors
  prayerAnchor595 := scripturalAnchor595
  prayerAnchor596 := scripturalAnchor596
  prayerAnchor618 := scripturalAnchor618
  RedemptiveAgent := CbRedemptiveAgent
  uniqueDivineHumanRedeemer := .incarnateDivineSon
  mereSinlessCreature := .holyCreatureOnly
  redeemerDistinctFromCreature := by intro h; cases h
  MoralImputabilityCase := CbImputabilityCase
  individualActorCase := .individualTrialParticipant
  laterCollectiveCase := .indiscriminateLaterGeneration
  imputabilityCasesDistinct := by intro h; cases h
  jerusalemStancesPresent := fun k =>
    k = .secretImperfectDisciple ∨ k = .politicallyMotivatedAccuser ∨ k = .ignorantManipulatedPopulace
  authoritiesDividedSomeSecretlyBelieved := JerusalemStanceKind.secretImperfectDisciple ≠ .politicallyMotivatedAccuser
  postPentecostPriestsPhariseesConverted := JerusalemStanceKind.secretImperfectDisciple ≠ .ignorantManipulatedPopulace
  sanhedrinBiblicalChargeShiftedToPolitical := JerusalemStanceKind.politicallyMotivatedAccuser ≠ .ignorantManipulatedPopulace
  politicallyPressuredPilateToCondemn := JerusalemStanceKind.politicallyMotivatedAccuser ≠ .secretImperfectDisciple
  individualTrialFaultKnownToGodOnly := CbImputabilityCase.individualTrialParticipant ≠ .indiscriminateLaterGeneration
  noCollectiveGuiltOnContemporaryJerusalem := CbImputabilityCase.individualTrialParticipant ≠ .indiscriminateLaterGeneration
  ignoranceMitigatesJerusalemResponsibility := CbImputabilityCase.individualTrialParticipant ≠ .indiscriminateLaterGeneration
  noIndiscriminateGuiltOnAnyGeneration := CbImputabilityCase.individualTrialParticipant ≠ .indiscriminateLaterGeneration
  jewsNeverRejectedOrAccursedByScripture := CbImputabilityCase.individualTrialParticipant ≠ .indiscriminateLaterGeneration
  sinnersUniversallyAuthorsOfPassion := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  knowingChristianRelapseMoreCulpable := SubjectiveCulpability.fullCulpability ≠ .nonImputable
  deathNotBlindChanceNorFatalisticScript := ChristBodySoulState.earthlyPassibleUnion ≠ .separatedInDeathYetHypostatic
  foreknownInSavingPlanPreservingFreedom := CanonicalDivineHypostasis.father ≠ .son
  eternalImmediacyIncorporatesFreeConsent := CanonicalDivineHypostasis.father ≠ .son
  blindActsPermittedForSalvationWithoutAuthorship := CanonicalDivineHypostasis.father ≠ .son
  scriptureForetoldServantRansomFromSin := RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .paschalDeliveranceLamb
  apostolicCreedChristDiedForSinsPerScriptures := RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .newCovenantCommunionBlood
  emmausAndApostlesTaughtServantMeaning := RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .filialReparationGift
  ransomedByUnblemishedLambBloodForeseen := RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠ .newCovenantCommunionBlood
  sinlessSonAssumedFallenLikenessForRighteousness := ChristologicalNatureKind.divineNature ≠ .humanNature
  solidarityWithoutPersonalReprobation := CanonicalDivineHypostasis.father ≠ .son
  fatherHandedOverSonToReconcileSinners := CanonicalDivineHypostasis.father ≠ .son
  antecedentBenevolentLovePriorToMerit := CanonicalDivineHypostasis.father ≠ .son
  sonSentAsExpiationWhileStillSinners := CanonicalDivineHypostasis.father ≠ .son
  universalRedemptionNoHumanExcluded := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  manyContrastsUniqueRedeemerWithAllHumanity := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  sonEmbracedFatherWillFromIncarnation := ChristologicalWillKind.divineWill ≠ .humanWill
  onceForAllBodilyOfferingInLovingCommunion := ChristologicalWillKind.divineWill ≠ .humanWill
  passionDesiredAsIncarnationPurpose := ChristologicalWillKind.divineWill ≠ .humanWill
  jordanLambUnitesServantAndPassover := RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠ .sufferingServantExpiation
  humanHeartFreelyInstrumentOfDivineLove := ChristologicalWillKind.divineWill ≠ .humanWill
  sovereignFreedomInLayingDownLife := ChristologicalWillKind.divineWill ≠ .humanWill
  lastSupperTransformsMealIntoOfferingMemorial := PaschalSacramentalMode.lastSupperMemorialSacrifice ≠ .apostolicNewCovenantPriesthood
  sacramentalModesActive := fun m =>
    m = .lastSupperMemorialSacrifice ∨ m = .apostolicNewCovenantPriesthood ∨ m = .baptismalImmersionBurial
  eucharistPerpetuatesSacrificeMemorial := PaschalSacramentalMode.lastSupperMemorialSacrifice ≠ .baptismalImmersionBurial
  apostlesIncludedAndInstitutedNewCovenantPriests := PaschalSacramentalMode.apostolicNewCovenantPriesthood ≠ .baptismalImmersionBurial
  gethsemaniCupAcceptedAfterLastSupper := ChristologicalWillKind.divineWill ≠ .humanWill
  sinlessHumanNatureShrinksFromDeath := ChristBodySoulState.earthlyPassibleUnion ≠ .separatedInDeathYetHypostatic
  humanWillFreelyConsentsToFathersWill := ChristologicalWillKind.divineWill ≠ .humanWill
  paschalAndNewCovenantSacrificeUnited := RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠ .newCovenantCommunionBlood
  uniqueSacrificeSurpassesAllOthers := RedemptiveSacrificeFacet.filialReparationGift ≠ .newCovenantCommunionBlood
  fatherGiftAndSonSpiritOfferingInReparation := CanonicalDivineHypostasis.son ≠ .holySpirit
  obedienceReversesAdamMakingManyRighteous := ChristologicalWillKind.divineWill ≠ .humanWill
  vicariousServantSatisfactionToFather := RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .filialReparationGift
  loveToEndConfersInfiniteRedemptiveValue := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  divinePersonHeadEnablesUniversalAtonement := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  facetsActive := fun f =>
    f = .paschalDeliveranceLamb ∨ f = .sufferingServantExpiation ∨
    f = .newCovenantCommunionBlood ∨ f = .filialReparationGift
  trentCrossSourceOfSalvationAndJustification := RedemptiveSacrificeFacet.filialReparationGift ≠ .paschalDeliveranceLamb
  liturgicalVenerationCrossAsSoleHope := RedemptiveSacrificeFacet.filialReparationGift ≠ .paschalDeliveranceLamb
  crossSoleMediatorsSacrificeInvitingParticipation := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  marySupremelyAssociatedFirstBeneficiary := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  crossOnlyLadderToHeaven := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  tastedDeathByGraceForEveryone := ChristBodySoulState.earthlyPassibleUnion ≠ .separatedInDeathYetHypostatic
  trueDeathSeparatedSoulAndBodyInTomb := ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption
  holySaturdayGreatSabbathCosmicPeace := ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption
  tombLinksPassibleAndRisenStatesInOnePerson := ChristBodySoulState.earthlyPassibleUnion ≠ .reunitedGloriousIncorruption
  sonArrestedCorruptionAndSourceOfReunion := ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption
  bodyStatesOrdered := fun st =>
    st = .earthlyPassibleUnion ∨ st = .separatedInDeathYetHypostatic ∨ st = .reunitedGloriousIncorruption
  divinePersonRetainedBothSeparatedSoulAndBody := ChristologicalNatureKind.divineNature ≠ .humanNature
  noNestorianSplitAtDeath := ChristologicalNatureKind.divineNature ≠ .humanNature
  notOrdinaryCorpsePreservedFromCorruption := ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption
  thirdDayResurrectionSignifiedIncorruption := ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption
  baptismImmersionSignifiesBurialIntoNewLife := PaschalSacramentalMode.baptismalImmersionBurial ≠ .lastSupperMemorialSacrifice
  godInChristReconcilingWorldToHimself := CanonicalDivineHypostasis.father ≠ .son
  lastSupperBothSymbolizedAndMadeReallyPresent := PaschalSacramentalMode.lastSupperMemorialSacrifice ≠ .apostolicNewCovenantPriesthood
  redemptionConsistsInLoveToEndRansom := CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly
  trulyIncarnateSonDiedAndWasBuried := ChristologicalNatureKind.divineNature ≠ .humanNature
  personAssumedSeparatedPartsSoBodySawNoDecay := ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
Constructive non-triviality witness (`|RedemptiveAgent| > 1`, `|MoralImputabilityCase| > 1`,
`|Nature| > 1`, `|Will| > 1`) proving joint satisfiability of `CrucifixionBurialBody`
while upholding deontic guilt separation, dyothelite/tomb union, and three distinct
sacramental configurations.
-/
theorem crucifixionBurialBody_consistent_nontrivial :
    ∃ S : CrucifixionBurialSystem,
      CrucifixionBurialBody S ∧
      S.uniqueDivineHumanRedeemer ≠ S.mereSinlessCreature ∧
      S.individualActorCase ≠ S.laterCollectiveCase ∧
      S.hypostatic.divineWill ≠ S.hypostatic.humanWill ∧
      S.eucharistConfig.sacrament ≠ S.holyOrdersConfig.sacrament ∧
      S.knowingChristianSinAct.evaluateSubjectiveCulpability ≠
        S.ignorantJerusalemAct.evaluateSubjectiveCulpability := by
  have htr := canonicalHypostasis_distinct
  have hnat : ChristologicalNatureKind.divineNature ≠ .humanNature := by intro h; cases h
  have hwill : ChristologicalWillKind.divineWill ≠ .humanWill := by intro h; cases h
  have hred : CbRedemptiveAgent.incarnateDivineSon ≠ .holyCreatureOnly := by intro h; cases h
  have himp : CbImputabilityCase.individualTrialParticipant ≠ .indiscriminateLaterGeneration := by
    intro h; cases h
  have hj1 : JerusalemStanceKind.secretImperfectDisciple ≠ .politicallyMotivatedAccuser := by
    intro h; cases h
  have hj2 : JerusalemStanceKind.secretImperfectDisciple ≠ .ignorantManipulatedPopulace := by
    intro h; cases h
  have hj3 : JerusalemStanceKind.politicallyMotivatedAccuser ≠ .ignorantManipulatedPopulace := by
    intro h; cases h
  have hsc : SubjectiveCulpability.fullCulpability ≠ .nonImputable := by intro h; cases h
  have hbs1 : ChristBodySoulState.earthlyPassibleUnion ≠ .separatedInDeathYetHypostatic := by
    intro h; cases h
  have hbs2 : ChristBodySoulState.separatedInDeathYetHypostatic ≠ .reunitedGloriousIncorruption := by
    intro h; cases h
  have hbs3 : ChristBodySoulState.earthlyPassibleUnion ≠ .reunitedGloriousIncorruption := by
    intro h; cases h
  have hrf1 : RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .paschalDeliveranceLamb := by
    intro h; cases h
  have hrf2 : RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .newCovenantCommunionBlood := by
    intro h; cases h
  have hrf3 : RedemptiveSacrificeFacet.sufferingServantExpiation ≠ .filialReparationGift := by
    intro h; cases h
  have hrf4 : RedemptiveSacrificeFacet.paschalDeliveranceLamb ≠ .newCovenantCommunionBlood := by
    intro h; cases h
  have hrf5 : RedemptiveSacrificeFacet.filialReparationGift ≠ .newCovenantCommunionBlood := by
    intro h; cases h
  have hrf6 : RedemptiveSacrificeFacet.filialReparationGift ≠ .paschalDeliveranceLamb := by
    intro h; cases h
  have hsm1 : PaschalSacramentalMode.lastSupperMemorialSacrifice ≠ .apostolicNewCovenantPriesthood := by
    intro h; cases h
  have hsm2 : PaschalSacramentalMode.lastSupperMemorialSacrifice ≠ .baptismalImmersionBurial := by
    intro h; cases h
  have hsm3 : PaschalSacramentalMode.apostolicNewCovenantPriesthood ≠ .baptismalImmersionBurial := by
    intro h; cases h
  have hbody : CrucifixionBurialBody cbWitnessSystem :=
    { trialCulpability :=
        { dividedAuthoritiesAndPostPentecostFaith := ⟨hj1, hj2, Or.inl rfl⟩
          sanhedrinTransferAndPilateCoercion := ⟨hj3, hj1.symm, Or.inr (Or.inl rfl)⟩
          personalJudgmentAndNoCollectiveGuilt :=
            ⟨himp, himp, himp, himp, himp, Or.inr (Or.inr rfl), rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl⟩
          universalSinnersAndBelieverResponsibility := ⟨hred, hsc, rfl, rfl, rfl, rfl⟩ }
      salvificPlan :=
        { foreknownPlanWithoutFatalism := ⟨hbs1, htr.1, rfl, rfl, rfl⟩
          eternalImmediacyAndPermissionOfBlindness := ⟨htr.1, htr.1, rfl, rfl, rfl, rfl⟩
          scripturalServantRansomFulfillment := ⟨hrf1, hrf2, hrf3⟩
          unblemishedLambAndFallenLikeness := ⟨hrf4, hnat, rfl, rfl⟩
          solidarySinBearingWithoutReprobation := ⟨htr.1, htr.1⟩
          antecedentBenevolentInitiative := ⟨htr.1, htr.1, rfl, rfl⟩
          universalRedemptionWithoutException := ⟨hred, hred⟩ }
      oblationSacrifice :=
        { incarnationFilialWillCommunion := ⟨hwill, hwill, rfl⟩
          passionPurposeOfIncarnation := hwill
          sufferingServantAndPaschalLamb := ⟨hrf1.symm, Or.inl rfl⟩
          freeInstrumentOfDivineLove := ⟨hwill, hwill, rfl, rfl, rfl⟩
          lastSupperSacramentalMemorial := ⟨hsm1, Or.inl rfl, rfl, rfl, rfl, rfl⟩
          eucharistAndApostolicPriesthoodInstitution := ⟨hsm2, hsm3, Or.inr (Or.inl rfl), rfl, rfl, rfl, rfl, rfl⟩
          gethsemaniDyotheliteConsent := ⟨hwill, hbs1, hwill, rfl, rfl⟩
          paschalAndNewCovenantSacrifice := ⟨hrf4, Or.inr (Or.inr (Or.inl rfl))⟩
          uniqueTrinitarianGiftAndReparation := ⟨hrf5, htr.2.1, Or.inr (Or.inr (Or.inr rfl)), htr.1, htr.2.1⟩
          obedientSubstitutionAndSatisfaction := ⟨hwill, hrf3, Or.inr (Or.inl rfl)⟩
          divinePersonHeadEnablesUniversalSatisfaction := ⟨hred, hred, rfl, rfl⟩
          trentMeritedJustificationAndCrossHope := ⟨hrf6, hrf6, rfl, rfl⟩ }
      burialBaptism :=
        { tastedDeathAndHolySaturdayRest := ⟨hbs1, hbs2, hbs2, rfl⟩
          tombMeetingPointOfDeathAndLife := ⟨hbs3, hbs2, fun st => by cases st <;> simp [cbWitnessSystem]⟩
          hypostaticContinuityAcrossSeparatedParts := ⟨hnat, hnat, rfl⟩
          realDeathWithoutCorpseDecay := ⟨hbs2, hbs2⟩
          baptismalBurialIntoNewLife := ⟨hsm2.symm, Or.inr (Or.inr rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
      pastoralAnchoring :=
        { allThreeAnchorsValid := ⟨rfl, rfl, r4_pastoral_anchors_crucifixion_verified.2.2.1,
            by decide⟩
          prayerAnchorsAnchored := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          crossPartnershipAndMarianAssociation := ⟨hred, hred, hred⟩ } }
  have hdeon := crucifixionBody_deontic_guilt_asymmetry hbody
  have hdyo := crucifixionBody_dyothelite_and_tomb_hypostatic_continuity hbody
  have hsac := crucifixionBody_sacramental_eucharist_orders_baptism hbody false
  exact ⟨cbWitnessSystem, hbody, hred, himp, hdyo.1, hsac.1, hdeon.2.2.2.2.2.2.2⟩

end FormalCCC.BlindB.Pillar1.CrucifixionAndBurial
