import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated
import FormalCCC.ImplicitPremises.Pillar1.HierarchyLaityConsecrated
import FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated

/-!
Constructive Model Witnesses, Implicit-Premise Instantiations (`IP-1540 .. IP-1547`),
and Unbridged *In Brief* Countermodels for `P1_27_HierarchyLaityConsecrated`
(`CCC 871..945`, Tier 2, `inBriefBlock_28` / `B28`).

1. Instantiates ALL three structures declared in
   `FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated`:
   - `CanonicalHierarchyLaityConsecratedModel` (`witnessHierarchyModel`)
   - `CanonicalHierarchyLaityConsecratedBody` (`witnessHierarchyBody`)
   - `HierarchyLaityConsecratedInBriefPredicates` (`witnessHierarchyInBrief`, derived via
     `body_entails_hierarchyLaityConsecrated_inBrief` consuming `witnessIP1540 .. witnessIP1547`)
2. Instantiates ALL eight uncovered implicit bridges `IP-1540 .. IP-1547` from
   `FormalCCC.ImplicitPremises.Pillar1.HierarchyLaityConsecrated`.
3. Verifies guardrails, all `11` `R4_PASTORAL` anchors (`896..945`), and bidirectional
   `BlindA ↔ Canonical` equivalence (`toBlindADoctrine`,
   `blindA_withAuditCoherence_implies_canonicalBody`, `canonical_inBrief_iff_blindA`).
4. Exports positive non-triviality witness theorems (`WIT-1540 .. WIT-1542`, within reserved
   `WIT-1540..1559`) proving multi-element separation across Trinitarian hypostases,
   analogical Head/minister/laity entities, ecclesial communities, canonical faithful divisions,
   ordained grades, episcopal offices, Magisterial assent modes, supply offices, evangelical
   counsels, consecrated life forms, pastoral genres, moral acts, and anchor counts (`≥ 2`).
5. Constructs explicit unbridged and boundary countermodels (`countermodelHLC_Unbridged935`,
   `countermodelHLC_UnbridgedAll`) proving `CanonicalHierarchyLaityConsecratedBody`,
   zero-bridge `InBrief936, 939, 943, 945`, and direct cores (`934_core, 935_core,
   937_core, 938_core, 940_core, 941_core, 942_core, 944_core`) hold while bridged
   *In Brief* summaries (`934, 935, 937, 938, 940, 941, 942, 944`) and
   `HierarchyLaityConsecratedInBriefPredicates` fail when `IP-1540 .. IP-1547` targets
   are `False`, plus bridge uninhabitability and Track A `InBrief935` boundary separation.
-/

namespace FormalCCC.Models.Pillar1.HierarchyLaityConsecrated

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.HierarchyLaityConsecrated
open FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated
  (ChristifidelesDivision ChristTriuneOffice OrdainedGrade MagisterialMode
   MagisterialAssentKind EvangelicalCounselKind ConsecratedFormKind
   HierarchyPastoralGenre)
open FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated

/-!
### 1. Concrete Non-Trivial Carriers & Kernel Profiles (`CCC 871..933`)
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
@provenance ccc_id=882 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=892 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=912 span=0..412 register=R3_DEONTIC
@provenance ccc_id=916 span=0..439 register=R1_ONTOLOGY
-/

/-- External Trinitarian operations across hierarchy, sacramental life, and mission (`CCC 871, 877`). -/
inductive WitnessHLC_Operation where
  | ecclesialSanctification
  | apostolicCommission
  | baptismalConsecration
  deriving DecidableEq, Repr, BEq

/-- Ecclesial community carrier distinguishing Catholic fullness from separated bodies (`CCC 882, 886`). -/
inductive WitnessHLC_Community where
  | catholicChurch
  | separatedCommunity
  deriving DecidableEq, Repr, BEq

/-- Three-element analogical carrier separating Christ the Head from ordained ministers and laity (`CCC 875`). -/
inductive WitnessHLC_Entity where
  | christHead
  | bishopMinister
  | layFaithful
  deriving DecidableEq, Repr, BEq

private def hlcOriginOpposed (h1 h2 : CanonicalDivineHypostasis) : Prop :=
  hasOppositionOfRelation h1.propriety h2.propriety = true ∨
  ((h1 = .father ∨ h1 = .son) ∧ h2 = .holySpirit) ∨
  (h1 = .holySpirit ∧ (h2 = .father ∨ h2 = .son))

private theorem hlcOriginOpposed_refl_false (h : CanonicalDivineHypostasis) :
    ¬ hlcOriginOpposed h h := by
  cases h <;>
    simp [hlcOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

private theorem hlcOriginOpposed_of_ne {h1 h2 : CanonicalDivineHypostasis}
    (hne : h1 ≠ h2) : hlcOriginOpposed h1 h2 := by
  cases h1 <;> cases h2 <;>
    first
    | exact absurd rfl hne
    | simp [hlcOriginOpposed, hasOppositionOfRelation, CanonicalDivineHypostasis.propriety]

/-- Concrete 1-Ousia / 3-Hypostasis Trinitarian ontology grounding apostolic collegiality (`CCC 877`). -/
def witnessHLC_Trinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := WitnessHLC_Operation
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
  opposedByOrigin := hlcOriginOpposed
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · refine ⟨Or.inl heq, fun hopp => ?_⟩
      subst heq
      exact absurd hopp (hlcOriginOpposed_refl_false h1)
    · exact ⟨Or.inr (hlcOriginOpposed_of_ne heq), fun _ => heq⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun h _ => h.ousiaOf = .oneGodhead
  inseparableOperationAdExtra := fun h1 h2 _ => by
    cases h1 <;> cases h2 <;> exact Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/-- Canonical `EcclesialCommunion` modeling Petrine/episcopal unity and *subsistit in* (`CCC 880..886`). -/
def witnessHLC_Ecclesial : EcclesialCommunion where
  Community := WitnessHLC_Community
  catholicChurch := .catholicChurch
  separatedCommunity := .separatedCommunity
  marks :=
    { isOne := true
      isHoly := true
      isCatholic := true
      isApostolic := true }
  foundation :=
    { builtOnTwelveApostles := true
      petrinePrimacyAndSuccession := true
      collegeOfBishopsInCommunionWithPeter := true
      preservesApostolicDepositOfFaith := true
      mysticalBodyAnimatedByHolySpirit := true }
  hasFullnessOfMeans := fun c => c = .catholicChurch
  hasRealSanctifyingElements := fun c => c = .catholicChurch ∨ c = .separatedCommunity
  inVisiblePetrineCommunion := fun c => c = .catholicChurch
  catholicHasFullness := rfl
  catholicInPetrineCommunion := rfl
  fullnessImpliesElements := fun _ hc => Or.inl hc
  fullnessRequiresPetrineCommunion := fun _ hc => hc
  outsideElementsReal := Or.inr rfl
  outsideLacksVisiblePetrineCommunion := fun h => by cases h
  elementsDerivePowerFromFullness := true
  includesSinnersWhileRemainingHoly := true
  universalNotMereFederationOfLocals := true
  invincibleIgnoranceSalvationNotForeclosed := true

/-- Analogical predication system keeping Christ the Head separate from ministers and laity (`CCC 875`). -/
def witnessHLC_Analogical : AnalogicalPredicationSystem where
  Entity := WitnessHLC_Entity
  isCreator := fun e => e = .christHead
  isCreature := fun e => e = .bishopMinister ∨ e = .layFaithful
  analogicallyGood := fun e => e = .christHead ∨ e = .bishopMinister ∨ e = .layFaithful
  finiteSpatiotemporal := fun e => e = .bishopMinister ∨ e = .layFaithful
  creatorCreatureDisjoint := fun e h => by
    rcases h with ⟨hc, hcr⟩
    cases e <;> simp at hc hcr
  creatorNotFinite := fun e hc hfin => by
    cases e <;> simp at hc hfin
  creatureFiniteWhenGood := fun _ hcr _ => hcr
  maiorDissimilitudoHolds := fun g c hg hc => by
    cases g <;> simp at hg
    cases c <;> simp at hc <;> intro h <;> cases h

/-- Canonical eschatological framework grounding consecrated life's heavenly sign (`CCC 916, 933`). -/
def witnessHLC_Eschatology : EschatologicalJudgment where
  particularTiming := .particularAtDeath
  generalTiming := .generalFinalAtParousia
  particularPrecedesGeneral := true
  particularAppliesToImmortalSoulAtDeath := true
  generalIncludesBodilyResurrection := true
  generalRevealsCosmicMeaning := true
  bodilyResurrectionAllDead := true
  soulReunitedWithOwnBody := true
  newHeavensAndNewEarth := true
  purgatoryAssuredOfSalvation := true
  purgatoryDistinctFromHell := true
  hellIsRealPossibleState := true
  selfExclusionByUnrepentedMortalSin := true
  godPredestinesNoneToHell := true
  mechanicalUniversalismRejected := true

private def mkHLC_SacramentCfg (k : SacramentKind) (signLabel endLabel : String)
    (role : MinisterialRole) (emergency : Bool) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := role
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true }
      toDoWhatChurchDoes := true }
  recipient :=
    { isLivingHuman := true
      eligibleRecipient := true
      hasFaithOrEcclesialProxy := true
      freeOfMoralObstacle := true
      openToGrace := true }
  context := { isEmergencyNecessity := emergency, followsLiturgicalNorms := true }

def witnessHLC_BaptismCfg : SacramentalConfig :=
  mkHLC_SacramentCfg .baptism "water" "baptismalIncorporation" .priest false

def witnessHLC_HolyOrdersCfg : SacramentalConfig :=
  mkHLC_SacramentCfg .holyOrders "layingOnOfHands" "sacredOrdination" .bishop false

def witnessHLC_PenanceCfg : SacramentalConfig :=
  mkHLC_SacramentCfg .penance "contritionAndAbsolution" "sacramentalAbsolution" .priest false

def witnessHLC_EucharistCfg : SacramentalConfig :=
  mkHLC_SacramentCfg .eucharist "breadAndWine" "eucharisticSanctification" .bishop false

def witnessHLC_ConfirmationCfg : SacramentalConfig :=
  mkHLC_SacramentCfg .confirmation "chrism" "confirmationMissionGrace" .bishop false

def witnessHLC_MatrimonyCfg : SacramentalConfig :=
  mkHLC_SacramentCfg .matrimony "conjugalConsent" "marriageGrace" .layOrUnbaptized false

def witnessHLC_EmergencySupplyBaptismCfg : SacramentalConfig :=
  mkHLC_SacramentCfg .baptism "water" "emergencySupplyBaptism" .layOrUnbaptized true

def witnessHLC_FaithfulLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

def witnessHLC_ConsecratedGift : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

def witnessHLC_Freedom : HumanFreedom where
  hasReasonAndWill := true
  freeConsent := true
  cooperatingWithGrace := true
  coercedOrCompelled := false

def witnessHLC_LayConscience : ConscienceJudgment where
  attunedToObjectiveOrder := true
  invincibleIgnorance := false
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

private def witnessHLC_DisorderedConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := false
  culpableNegligence := true
  followsJudgmentInGoodFaith := false

private def mkHLC_GoodAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := witnessHLC_LayConscience
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkHLC_EvilAct (objLabel endLabel ctxLabel : String) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := false
  conscience := witnessHLC_DisorderedConscience
  object :=
    { objectLabel := objLabel
      conformsToTrueGood := false
      intrinsicallyEvil := true
      intrinsicallyDisordered := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := endLabel
              conformsToTrueGood := false
              orderedToUltimateEnd := false
              isIntrinsicallyEvil := true }
          secondaryEnds := []
          directedToEcclesialAct := false } }
  circumstances :=
    [ { kind := .consequence
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

def witnessCooperativeBuildingAct : MoralAct :=
  mkHLC_GoodAct "cooperateInBuildingChurch" "honorBaptismalEquality" "commonDignity"

def witnessHumbleServiceAct : MoralAct :=
  mkHLC_GoodAct "ministerialServiceInHumility" "serveBrethrenSalvation" "diaconalService"

def witnessDomineeringAmbitionAct : MoralAct :=
  mkHLC_EvilAct "domineeringSelfExaltation" "seekPersonalSupremacy" "abusedPastoralOffice"

def witnessUniversalSolicitudeAct : MoralAct :=
  mkHLC_GoodAct "universalEpiscopalSolicitude" "careForAllChurchesAndPoor" "apostolicCollege"

def witnessObedienceOfFaithAct : MoralAct :=
  mkHLC_GoodAct "adhereWithObedienceOfFaith" "receiveRevealedDogma" "definitiveMagisterium"

def witnessReligiousAssentAct : MoralAct :=
  mkHLC_GoodAct "adhereWithReligiousAssent" "heedOrdinaryTeaching" "nonDefinitiveDoctrine"

def witnessDoctrinalRejectionAct : MoralAct :=
  mkHLC_EvilAct "obstinateDoctrinalRejection" "rejectApostolicTeaching" "schismaticRefusal"

def witnessPastoralGoverningAct : MoralAct :=
  mkHLC_GoodAct "edifyingEpiscopalGovernance" "shepherdParticularChurch" "sacredPower"

def witnessTemporalOrderingAct : MoralAct :=
  mkHLC_GoodAct "orderTemporalOrderToGod" "glorifyCreatorInWorld" "laySecularVocation"

def witnessParentalEducationAct : MoralAct :=
  mkHLC_GoodAct "christianEducationOfChildren" "buildDomesticChurch" "conjugalMission"

def witnessReverentOpinionAct : MoralAct :=
  mkHLC_GoodAct "manifestOpinionWithReverence" "serveEcclesialCommonGood" "faithfulCounsel"

def witnessIrreverentFactionAct : MoralAct :=
  mkHLC_EvilAct "irreverentFactionalContempt" "divideEcclesialUnity" "disrespectfulFaction"

def witnessRoyalSelfMasteryAct : MoralAct :=
  mkHLC_GoodAct "royalSelfAbnegationMastery" "overcomeReignOfSin" "kinglyPriesthood"

def witnessPassionSlaveryAct : MoralAct :=
  mkHLC_EvilAct "capitulateToSinfulPassions" "serveDisorderedDesires" "abdicatedFreedom"

def witnessInstitutionalReformAct : MoralAct :=
  mkHLC_GoodAct "remedySinInducingStructures" "conformSocietyToJustice" "socialApostolate"

def witnessConscienceHarmonyAct : MoralAct :=
  mkHLC_GoodAct "harmonizeCivicAndChurchDuties" "honorDivineDominion" "uprightConscience"

def witnessCounselFidelityAct : MoralAct :=
  mkHLC_GoodAct "professAndKeepCounsels" "followChristClosely" "consecratedState"

def witnessSecularLeavenAct : MoralAct :=
  mkHLC_GoodAct "sanctifyWorldFromWithin" "leavenTemporalAffairs" "secularInstitute"

def witnessMissionaryObligationAct : MoralAct :=
  mkHLC_GoodAct "liveConsecratedMission" "serveUniversalChurch" "missionaryDuty"

def witnessCounselAbandonmentAct : MoralAct :=
  mkHLC_EvilAct "abandonConsecratedBonds" "forsakeTotalDedication" "brokenCommitment"

/-!
### 2. Constructive Instantiation of `CanonicalHierarchyLaityConsecratedModel` & `CanonicalHierarchyLaityConsecratedBody`
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=873 span=0..766 register=R2_SACRAMENTAL
@provenance ccc_id=880 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=923 span=0..496 register=R2_SACRAMENTAL
@provenance ccc_id=931 span=0..689 register=R3_DEONTIC
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
-/

/--
Constructive inhabited `CanonicalHierarchyLaityConsecratedModel` uniting all kernel
carriers, `20` deontic `MoralAct` profiles, `3` `HumanFreedom` profiles, all `11`
`R4_PASTORAL` anchors (`896..945`), `4` `TypologicalPrefiguration`s (`901, 917, 932, 933`),
and the `8` *In Brief* bridge targets (`934, 935, 937, 938, 940, 941, 942, 944`).
-/
def witnessHierarchyModel : CanonicalHierarchyLaityConsecratedModel where
  trinity := witnessHLC_Trinity
  ecclesial := witnessHLC_Ecclesial
  analogical := witnessHLC_Analogical
  eschatology := witnessHLC_Eschatology
  baptismCfg := witnessHLC_BaptismCfg
  holyOrdersCfg := witnessHLC_HolyOrdersCfg
  penanceCfg := witnessHLC_PenanceCfg
  eucharistCfg := witnessHLC_EucharistCfg
  confirmationCfg := witnessHLC_ConfirmationCfg
  matrimonyCfg := witnessHLC_MatrimonyCfg
  emergencySupplyBaptismCfg := witnessHLC_EmergencySupplyBaptismCfg
  faithfulLife := witnessHLC_FaithfulLife
  consecratedLifeGift := witnessHLC_ConsecratedGift
  servantFreedom := witnessHLC_Freedom
  royalFreedom := witnessHLC_Freedom
  consecratedFreedom := witnessHLC_Freedom
  layConscience := witnessHLC_LayConscience
  cooperativeBuildingAct := witnessCooperativeBuildingAct
  humbleServiceAct := witnessHumbleServiceAct
  domineeringAmbitionAct := witnessDomineeringAmbitionAct
  universalSolicitudeAct := witnessUniversalSolicitudeAct
  obedienceOfFaithAct := witnessObedienceOfFaithAct
  religiousAssentAct := witnessReligiousAssentAct
  doctrinalRejectionAct := witnessDoctrinalRejectionAct
  pastoralGoverningAct := witnessPastoralGoverningAct
  temporalOrderingAct := witnessTemporalOrderingAct
  parentalEducationAct := witnessParentalEducationAct
  reverentOpinionAct := witnessReverentOpinionAct
  irreverentFactionAct := witnessIrreverentFactionAct
  royalSelfMasteryAct := witnessRoyalSelfMasteryAct
  passionSlaveryAct := witnessPassionSlaveryAct
  institutionalReformAct := witnessInstitutionalReformAct
  conscienceHarmonyAct := witnessConscienceHarmonyAct
  counselFidelityAct := witnessCounselFidelityAct
  secularLeavenAct := witnessSecularLeavenAct
  missionaryObligationAct := witnessMissionaryObligationAct
  counselAbandonmentAct := witnessCounselAbandonmentAct
  christHeadEntity := .christHead
  bishopMinisterEntity := .bishopMinister
  layFaithfulEntity := .layFaithful
  divisionPresent := fun
    | .sacredMinisters => ChristifidelesDivision.sacredMinisters ≠ .layFaithful
    | .layFaithful => ChristifidelesDivision.layFaithful ≠ .sacredMinisters
  consecratedArisesFromDivision := fun
    | .sacredMinisters =>
        ChristifidelesDivision.sacredMinisters ≠ .layFaithful ∧
        witnessHLC_ConsecratedGift.isActive = true
    | .layFaithful =>
        ChristifidelesDivision.layFaithful ≠ .sacredMinisters ∧
        witnessHLC_ConsecratedGift.isActive = true
  faithfulSharesTriuneOffice := fun
    | .priestlyOffice => ChristTriuneOffice.priestlyOffice ≠ .kinglyOffice
    | .propheticOffice => ChristTriuneOffice.propheticOffice ≠ .kinglyOffice
    | .kinglyOffice => ChristTriuneOffice.kinglyOffice ≠ .priestlyOffice
  episcopalMunusEntrusted := fun
    | .teachingMunus => CanonicalEpiscopalMunus.teachingMunus ≠ .governingMunus
    | .sanctifyingMunus => CanonicalEpiscopalMunus.sanctifyingMunus ≠ .governingMunus
    | .governingMunus => CanonicalEpiscopalMunus.governingMunus ≠ .teachingMunus
  ordainedGradeActive := fun
    | .bishop => OrdainedGrade.bishop ≠ .deacon
    | .presbyter => OrdainedGrade.presbyter ≠ .deacon
    | .deacon => OrdainedGrade.deacon ≠ .bishop
  actsInPersonaChristiCapitis := fun
    | .bishop => OrdainedGrade.bishop ≠ .deacon
    | .presbyter => OrdainedGrade.presbyter ≠ .deacon
    | .deacon => False
  servesInDiaconiaLiturgyWordCharity := fun
    | .deacon => OrdainedGrade.deacon ≠ .bishop
    | _ => False
  requiredAssentFor := fun
    | .papalExCathedraDefinitive => .obedienceOfFaith
    | .conciliarCollegialDefinitive => .obedienceOfFaith
    | .ordinaryNonDefinitive => .religiousAssentOfMindAndWill
  laySharesTriuneOffice := fun
    | .priestlyOffice => ChristTriuneOffice.priestlyOffice ≠ .kinglyOffice
    | .propheticOffice => ChristTriuneOffice.propheticOffice ≠ .kinglyOffice
    | .kinglyOffice => ChristTriuneOffice.kinglyOffice ≠ .priestlyOffice
  laySupplyOfficePermittedInNecessity := fun
    | .ministryOfWord =>
        CanonicalLaySupplyOffice.ministryOfWord ≠ .distributeHolyCommunion
    | .presideLiturgicalPrayers =>
        CanonicalLaySupplyOffice.presideLiturgicalPrayers ≠ .distributeHolyCommunion
    | .conferBaptism =>
        CanonicalLaySupplyOffice.conferBaptism ≠ .distributeHolyCommunion
    | .distributeHolyCommunion =>
        CanonicalLaySupplyOffice.distributeHolyCommunion ≠ .ministryOfWord
  counselProfessed := fun
    | .chastityInCelibacy =>
        EvangelicalCounselKind.chastityInCelibacy ≠ .consecratedObedience
    | .evangelicalPoverty =>
        EvangelicalCounselKind.evangelicalPoverty ≠ .consecratedObedience
    | .consecratedObedience =>
        EvangelicalCounselKind.consecratedObedience ≠ .chastityInCelibacy
  formRecognized := fun
    | .eremiticLife =>
        ConsecratedFormKind.eremiticLife ≠ .societiesOfApostolicLife
    | .consecratedVirginsAndWidows =>
        ConsecratedFormKind.consecratedVirginsAndWidows ≠ .societiesOfApostolicLife
    | .religiousLife =>
        ConsecratedFormKind.religiousLife ≠ .societiesOfApostolicLife
    | .secularInstitutes =>
        ConsecratedFormKind.secularInstitutes ≠ .societiesOfApostolicLife
    | .societiesOfApostolicLife =>
        ConsecratedFormKind.societiesOfApostolicLife ≠ .eremiticLife
  entersHierarchicalStructure := fun _ => false
  belongsToChurchLifeAndHoliness := fun _ => true
  requiresPublicProfessionOfAllThreeCounsels := fun
    | .religiousLife => true
    | _ => false
  takesReligiousVows := fun
    | .religiousLife => true
    | _ => false
  pa896 := adjPastoralAnchor_896
  pa901 := adjPastoralAnchor_901
  pa905 := adjPastoralAnchor_905
  pa913 := adjPastoralAnchor_913
  pa917 := adjPastoralAnchor_917
  pa918 := adjPastoralAnchor_918
  pa921 := adjPastoralAnchor_921
  pa932 := adjPastoralAnchor_932
  pa933 := adjPastoralAnchor_933
  pa942 := adjPastoralAnchor_942
  pa945 := adjPastoralAnchor_945
  typo901 := adjTypoAnchor_901
  typo917 := adjTypoAnchor_917
  typo932 := adjTypoAnchor_932
  typo933 := adjTypoAnchor_933
  pastoralGenreCovered := fun
    | .baptismalTotalSurrenderToGod =>
        HierarchyPastoralGenre.baptismalTotalSurrenderToGod ≠
          .shepherdCompassionAndIgnatianUnity
    | .shepherdCompassionAndIgnatianUnity =>
        HierarchyPastoralGenre.shepherdCompassionAndIgnatianUnity ≠
          .baptismalTotalSurrenderToGod
    | .laySpiritualEucharisticOblation =>
        HierarchyPastoralGenre.laySpiritualEucharisticOblation ≠
          .baptismalTotalSurrenderToGod
    | .layEvangelizingWordAndExample =>
        HierarchyPastoralGenre.layEvangelizingWordAndExample ≠
          .baptismalTotalSurrenderToGod
    | .layWitnessAndInstrumentSummary =>
        HierarchyPastoralGenre.layWitnessAndInstrumentSummary ≠
          .baptismalTotalSurrenderToGod
    | .evangelicalTreeOfReligiousFamilies =>
        HierarchyPastoralGenre.evangelicalTreeOfReligiousFamilies ≠
          .baptismalTotalSurrenderToGod
    | .earlyHermitsAndApprovedFounders =>
        HierarchyPastoralGenre.earlyHermitsAndApprovedFounders ≠
          .baptismalTotalSurrenderToGod
    | .silentDesertCrucifiedIntimacy =>
        HierarchyPastoralGenre.silentDesertCrucifiedIntimacy ≠
          .baptismalTotalSurrenderToGod
    | .beatitudesKenoticSignInChurchSacrament =>
        HierarchyPastoralGenre.beatitudesKenoticSignInChurchSacrament ≠
          .baptismalTotalSurrenderToGod
    | .eschatologicalPreludeOfHeavenlyCity =>
        HierarchyPastoralGenre.eschatologicalPreludeOfHeavenlyCity ≠
          .baptismalTotalSurrenderToGod
    | .propheticWitnessInHumanCommunity =>
        HierarchyPastoralGenre.propheticWitnessInHumanCommunity ≠
          .baptismalTotalSurrenderToGod
  goodShepherdModelAndIgnatianUnity := adjPastoralAnchor_896.node.cccId = 896
  secularWorksMarriageHardshipsSpiritualSacrifice := adjPastoralAnchor_901.node.cccId = 901
  offeredInEucharistConsecratingWorld := witnessHLC_EucharistCfg.isValid = true
  evangelizationOrdinaryWorldWordAndLife := adjPastoralAnchor_905.node.cccId = 905
  spokenProclamationToUnbelieversAndFaithful := witnessHLC_Freedom.isAuthenticExercise = true
  everyPersonWitnessAndLivingInstrument := adjPastoralAnchor_913.node.cccId = 913
  counselSeedTreeMultipliesHolinessForBody := adjPastoralAnchor_917.node.cccId = 917
  earlyHermitsAndFoundersApprovedByChurch := adjPastoralAnchor_918.node.cccId = 918
  hermitSilencePreachesCrucifiedGlory := adjPastoralAnchor_921.node.cccId = 921
  consecratedKenoticSignAndBeatitudeSpiritForWorld := adjPastoralAnchor_932.node.cccId = 932
  publicOrSecretWitnessPreludesHeavenlyResurrection := adjPastoralAnchor_933.node.cccId = 933
  baptizedCalledToMissionByProperCondition := witnessHLC_BaptismCfg.isValid = true
  rebirthEstablishesEqualityOfDignityAndActivity :=
    witnessCooperativeBuildingAct.evaluateObjective = .morallyGood
  willedDiversityServesMissionUnity :=
    ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful
  laityOwnAssignmentInChurchAndWorld :=
    witnessTemporalOrderingAct.evaluateObjective = .morallyGood
  christSourceInstitutedChurchAndOfficesForSalvation := witnessHLC_HolyOrdersCfg.isValid = true
  sacredPowerDedicatedToBrethrenSalvation :=
    witnessHumbleServiceAct.evaluateObjective = .morallyGood
  noSelfProclamationSelfMandateOrSelfGrace := witnessHLC_HolyOrdersCfg.isLicit = true
  emissaryActsByChristsAuthorityNotMereMember :=
    WitnessHLC_Entity.christHead ≠ WitnessHLC_Entity.bishopMinister
  bishopsPriestsActInPersonaChristiCapitis := OrdainedGrade.bishop ≠ OrdainedGrade.deacon
  deaconsDiaconiaInCommunionWithBishopAndPresbyterate :=
    OrdainedGrade.deacon ≠ OrdainedGrade.presbyter
  wordAndGraceNotMinistersOwnGivenForOthers :=
    witnessHLC_Analogical.isCreator .christHead ∧
    witnessHLC_Analogical.isCreature .bishopMinister
  twelveChosenSentTogetherReflectingTriuneCommunion :=
    witnessHLC_Ecclesial.foundation.builtOnTwelveApostles = true
  bishopInCollegeAndPresbyterInPresbyterium :=
    witnessHLC_Ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  personalCallWitnessAndResponsibilityBeforeSender := witnessHLC_PenanceCfg.isValid = true
  ministrySynthesizesPersonalCharacterAndCollegialForm :=
    witnessUniversalSolicitudeAct.evaluateObjective = .morallyGood
  particularCareComplementsUniversalSolicitude :=
    witnessHLC_Ecclesial.universalNotMereFederationOfLocals = true
  twelvePermanentAssemblyParallelToRomanPontiffAndBishops :=
    witnessHLC_Ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  simonAloneRockKeysShepherdAndCollegeBindingLoosing :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true
  apostolicPastoralOfficeContinuedUnderPapalPrimacy :=
    witnessHLC_Ecclesial.marks.isApostolic = true
  popeVisibleUnitySourceOfBishopsAndAllFaithful :=
    witnessHLC_Ecclesial.catholicChurch ≠ witnessHLC_Ecclesial.separatedCommunity
  popeVicarOfChristUniversalPastorUnhinderedPower :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true
  collegeHasAuthorityOnlyWithPapalHead :=
    witnessHLC_Ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  collegeSupremeFullPowerRequiresPapalAgreement :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true
  ecumenicalCouncilRequiresPapalConfirmation :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true
  collegeExpressesVarietyUniversalityAndFlockUnity :=
    witnessHLC_Ecclesial.marks.isCatholic = true
  bishopVisibleUnityFoundationInParticularChurch :=
    witnessHLC_Ecclesial.marks.isOne = true
  bishopRulesOwnChurchAsPortionForWholeMysticalBody :=
    witnessHLC_Ecclesial.universalNotMereFederationOfLocals = true
  provincesPatriarchatesSynodsAndEpiscopalConferences :=
    witnessHLC_Ecclesial.isCanonical = true
  bishopsWithPriestsPreachGospelWithChristsAuthority :=
    witnessObedienceOfFaithAct.evaluateObjective = .morallyGood
  christTruthConfersInfallibilityShareAndSensusFidei :=
    witnessHLC_Ecclesial.foundation.preservesApostolicDepositOfFaith = true
  magisteriumLinkedToCovenantGuaranteesErrorFreeFaith :=
    witnessHLC_Ecclesial.foundation.preservesApostolicDepositOfFaith = true
  shepherdsEndowedWithInfallibilityCharismInFaithMorals :=
    witnessHLC_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  definitivePapalAndConciliarInfallibilityWithinRevelation :=
    witnessObedienceOfFaithAct.isIntegralGood = true
  infallibilityExtendsToDepositOfRevelation :=
    witnessHLC_Ecclesial.foundation.preservesApostolicDepositOfFaith = true
  ordinaryMagisteriumDivineAssistanceForRevelation :=
    witnessReligiousAssentAct.evaluateObjective = .morallyGood
  religiousAssentDistinctYetExtensionOfFaith :=
    MagisterialAssentKind.obedienceOfFaith ≠ MagisterialAssentKind.religiousAssentOfMindAndWill
  eucharistCenterOfParticularChurchSanctifyingSteward :=
    witnessHLC_EucharistCfg.isValid = true
  sanctifiesByPrayerWordSacramentsAndNonDomineeringExample :=
    witnessHLC_EucharistCfg.isFruitful = true
  bishopsVicarsLegatesOfChristGovernByCounselAndPower :=
    witnessPastoralGoverningAct.evaluateObjective = .morallyGood
  properOrdinaryImmediatePowerNotPapalVicars :=
    witnessHLC_Ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  papalUniversalAuthorityConfirmsAndDefendsBishops :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true
  episcopalPowerExercisedWithWholeChurchUnderPope :=
    witnessHLC_Ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  laityDistinctFromHolyOrdersAndApprovedReligiousState :=
    WitnessHLC_Entity.bishopMinister ≠ WitnessHLC_Entity.layFaithful
  laityOwnPartInChurchAndWorldMission :=
    witnessTemporalOrderingAct.isIntegralGood = true
  temporalOrderingAccordingToGodsWillAndCreatorGlory :=
    witnessTemporalOrderingAct.evaluateObjective = .morallyGood
  layInitiativePermeatesSocialPoliticalEconomicSpheres :=
    witnessInstitutionalReformAct.evaluateObjective = .morallyGood
  consciousnessOfBeingChurchUnderPopeAndBishops :=
    witnessHLC_Ecclesial.catholicChurch = .catholicChurch
  baptismConfirmationApostolateRightDutyAndUrgency :=
    witnessHLC_ConfirmationCfg.isValid = true
  conjugalChristianSpiritAndChildEducation :=
    witnessHLC_MatrimonyCfg.isLicit = true ∧
    witnessParentalEducationAct.evaluateObjective = .morallyGood
  permanentAdmissionToLectorAndAcolyteMinistries :=
    CanonicalLaySupplyOffice.ministryOfWord ≠ CanonicalLaySupplyOffice.conferBaptism
  propheticSensusFideiAndGraceOfWordForEveryBeliever :=
    witnessHLC_ConfirmationCfg.isFruitful = true
  catecheticalSacredSciencesAndMediaCollaboration :=
    witnessReverentOpinionAct.isIntegralGood = true
  manifestOpinionToPastorsAndFaithfulWithReverence :=
    witnessReverentOpinionAct.evaluateObjective = .morallyGood
  royalFreedomFromChristsObedienceOvercomesSinReign :=
    witnessRoyalSelfMasteryAct.evaluateObjective = .morallyGood
  remedySinInducingInstitutionsTowardJusticeAndVirtue :=
    witnessInstitutionalReformAct.evaluateObjective = .morallyGood
  charismBasedCooperationInEcclesialService := witnessHLC_FaithfulLife.isActive = true
  canonicalCooperationInCouncilsSynodsAndTribunals :=
    witnessConscienceHarmonyAct.isDeliberate = true
  distinguishAndHarmonizeEcclesialCivicDutiesUnderGod :=
    witnessConscienceHarmonyAct.evaluateObjective = .morallyGood
  universalCharityCallEntailsCounselObligationInPermanentState :=
    witnessCounselFidelityAct.evaluateObjective = .morallyGood
  closerFollowingTotalDedicationAndWorldToComeGlory :=
    witnessHLC_Eschatology.isCanonical = true
  bishopsDiscernGiftsApostolicSeeReservesNewApproval :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true
  eremiticSolitudeSilenceAssiduousPrayerAndPenance :=
    ConsecratedFormKind.eremiticLife ≠ ConsecratedFormKind.religiousLife
  virginsAndWidowsApprovedChastityForKingdom :=
    ConsecratedFormKind.consecratedVirginsAndWidows ≠ ConsecratedFormKind.religiousLife
  consecratioVirginumMysticalBetrothalSacredPersonSign :=
    adjNode923.cccId = 923
  orderOfVirginsPrayerServiceAndSupportAssociations :=
    ConsecratedFormKind.consecratedVirginsAndWidows ≠ ConsecratedFormKind.secularInstitutes
  religiousLifeCanonicalErectionLiturgicalCommonUnionSign :=
    ConsecratedFormKind.religiousLife ≠ ConsecratedFormKind.societiesOfApostolicLife
  religiousLifeGiftFromChurchBridalCharitySign := witnessHLC_ConsecratedGift.isActive = true
  allReligiousCollaborateWithDiocesanBishopAndMissions :=
    witnessMissionaryObligationAct.isIntegralGood = true
  secularInstitutesStriveInWorldForInnerSanctification :=
    ConsecratedFormKind.secularInstitutes ≠ ConsecratedFormKind.religiousLife
  secularInstitutesCommitBySacredBondsAsLeaven :=
    witnessSecularLeavenAct.evaluateObjective = .morallyGood
  apostolicSocietiesCommonPurposeAndConstitutionsWithoutVows :=
    ConsecratedFormKind.societiesOfApostolicLife ≠ ConsecratedFormKind.religiousLife
  totalSurrenderToGodLovedAboveAllAndChurchGood := witnessHLC_ConsecratedGift.isActive = true
  firstMissionLiveConsecrationAndSpecialMissionaryObligation :=
    witnessMissionaryObligationAct.evaluateObjective = .morallyGood
  cic207DivineInstitutionClericsInLaw :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    witnessHLC_HolyOrdersCfg.isValid = true
  missionToPlantChristsReign :=
    witnessHLC_HolyOrdersCfg.isValid = true ∧
    witnessObedienceOfFaithAct.evaluateObjective = .morallyGood
  cd2DivineInstitutionAndCareOfSouls :=
    witnessHLC_Ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    witnessPastoralGoverningAct.evaluateObjective = .morallyGood
  bishopsEstablishedByHolySpirit :=
    witnessHLC_Ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    witnessHLC_Ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  aa2LayApostolateLeavenInWorld :=
    witnessTemporalOrderingAct.evaluateObjective = .morallyGood ∧
    witnessHLC_ConfirmationCfg.isValid = true
  lg40UniversalCallToHolinessAllBaptized :=
    witnessHLC_BaptismCfg.isValid = true ∧
    witnessHLC_ConfirmationCfg.isValid = true ∧
    witnessParentalEducationAct.evaluateObjective = .morallyGood
  gs43PropheticWitnessAllCircumstancesHumanCommunity :=
    adjPastoralAnchor_905.node.cccId = 905 ∧
    witnessHLC_ConfirmationCfg.isFruitful = true
  publicProfessionTypificationOverAllConsecratedLife :=
    witnessHLC_Freedom.isAuthenticExercise = true ∧
    witnessCounselFidelityAct.evaluateObjective = .morallyGood

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=888 span=0..293 register=R2_SACRAMENTAL
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=897 span=0..469 register=R2_SACRAMENTAL
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=933 span=0..529 register=R4_PASTORAL
Constructive witness proving `CanonicalHierarchyLaityConsecratedBody witnessHierarchyModel`
is inhabited with zero `sorry`s and zero custom axioms.
-/
theorem witnessHierarchyBody : CanonicalHierarchyLaityConsecratedBody witnessHierarchyModel where
  hierarchyDoctrine :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun o => by cases o <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl,
     (fun d => by cases d <;> intro h <;> cases h),
     (fun d => by
       cases d
       · exact ⟨(by intro h; cases h), rfl⟩
       · exact ⟨(by intro h; cases h), rfl⟩),
     (fun m => by cases m <;> intro h <;> cases h),
     (by intro h; cases h), rfl, rfl, rfl, rfl, (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun g => by cases g <;> intro h <;> cases h),
     (by intro h; cases h), (by intro h; cases h), id, (by intro h; cases h),
     rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, (by intro h; cases h),
     ⟨rfl, Or.inl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl⟩
  magisteriumDoctrine :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  laityDoctrine :=
    ⟨(by intro h; cases h),
     (fun o => by cases o <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, rfl, rfl, rfl,
     (by intro h; cases h),
     (fun s => by cases s <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  consecratedDoctrine :=
    ⟨(fun _ => ⟨rfl, rfl⟩),
     rfl,
     (fun k => by cases k <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), rfl, (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, (by intro h; cases h),
     (by intro h; cases h), rfl, rfl, (by intro h; cases h),
     rfl, rfl, (by intro h; cases h), rfl, (by intro h; cases h),
     rfl, rfl, rfl, rfl, (by intro h; cases h), rfl, (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun g => by cases g <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
### 3. Concrete Instantiation of `IP-1540 .. IP-1547` & `HierarchyLaityConsecratedInBriefPredicates` (`CCC 934..945`)
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
-/

/-- Concrete witness for `IP-1540` (`IP1540_CIC207DivineInstitutionAndClericsInLawBridge`). -/
theorem witnessIP1540 : IP1540_CIC207DivineInstitutionAndClericsInLawBridge
    witnessHierarchyModel.ecclesial
    (witnessHierarchyModel.divisionPresent .sacredMinisters ∧
     witnessHierarchyModel.divisionPresent .layFaithful)
    witnessHierarchyModel.christSourceInstitutedChurchAndOfficesForSalvation
    witnessHierarchyModel.cic207DivineInstitutionClericsInLaw where
  divisionAndOfficesToCIC207Clerics := fun hPet _ hChr => ⟨hPet, hChr⟩

/-- Concrete witness for `IP-1541` (`IP1541_MissionIncreasesPeopleOfGodToPlantReignBridge`). -/
theorem witnessIP1541 : IP1541_MissionIncreasesPeopleOfGodToPlantReignBridge
    witnessHierarchyModel.holyOrdersCfg
    witnessHierarchyModel.bishopsWithPriestsPreachGospelWithChristsAuthority
    witnessHierarchyModel.christSourceInstitutedChurchAndOfficesForSalvation
    witnessHierarchyModel.missionToPlantChristsReign where
  apostolicMissionToPlantingReign := fun _ _ hPr hOff => ⟨hOff, hPr⟩

/-- Concrete witness for `IP-1542` (`IP1542_CD2DivineInstitutionAndCareOfSoulsBridge`). -/
theorem witnessIP1542 : IP1542_CD2DivineInstitutionAndCareOfSoulsBridge
    witnessHierarchyModel.ecclesial
    (witnessHierarchyModel.popeVicarOfChristUniversalPastorUnhinderedPower ∧
     witnessHierarchyModel.properOrdinaryImmediatePowerNotPapalVicars ∧
     witnessHierarchyModel.papalUniversalAuthorityConfirmsAndDefendsBishops)
    witnessHierarchyModel.cd2DivineInstitutionAndCareOfSouls where
  universalAuthorityToCD2CareOfSouls := fun hPet _ => ⟨hPet, rfl⟩

/-- Concrete witness for `IP-1543` (`IP1543_BishopsEstablishedByHolySpiritBridge`). -/
theorem witnessIP1543 : IP1543_BishopsEstablishedByHolySpiritBridge
    witnessHierarchyModel.ecclesial
    witnessHierarchyModel.bishopVisibleUnityFoundationInParticularChurch
    witnessHierarchyModel.bishopsEstablishedByHolySpirit where
  episcopalSuccessionToSpiritEstablishment := fun hCol _ => ⟨hCol, rfl⟩

/-- Concrete witness for `IP-1544` (`IP1544_AA2LayStateChristianVigorLeavenBridge`). -/
theorem witnessIP1544 : IP1544_AA2LayStateChristianVigorLeavenBridge
    witnessHierarchyModel.temporalOrderingAct
    witnessHierarchyModel.confirmationCfg
    witnessHierarchyModel.layInitiativePermeatesSocialPoliticalEconomicSpheres
    witnessHierarchyModel.aa2LayApostolateLeavenInWorld where
  laySecularVocationToAA2Leaven := fun hTemp hConf _ => ⟨hTemp, hConf⟩

/-- Concrete witness for `IP-1545` (`IP1545_UniversalBaptismalHolinessCallBridge`). -/
theorem witnessIP1545 : IP1545_UniversalBaptismalHolinessCallBridge
    witnessHierarchyModel.baptismCfg
    witnessHierarchyModel.confirmationCfg
    witnessHierarchyModel.parentalEducationAct
    (witnessHierarchyModel.laySharesTriuneOffice .priestlyOffice ∧
     witnessHierarchyModel.secularWorksMarriageHardshipsSpiritualSacrifice)
    witnessHierarchyModel.lg40UniversalCallToHolinessAllBaptized where
  layPriesthoodToUniversalHolinessCall := fun hBap hConf hPar _ => ⟨hBap, hConf, hPar⟩

/-- Concrete witness for `IP-1546` (`IP1546_GS43UniversalPropheticWitnessBridge`). -/
theorem witnessIP1546 : IP1546_GS43UniversalPropheticWitnessBridge
    (witnessHierarchyModel.laySharesTriuneOffice .propheticOffice ∧
     witnessHierarchyModel.propheticSensusFideiAndGraceOfWordForEveryBeliever)
    witnessHierarchyModel.evangelizationOrdinaryWorldWordAndLife
    witnessHierarchyModel.gs43PropheticWitnessAllCircumstancesHumanCommunity where
  ordinaryPropheticWitnessToGS43UniversalScope := fun hProph hEvang => ⟨hEvang, hProph.2⟩

/-- Concrete witness for `IP-1547` (`IP1547_PublicProfessionTypificationBridge`). -/
theorem witnessIP1547 : IP1547_PublicProfessionTypificationBridge
    witnessHierarchyModel.consecratedFreedom
    witnessHierarchyModel.counselFidelityAct
    (∀ k : EvangelicalCounselKind, witnessHierarchyModel.counselProfessed k)
    witnessHierarchyModel.publicProfessionTypificationOverAllConsecratedLife where
  permanentCounselStateToPublicTypification := fun hFree hFid _ => ⟨hFree, hFid⟩

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Constructive instantiation of `HierarchyLaityConsecratedInBriefPredicates witnessHierarchyModel`
via `body_entails_hierarchyLaityConsecrated_inBrief` consuming `witnessHierarchyBody` and
`witnessIP1540 .. witnessIP1547`.
-/
theorem witnessHierarchyInBrief : HierarchyLaityConsecratedInBriefPredicates witnessHierarchyModel :=
  body_entails_hierarchyLaityConsecrated_inBrief
    witnessHierarchyModel
    witnessHierarchyBody
    witnessIP1540
    witnessIP1541
    witnessIP1542
    witnessIP1543
    witnessIP1544
    witnessIP1545
    witnessIP1546
    witnessIP1547

/--
@provenance ccc_id=871 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=891 span=0..757 register=R1_ONTOLOGY
@provenance ccc_id=896 span=0..655 register=R4_PASTORAL
@provenance ccc_id=903 span=0..468 register=R2_SACRAMENTAL
@provenance ccc_id=914 span=0..198 register=R2_SACRAMENTAL
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Verified application of all adjudicated cross-register guardrails, all `11` `R4_PASTORAL`
anchors (`896..945`), zero-bridge entailments (`936, 939, 943, 945`), and bidirectional
`BlindA ↔ Canonical` equivalence (`toBlindADoctrine`, `canonical_inBrief_iff_blindA`, and
`blindA_withAuditCoherence_implies_canonicalBody`) on `witnessHierarchyModel`.
-/
theorem witness_hierarchy_guardrails_pastoral_and_blindA_hold (g : Bool) :
    ((({ witnessHierarchyModel.holyOrdersCfg with
         minister := { witnessHierarchyModel.holyOrdersCfg.minister with isInStateOfGrace := g } }).isValid = true ∧
      witnessHierarchyModel.christHeadEntity ≠ witnessHierarchyModel.bishopMinisterEntity ∧
      witnessHierarchyModel.actsInPersonaChristiCapitis .bishop ∧
      ¬ witnessHierarchyModel.actsInPersonaChristiCapitis .deacon ∧
      witnessHierarchyModel.domineeringAmbitionAct.evaluateObjective = .morallyEvil) ∧
     (witnessHierarchyModel.ecclesial.catholicChurch ≠ witnessHierarchyModel.ecclesial.separatedCommunity ∧
      witnessHierarchyModel.requiredAssentFor .papalExCathedraDefinitive ≠
        witnessHierarchyModel.requiredAssentFor .ordinaryNonDefinitive ∧
      witnessHierarchyModel.doctrinalRejectionAct.evaluateObjective = .morallyEvil) ∧
     (witnessHierarchyModel.emergencySupplyBaptismCfg.isValid = true ∧
      witnessHierarchyModel.layConscience.isInculpablyErroneous = false ∧
      witnessHierarchyModel.passionSlaveryAct.evaluateObjective = .morallyEvil) ∧
     ((∀ f : ConsecratedFormKind,
        witnessHierarchyModel.entersHierarchicalStructure f = false ∧
        witnessHierarchyModel.belongsToChurchLifeAndHoliness f = true) ∧
      witnessHierarchyModel.takesReligiousVows .religiousLife = true ∧
      witnessHierarchyModel.takesReligiousVows .secularInstitutes = false ∧
      witnessHierarchyModel.takesReligiousVows .societiesOfApostolicLife = false)) ∧
    (adjPastoralAnchors.length = 11 ∧
     adjPastoralAnchors.map (fun pa => pa.node.cccId) =
       [896, 901, 905, 913, 917, 918, 921, 932, 933, 942, 945] ∧
     adjHierarchyLaityNodes.length = 75) ∧
    (InBrief936 witnessHierarchyModel ∧
     InBrief939 witnessHierarchyModel ∧
     InBrief943 witnessHierarchyModel ∧
     InBrief945 witnessHierarchyModel) ∧
    ((InBrief934 witnessHierarchyModel ↔
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief934
          (toBlindADoctrine witnessHierarchyModel witnessHierarchyBody)) ∧
     (InBrief935 witnessHierarchyModel ↔
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief935
          (toBlindADoctrine witnessHierarchyModel witnessHierarchyBody)) ∧
     (InBrief944 witnessHierarchyModel ↔
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief944
          (toBlindADoctrine witnessHierarchyModel witnessHierarchyBody))) := by
  have hsac := adjudicated_hierarchy_sacramental_and_petrine_coherence
    witnessHierarchyModel witnessHierarchyBody g
  have hmag := adjudicated_magisterium_assent_and_ecclesial_coherence
    witnessHierarchyModel witnessHierarchyBody
  have hlay := adjudicated_laity_emergency_supply_and_deontic_coherence
    witnessHierarchyModel witnessHierarchyBody
  have hcon := adjudicated_consecrated_life_taxonomy_and_deontic_coherence
    witnessHierarchyModel witnessHierarchyBody
  have hpast := adjudicated_hierarchy_pastoral_anchors_verified
  have hb28 := adjudicated_inBriefBlock_B28_aligned
  have hiff := canonical_inBrief_iff_blindA
    witnessHierarchyModel witnessHierarchyBody witnessIP1541
  exact
    ⟨⟨⟨hsac.1.2.1, hsac.2.2.1.1, hsac.2.2.2.1.2.2.2.1, hsac.2.2.2.1.2.2.2.2.2.1,
       hsac.2.2.2.2.1.1⟩,
      ⟨hmag.1.1, hmag.2.1.2.2.1, hmag.2.2.2.2.1⟩,
      ⟨hlay.1.2.2.2.2.2.1, hlay.2.1.2.2.2.2.2.2, hlay.2.2.2⟩,
      ⟨hcon.1, hcon.2.2.1.1, hcon.2.2.1.2.1, hcon.2.2.1.2.2.1⟩⟩,
     ⟨hpast.1, hpast.2.1, hb28.2.2.2.2.2.1⟩,
     ⟨body_directly_entails_inBrief936 witnessHierarchyModel witnessHierarchyBody,
      body_directly_entails_inBrief939 witnessHierarchyModel witnessHierarchyBody,
      body_directly_entails_inBrief943 witnessHierarchyModel witnessHierarchyBody,
      body_directly_entails_inBrief945 witnessHierarchyModel witnessHierarchyBody⟩,
     ⟨hiff.1, hiff.2.1, hiff.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=872 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=912 span=0..412 register=R3_DEONTIC
@provenance ccc_id=928 span=0..215 register=R2_SACRAMENTAL
Roundtrip verification of `blindA_withAuditCoherence_implies_canonicalBody`: lifting
`toBlindADoctrine witnessHierarchyModel witnessHierarchyBody` back through `blindAToCanonical`
constructs an inhabited `CanonicalHierarchyLaityConsecratedBody`.
-/
theorem witness_blindA_roundtrip_lifts_to_canonicalBody :
    CanonicalHierarchyLaityConsecratedBody
      (blindAToCanonical (toBlindADoctrine witnessHierarchyModel witnessHierarchyBody)) :=
  blindA_withAuditCoherence_implies_canonicalBody
    (toBlindADoctrine witnessHierarchyModel witnessHierarchyBody)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl⟩
    rfl
    ⟨rfl, rfl, rfl, rfl⟩

/-!
### 4. Positive Non-Triviality Witness Theorems (`WIT-1540 .. WIT-1542`, reserved `WIT-1540..1559`)
-/

/--
Constructive non-triviality witness proving multi-element separation across Trinitarian
hypostases, analogical Head/minister/laity entities, ecclesial communities, canonical
faithful divisions, ordained grades, Magisterial assent modes, consecrated life forms,
sacramental configurations, deontic act evaluations, and agent consciences (`CCC 873..930`).
@non_trivial_witness id=WIT-1540 ccc_id=875 span=0..1181 register=R2_SACRAMENTAL
-/
theorem witnessHierarchy_distinct_carriers_orders_and_assents :
    witnessHierarchyModel.trinity.father ≠ witnessHierarchyModel.trinity.son ∧
    witnessHierarchyModel.trinity.son ≠ witnessHierarchyModel.trinity.holySpirit ∧
    witnessHierarchyModel.christHeadEntity ≠ witnessHierarchyModel.bishopMinisterEntity ∧
    witnessHierarchyModel.bishopMinisterEntity ≠ witnessHierarchyModel.layFaithfulEntity ∧
    witnessHierarchyModel.ecclesial.catholicChurch ≠ witnessHierarchyModel.ecclesial.separatedCommunity ∧
    ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful ∧
    OrdainedGrade.bishop ≠ OrdainedGrade.presbyter ∧
    OrdainedGrade.presbyter ≠ OrdainedGrade.deacon ∧
    MagisterialAssentKind.obedienceOfFaith ≠ MagisterialAssentKind.religiousAssentOfMindAndWill ∧
    witnessHierarchyModel.requiredAssentFor .papalExCathedraDefinitive ≠
      witnessHierarchyModel.requiredAssentFor .ordinaryNonDefinitive ∧
    ConsecratedFormKind.religiousLife ≠ ConsecratedFormKind.secularInstitutes ∧
    ConsecratedFormKind.secularInstitutes ≠ ConsecratedFormKind.societiesOfApostolicLife ∧
    witnessHierarchyModel.baptismCfg ≠ witnessHierarchyModel.holyOrdersCfg ∧
    witnessHierarchyModel.temporalOrderingAct.evaluateObjective ≠
      witnessHierarchyModel.domineeringAmbitionAct.evaluateObjective ∧
    witnessHierarchyModel.layConscience ≠ witnessHierarchyModel.domineeringAmbitionAct.conscience := by
  refine ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hs : SacramentKind.baptism = SacramentKind.holyOrders :=
      congrArg SacramentalConfig.sacrament h
    cases hs
  · intro h; cases h
  · intro h
    have hatt : witnessHLC_LayConscience.attunedToObjectiveOrder =
        witnessHLC_DisorderedConscience.attunedToObjectiveOrder :=
      congrArg ConscienceJudgment.attunedToObjectiveOrder h
    cases hatt

/--
Joint satisfiability and domain cardinality witness (`|DivineHypostasis| >= 2`,
`|Community| >= 2`, `|Entity| >= 2`, distinct `MoralAct` species, `adjHierarchyLaityNodes.length ≥ 2`,
`adjPastoralAnchors.length ≥ 2`) proving `CanonicalHierarchyLaityConsecratedBody` and
`HierarchyLaityConsecratedInBriefPredicates` hold simultaneously.
@non_trivial_witness id=WIT-1541 ccc_id=871 span=0..421 register=R2_SACRAMENTAL
-/
theorem witnessHierarchy_joint_satisfiability_nontrivial :
    ∃ (h1 h2 : witnessHierarchyModel.trinity.DivineHypostasis)
      (c1 c2 : witnessHierarchyModel.ecclesial.Community)
      (e1 e2 : witnessHierarchyModel.analogical.Entity)
      (a1 a2 : MoralAct),
      h1 ≠ h2 ∧ c1 ≠ c2 ∧ e1 ≠ e2 ∧ a1 ≠ a2 ∧
      a1.evaluateObjective = .morallyGood ∧
      a2.evaluateObjective = .morallyEvil ∧
      adjHierarchyLaityNodes.length ≥ 2 ∧
      adjPastoralAnchors.length ≥ 2 ∧
      CanonicalHierarchyLaityConsecratedBody witnessHierarchyModel ∧
      HierarchyLaityConsecratedInBriefPredicates witnessHierarchyModel := by
  refine ⟨.father, .son, .catholicChurch, .separatedCommunity,
    .christHead, .bishopMinister,
    witnessTemporalOrderingAct, witnessDoctrinalRejectionAct,
    canonicalHypostasis_distinct.1, ?_, ?_, ?_, rfl, rfl, ?_, ?_,
    witnessHierarchyBody, witnessHierarchyInBrief⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    have hev : witnessTemporalOrderingAct.evaluateObjective =
        witnessDoctrinalRejectionAct.evaluateObjective :=
      congrArg MoralAct.evaluateObjective h
    cases hev
  · rw [adjudicated_inBriefBlock_B28_aligned.2.2.2.2.2.1]
    exact Nat.le_of_ble_eq_true rfl
  · rw [adjudicated_hierarchy_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl

/--
Pastoral anchor and consecrated/lay taxonomy non-collapse witness verifying pairwise distinct
IDs across all `11` `R4_PASTORAL` anchors (`896..945`), strict list length
(`adjPastoralAnchors.length ≥ 2`), distinct pastoral genres, distinct episcopal munera and
lay supply offices, and distinct deontic evaluations on consecrated fidelity vs. abandonment.
@non_trivial_witness id=WIT-1542 ccc_id=896 span=0..655 register=R4_PASTORAL
-/
theorem witnessHierarchy_pastoral_anchors_and_taxonomy_distinct :
    witnessHierarchyModel.pa896.node.cccId ≠ witnessHierarchyModel.pa901.node.cccId ∧
    witnessHierarchyModel.pa901.node.cccId ≠ witnessHierarchyModel.pa905.node.cccId ∧
    witnessHierarchyModel.pa905.node.cccId ≠ witnessHierarchyModel.pa913.node.cccId ∧
    witnessHierarchyModel.pa913.node.cccId ≠ witnessHierarchyModel.pa917.node.cccId ∧
    witnessHierarchyModel.pa917.node.cccId ≠ witnessHierarchyModel.pa918.node.cccId ∧
    witnessHierarchyModel.pa918.node.cccId ≠ witnessHierarchyModel.pa921.node.cccId ∧
    witnessHierarchyModel.pa921.node.cccId ≠ witnessHierarchyModel.pa932.node.cccId ∧
    witnessHierarchyModel.pa932.node.cccId ≠ witnessHierarchyModel.pa933.node.cccId ∧
    witnessHierarchyModel.pa933.node.cccId ≠ witnessHierarchyModel.pa942.node.cccId ∧
    witnessHierarchyModel.pa942.node.cccId ≠ witnessHierarchyModel.pa945.node.cccId ∧
    adjPastoralAnchors.length ≥ 2 ∧
    HierarchyPastoralGenre.shepherdCompassionAndIgnatianUnity ≠
      HierarchyPastoralGenre.baptismalTotalSurrenderToGod ∧
    CanonicalEpiscopalMunus.teachingMunus ≠ CanonicalEpiscopalMunus.sanctifyingMunus ∧
    CanonicalLaySupplyOffice.ministryOfWord ≠ CanonicalLaySupplyOffice.conferBaptism ∧
    witnessHierarchyModel.counselFidelityAct.evaluateObjective ≠
      witnessHierarchyModel.counselAbandonmentAct.evaluateObjective := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adjudicated_hierarchy_pastoral_anchors_verified.1]
    exact Nat.le_of_ble_eq_true rfl
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-!
### 5. Unbridged & Boundary *In Brief* Countermodels (`IP-1540 .. IP-1547` Withheld)
Prove `CanonicalHierarchyLaityConsecratedBody`, pure zero-bridge `InBrief936, 939, 943, 945`,
and all eight direct Body cores (`934_core, 935_core, 937_core, 938_core, 940_core, 941_core,
942_core, 944_core`) hold while bridged *In Brief* propositions (`934, 935, 937, 938, 940, 941,
942, 944`) and `HierarchyLaityConsecratedInBriefPredicates` fail when `IP-1540 .. IP-1547`
targets are `False`.
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=943 span=0..177 register=R3_DEONTIC
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
-/

/-- Partial unbridged countermodel withholding solely `IP-1541` (`CCC 935` reign-planting target). -/
def countermodelHLC_Unbridged935 : CanonicalHierarchyLaityConsecratedModel :=
  { witnessHierarchyModel with
    missionToPlantChristsReign := False }

/--
`countermodelHLC_Unbridged935` satisfies `CanonicalHierarchyLaityConsecratedBody`, direct
`InBrief936, 939, 943, 945`, and bridged `InBrief934, 937, 938, 940, 941, 942, 944`, while
falsifying `InBrief935` and `HierarchyLaityConsecratedInBriefPredicates`.
-/
theorem countermodel_hierarchy_935_isolated :
    CanonicalHierarchyLaityConsecratedBody countermodelHLC_Unbridged935 ∧
    InBrief934 countermodelHLC_Unbridged935 ∧
    InBrief936 countermodelHLC_Unbridged935 ∧
    InBrief939 countermodelHLC_Unbridged935 ∧
    InBrief943 countermodelHLC_Unbridged935 ∧
    InBrief945 countermodelHLC_Unbridged935 ∧
    ¬ InBrief935 countermodelHLC_Unbridged935 ∧
    ¬ HierarchyLaityConsecratedInBriefPredicates countermodelHLC_Unbridged935 := by
  have hb : CanonicalHierarchyLaityConsecratedBody countermodelHLC_Unbridged935 :=
    { witnessHierarchyBody with }
  refine ⟨hb,
    body_entails_inBrief934 countermodelHLC_Unbridged935 hb witnessIP1540,
    body_directly_entails_inBrief936 countermodelHLC_Unbridged935 hb,
    body_directly_entails_inBrief939 countermodelHLC_Unbridged935 hb,
    body_directly_entails_inBrief943 countermodelHLC_Unbridged935 hb,
    body_directly_entails_inBrief945 countermodelHLC_Unbridged935 hb,
    ?_, ?_⟩
  · intro h935; exact h935.2.2.2.2.2.2
  · intro hbun; exact hbun.ib935.2.2.2.2.2.2

/--
Boundary theorem: lifting `toBlindADoctrine witnessHierarchyModel witnessHierarchyBody` back
via `blindAToCanonical` yields a valid `CanonicalHierarchyLaityConsecratedBody` where
`BlindA.InBrief935` holds yet `Canonical` `InBrief935` fails without `IP-1541`.
-/
theorem boundary_blindA_lift_separates_inBrief935_reign_target :
    let B := toBlindADoctrine witnessHierarchyModel witnessHierarchyBody
    let L := blindAToCanonical B
    CanonicalHierarchyLaityConsecratedBody L ∧
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.InBrief935 B ∧
    ¬ InBrief935 L := by
  intro B L
  refine ⟨witness_blindA_roundtrip_lifts_to_canonicalBody,
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.body_directly_entails_inBrief935 B,
    ?_⟩
  intro h935
  exact h935.2.2.2.2.2.2

/-- Master unbridged countermodel setting all `8` bridge targets (`IP-1540 .. IP-1547`) to `False`. -/
def countermodelHLC_UnbridgedAll : CanonicalHierarchyLaityConsecratedModel :=
  { witnessHierarchyModel with
    cic207DivineInstitutionClericsInLaw := False
    missionToPlantChristsReign := False
    cd2DivineInstitutionAndCareOfSouls := False
    bishopsEstablishedByHolySpirit := False
    aa2LayApostolateLeavenInWorld := False
    lg40UniversalCallToHolinessAllBaptized := False
    gs43PropheticWitnessAllCircumstancesHumanCommunity := False
    publicProfessionTypificationOverAllConsecratedLife := False }

/-- `countermodelHLC_UnbridgedAll` still satisfies every Body law in `CanonicalHierarchyLaityConsecratedBody`. -/
theorem countermodelHLC_UnbridgedAll_satisfies_body :
    CanonicalHierarchyLaityConsecratedBody countermodelHLC_UnbridgedAll :=
  { witnessHierarchyBody with }

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=936 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
@provenance ccc_id=939 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
@provenance ccc_id=943 span=0..177 register=R3_DEONTIC
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
@provenance ccc_id=945 span=0..208 register=R4_PASTORAL
Complete anti-smoothing separation: `countermodelHLC_UnbridgedAll` satisfies
`CanonicalHierarchyLaityConsecratedBody`, direct zero-bridge `InBrief936, 939, 943, 945`,
and all `8` direct Body cores (`934_core, 935_core, 937_core, 938_core, 940_core,
941_core, 942_core, 944_core`), while falsifying bridged `InBrief934, 935, 937, 938,
940, 941, 942, 944` and `HierarchyLaityConsecratedInBriefPredicates`.
-/
theorem countermodel_hierarchy_unbridged_inBrief_separation :
    CanonicalHierarchyLaityConsecratedBody countermodelHLC_UnbridgedAll ∧
    (InBrief936 countermodelHLC_UnbridgedAll ∧
     InBrief939 countermodelHLC_UnbridgedAll ∧
     InBrief943 countermodelHLC_UnbridgedAll ∧
     InBrief945 countermodelHLC_UnbridgedAll) ∧
    ((countermodelHLC_UnbridgedAll.divisionPresent .sacredMinisters ∧
      countermodelHLC_UnbridgedAll.divisionPresent .layFaithful ∧
      ChristifidelesDivision.sacredMinisters ≠ ChristifidelesDivision.layFaithful ∧
      (∀ d : ChristifidelesDivision, countermodelHLC_UnbridgedAll.consecratedArisesFromDivision d) ∧
      (∀ k : EvangelicalCounselKind, countermodelHLC_UnbridgedAll.counselProfessed k)) ∧
     (countermodelHLC_UnbridgedAll.christSourceInstitutedChurchAndOfficesForSalvation ∧
      countermodelHLC_UnbridgedAll.emissaryActsByChristsAuthorityNotMereMember ∧
      countermodelHLC_UnbridgedAll.holyOrdersCfg.sacrament = .holyOrders ∧
      countermodelHLC_UnbridgedAll.holyOrdersCfg.isValid = true ∧
      countermodelHLC_UnbridgedAll.penanceCfg.isValid = true ∧
      countermodelHLC_UnbridgedAll.bishopsWithPriestsPreachGospelWithChristsAuthority) ∧
     (countermodelHLC_UnbridgedAll.popeVicarOfChristUniversalPastorUnhinderedPower ∧
      countermodelHLC_UnbridgedAll.properOrdinaryImmediatePowerNotPapalVicars ∧
      countermodelHLC_UnbridgedAll.papalUniversalAuthorityConfirmsAndDefendsBishops) ∧
     (countermodelHLC_UnbridgedAll.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
      countermodelHLC_UnbridgedAll.bishopVisibleUnityFoundationInParticularChurch) ∧
     (countermodelHLC_UnbridgedAll.temporalOrderingAct.evaluateObjective = .morallyGood ∧
      countermodelHLC_UnbridgedAll.layInitiativePermeatesSocialPoliticalEconomicSpheres ∧
      countermodelHLC_UnbridgedAll.confirmationCfg.isValid = true) ∧
     (countermodelHLC_UnbridgedAll.laySharesTriuneOffice .priestlyOffice ∧
      countermodelHLC_UnbridgedAll.baptismCfg.isValid = true ∧
      countermodelHLC_UnbridgedAll.confirmationCfg.isValid = true ∧
      countermodelHLC_UnbridgedAll.secularWorksMarriageHardshipsSpiritualSacrifice ∧
      countermodelHLC_UnbridgedAll.parentalEducationAct.evaluateObjective = .morallyGood) ∧
     (countermodelHLC_UnbridgedAll.pa942.node.cccId = 942 ∧
      countermodelHLC_UnbridgedAll.laySharesTriuneOffice .propheticOffice ∧
      countermodelHLC_UnbridgedAll.propheticSensusFideiAndGraceOfWordForEveryBeliever ∧
      countermodelHLC_UnbridgedAll.evangelizationOrdinaryWorldWordAndLife) ∧
     ((∀ k : EvangelicalCounselKind, countermodelHLC_UnbridgedAll.counselProfessed k) ∧
      countermodelHLC_UnbridgedAll.counselFidelityAct.evaluateObjective = .morallyGood)) ∧
    (¬ InBrief934 countermodelHLC_UnbridgedAll ∧
     ¬ InBrief935 countermodelHLC_UnbridgedAll ∧
     ¬ InBrief937 countermodelHLC_UnbridgedAll ∧
     ¬ InBrief938 countermodelHLC_UnbridgedAll ∧
     ¬ InBrief940 countermodelHLC_UnbridgedAll ∧
     ¬ InBrief941 countermodelHLC_UnbridgedAll ∧
     ¬ InBrief942 countermodelHLC_UnbridgedAll ∧
     ¬ InBrief944 countermodelHLC_UnbridgedAll ∧
     ¬ HierarchyLaityConsecratedInBriefPredicates countermodelHLC_UnbridgedAll) := by
  have hb := countermodelHLC_UnbridgedAll_satisfies_body
  refine ⟨hb,
    ⟨body_directly_entails_inBrief936 countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief939 countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief943 countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief945 countermodelHLC_UnbridgedAll hb⟩,
    ⟨body_directly_entails_inBrief934_core countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief935_core countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief937_core countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief938_core countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief940_core countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief941_core countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief942_core countermodelHLC_UnbridgedAll hb,
     body_directly_entails_inBrief944_core countermodelHLC_UnbridgedAll hb⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h934; exact h934.2.2.2.2.2
  · intro h935; exact h935.2.2.2.2.2.2
  · intro h937; exact h937.2.2.2
  · intro h938; exact h938.2.2
  · intro h940; exact h940.2.2.2
  · intro h941; exact h941.2.2.2.2.2
  · intro h942; exact h942.2.2.2.2
  · intro h944; exact h944.2.2
  · intro hbun; exact hbun.ib934.2.2.2.2.2

/--
@provenance ccc_id=934 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=935 span=0..189 register=R2_SACRAMENTAL
@provenance ccc_id=937 span=0..116 register=R2_SACRAMENTAL
@provenance ccc_id=938 span=0..162 register=R2_SACRAMENTAL
@provenance ccc_id=940 span=0..241 register=R3_DEONTIC
@provenance ccc_id=941 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=942 span=0..175 register=R4_PASTORAL
@provenance ccc_id=944 span=0..186 register=R2_SACRAMENTAL
Proves all `8` implicit bridge structures (`IP-1540 .. IP-1547`) are strictly uninhabitable
on `countermodelHLC_UnbridgedAll`.
-/
theorem countermodel_hierarchy_bridges_uninhabitable :
    ¬ IP1540_CIC207DivineInstitutionAndClericsInLawBridge
        countermodelHLC_UnbridgedAll.ecclesial
        (countermodelHLC_UnbridgedAll.divisionPresent .sacredMinisters ∧
         countermodelHLC_UnbridgedAll.divisionPresent .layFaithful)
        countermodelHLC_UnbridgedAll.christSourceInstitutedChurchAndOfficesForSalvation
        countermodelHLC_UnbridgedAll.cic207DivineInstitutionClericsInLaw ∧
    ¬ IP1541_MissionIncreasesPeopleOfGodToPlantReignBridge
        countermodelHLC_UnbridgedAll.holyOrdersCfg
        countermodelHLC_UnbridgedAll.bishopsWithPriestsPreachGospelWithChristsAuthority
        countermodelHLC_UnbridgedAll.christSourceInstitutedChurchAndOfficesForSalvation
        countermodelHLC_UnbridgedAll.missionToPlantChristsReign ∧
    ¬ IP1542_CD2DivineInstitutionAndCareOfSoulsBridge
        countermodelHLC_UnbridgedAll.ecclesial
        (countermodelHLC_UnbridgedAll.popeVicarOfChristUniversalPastorUnhinderedPower ∧
         countermodelHLC_UnbridgedAll.properOrdinaryImmediatePowerNotPapalVicars ∧
         countermodelHLC_UnbridgedAll.papalUniversalAuthorityConfirmsAndDefendsBishops)
        countermodelHLC_UnbridgedAll.cd2DivineInstitutionAndCareOfSouls ∧
    ¬ IP1543_BishopsEstablishedByHolySpiritBridge
        countermodelHLC_UnbridgedAll.ecclesial
        countermodelHLC_UnbridgedAll.bishopVisibleUnityFoundationInParticularChurch
        countermodelHLC_UnbridgedAll.bishopsEstablishedByHolySpirit ∧
    ¬ IP1544_AA2LayStateChristianVigorLeavenBridge
        countermodelHLC_UnbridgedAll.temporalOrderingAct
        countermodelHLC_UnbridgedAll.confirmationCfg
        countermodelHLC_UnbridgedAll.layInitiativePermeatesSocialPoliticalEconomicSpheres
        countermodelHLC_UnbridgedAll.aa2LayApostolateLeavenInWorld ∧
    ¬ IP1545_UniversalBaptismalHolinessCallBridge
        countermodelHLC_UnbridgedAll.baptismCfg
        countermodelHLC_UnbridgedAll.confirmationCfg
        countermodelHLC_UnbridgedAll.parentalEducationAct
        (countermodelHLC_UnbridgedAll.laySharesTriuneOffice .priestlyOffice ∧
         countermodelHLC_UnbridgedAll.secularWorksMarriageHardshipsSpiritualSacrifice)
        countermodelHLC_UnbridgedAll.lg40UniversalCallToHolinessAllBaptized ∧
    ¬ IP1546_GS43UniversalPropheticWitnessBridge
        (countermodelHLC_UnbridgedAll.laySharesTriuneOffice .propheticOffice ∧
         countermodelHLC_UnbridgedAll.propheticSensusFideiAndGraceOfWordForEveryBeliever)
        countermodelHLC_UnbridgedAll.evangelizationOrdinaryWorldWordAndLife
        countermodelHLC_UnbridgedAll.gs43PropheticWitnessAllCircumstancesHumanCommunity ∧
    ¬ IP1547_PublicProfessionTypificationBridge
        countermodelHLC_UnbridgedAll.consecratedFreedom
        countermodelHLC_UnbridgedAll.counselFidelityAct
        (∀ k : EvangelicalCounselKind, countermodelHLC_UnbridgedAll.counselProfessed k)
        countermodelHLC_UnbridgedAll.publicProfessionTypificationOverAllConsecratedLife := by
  have hb := countermodelHLC_UnbridgedAll_satisfies_body
  have hc34 := body_directly_entails_inBrief934_core countermodelHLC_UnbridgedAll hb
  have hc35 := body_directly_entails_inBrief935_core countermodelHLC_UnbridgedAll hb
  have hc37 := body_directly_entails_inBrief937_core countermodelHLC_UnbridgedAll hb
  have hc38 := body_directly_entails_inBrief938_core countermodelHLC_UnbridgedAll hb
  have hc40 := body_directly_entails_inBrief940_core countermodelHLC_UnbridgedAll hb
  have hc41 := body_directly_entails_inBrief941_core countermodelHLC_UnbridgedAll hb
  have hc42 := body_directly_entails_inBrief942_core countermodelHLC_UnbridgedAll hb
  have hc44 := body_directly_entails_inBrief944_core countermodelHLC_UnbridgedAll hb
  have hmag := adjudicated_magisterium_assent_and_ecclesial_coherence countermodelHLC_UnbridgedAll hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hip0
    exact hip0.divisionAndOfficesToCIC207Clerics hmag.1.2.2.1 ⟨hc34.1, hc34.2.1⟩ hc35.1
  · intro hip1
    exact hip1.apostolicMissionToPlantingReign hc35.2.2.1 hc35.2.2.2.1 hc35.2.2.2.2.2 hc35.1
  · intro hip2
    exact hip2.universalAuthorityToCD2CareOfSouls hmag.1.2.2.1 hc37
  · intro hip3
    exact hip3.episcopalSuccessionToSpiritEstablishment hc38.1 hc38.2
  · intro hip4
    exact hip4.laySecularVocationToAA2Leaven hc40.1 hc40.2.2 hc40.2.1
  · intro hip5
    exact hip5.layPriesthoodToUniversalHolinessCall
      hc41.2.1 hc41.2.2.1 hc41.2.2.2.2 ⟨hc41.1, hc41.2.2.2.1⟩
  · intro hip6
    exact hip6.ordinaryPropheticWitnessToGS43UniversalScope ⟨hc42.2.1, hc42.2.2.1⟩ hc42.2.2.2
  · intro hip7
    exact hip7.permanentCounselStateToPublicTypification
      hb.consecratedDoctrine.2.2.2.1 hc44.2 hc44.1

end FormalCCC.Models.Pillar1.HierarchyLaityConsecrated
