import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar1.HolySpirit
import FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan
import FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple
import FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch
import FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated
import FormalCCC.Adjudicated.Pillar1.CommunionOfSaints
import FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch
import FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins
import FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead
import FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen

/-!
# Pillar 1 Wave 1D Shared-Universe Spine (`FormalCCC.Models.Spine.Pillar1W1D`)

Unifies all ten Pillar 1 Wave 1D clusters (`CCC 683..1065`) over the single
shared concrete universe `Ω₀ : CanonicalCatholicUniverse` from
`FormalCCC.Models.CanonicalUniverse`:

1. `HolySpirit` (`mHolySpirit`, `mHolySpirit_body`)
2. `ChurchInGodsPlan` (`mChurchInGodsPlan`, `mChurchInGodsPlan_body`)
3. `ChurchBodyAndTemple` (`mChurchBodyAndTemple`, `mChurchBodyAndTemple_body`)
4. `FourMarksOfChurch` (`mFourMarks`, `mFourMarks_body`)
5. `HierarchyLaityConsecrated` (`mHierarchy`, `mHierarchy_body`)
6. `CommunionOfSaints` (`mCommunionOfSaints`, `mCommunionOfSaints_body`)
7. `MaryMotherOfChurch` (`mMaryMotherOfChurch`, `mMaryMotherOfChurch_body`)
8. `ForgivenessOfSins` (`mForgive`, `mForgive_body`)
9. `ResurrectionOfTheDead` (`mResurrection`, `mResurrection_body`)
10. `LifeEverlastingAndAmen` (`mLifeEverlasting`, `mLifeEverlasting_body`)

Every shared Kernel singleton (`trinity`, `creator`, `creature`, `analogical`,
`primaryCausality`, `secondaryCausality`, `creationGoodness`, `privatio`,
`humanNature`, `originalSin`, `hypostaticUnion`, `ecclesial`, `eschatology`,
`grace`, `life`, `freedom`, `cooperation`, `conscience`) is projected directly
from `Ω₀` by `rfl`. In `ChurchInGodsPlan`, `privatio` is projected from
`Ω₀.privatio` with `intactHost := .faithfulAngel`, `fallenAngelHost := .fallenSatan`,
and `fallenHumanHost := .fallenHumanAgent` by `rfl`. In `ForgivenessOfSins`,
`baptismCfg` is factored directly through
`Ω₀.toSacramentalConfig .baptismWithVaingloryEvent` by `rfl`, uniting
`ForgivenessOfSins` with `Baptism` and `MoralityOfHumanActs` on the exact same
sacramental event. Matching baptismal configs and combat/sin acts are factored
through `Ω₀.toSacramentalConfig` and `Ω₀.toKernelAct` by `rfl`.

All references to `Adjudicated`, `BlindA`, and `BlindB` namespaces are fully
qualified to prevent unqualified symbol collisions (notably
`witness_blindA_roundtrip_lifts_to_canonicalBody` across
`HierarchyLaityConsecrated` and `ForgivenessOfSins`).
-/

namespace FormalCCC.Models.Spine.Pillar1W1D

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.Models.CanonicalUniverse

/-! ## Shared Helpers & Entity Abbreviations -/

private def creatorEnt : Ω₀.analogical.Entity := canonicalCreatorSubject
private def humanEnt : Ω₀.analogical.Entity := canonicalCreatureSubject
private def secondEnt : Ω₀.analogical.Entity := canonicalSecondCreatureSubject

private theorem creatorEnt_isCreator : Ω₀.analogical.isCreator creatorEnt :=
  ⟨canonicalCreator, rfl⟩

private theorem humanEnt_isCreature : Ω₀.analogical.isCreature humanEnt :=
  ⟨canonicalCreature, rfl⟩

private theorem secondEnt_isCreature : Ω₀.analogical.isCreature secondEnt :=
  ⟨canonicalSecondCreature, rfl⟩

private theorem creatorEnt_ne_humanEnt : creatorEnt ≠ humanEnt :=
  Ω₀_analogical_creator_and_two_creatures_distinct.1

private theorem creatorEnt_ne_secondEnt : creatorEnt ≠ secondEnt :=
  Ω₀_analogical_creator_and_two_creatures_distinct.2.1

private theorem humanEnt_ne_secondEnt : humanEnt ≠ secondEnt :=
  Ω₀_analogical_creator_and_two_creatures_distinct.2.2

private theorem humanEnt_not_creator : ¬ Ω₀.analogical.isCreator humanEnt := by
  rintro ⟨_, h⟩; cases h

private theorem secondEnt_not_creator : ¬ Ω₀.analogical.isCreator secondEnt := by
  rintro ⟨_, h⟩; cases h

private theorem creatorEnt_not_creature : ¬ Ω₀.analogical.isCreature creatorEnt := by
  rintro ⟨_, h⟩; cases h

private theorem humanEnt_finite : Ω₀.analogical.finiteSpatiotemporal humanEnt :=
  humanEnt_not_creator

private theorem secondEnt_finite : Ω₀.analogical.finiteSpatiotemporal secondEnt :=
  secondEnt_not_creator

private def culpableConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := false
  culpableNegligence := true
  followsJudgmentInGoodFaith := false

private def invincibleConscience : ConscienceJudgment where
  attunedToObjectiveOrder := false
  invincibleIgnorance := true
  culpableNegligence := false
  followsJudgmentInGoodFaith := true

private def unaidedLawLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := false
      actualGrace := false
      gratuitouslyGiven := false
      indwellingTrinity := false }
  faith := false
  hope := false
  charity := false
  adoptedFilialStatus := false

private def churchIntention : MinisterialIntention where
  voluntary :=
    { isDeliberate := true
      primaryEnd :=
        { targetLabel := "ecclesialSacrament"
          conformsToTrueGood := true
          orderedToUltimateEnd := true
          isIntrinsicallyEvil := false }
      secondaryEnds := []
      directedToEcclesialAct := true }
  toDoWhatChurchDoes := true

private def mkSacramentCfg (k : SacramentKind) (role : MinisterialRole)
    (signLabel endLabel : String) (tri : Bool := k == .baptism)
    (emergency : Bool := false) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := signLabel }
  form := { kind := k, isProperForm := true, trinitarianInvocation := tri }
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

private def mkGoodAct (objLabel endLabel ctxLabel : String)
    (c : ConscienceJudgment := Ω₀.conscience) (ecc : Bool := true) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience := c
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
          directedToEcclesialAct := ecc } }
  circumstances :=
    [ { kind := .context
        circumstanceLabel := ctxLabel
        isFitting := true
        hasGoodConsequence := true
        responsibilityModifier := .none } ]

private def mkEvilAct (objLabel endLabel ctxLabel : String)
    (invIgn : Bool := false) (culNeg : Bool := true)
    (circKind : CircumstanceKind := .consequence) : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := invIgn
  conscience :=
    { attunedToObjectiveOrder := false
      invincibleIgnorance := invIgn
      culpableNegligence := culNeg
      followsJudgmentInGoodFaith := invIgn }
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
    [ { kind := circKind
        circumstanceLabel := ctxLabel
        isFitting := false
        hasGoodConsequence := false
        responsibilityModifier := .none } ]

private def mkAnalogicalBridge (perfName modName : String) : AnalogicalBridge where
  predicate :=
    { res :=
        { perfectionName := perfName
          compatibleWithSimplicity := true
          viaAffirmationisGround := true
          viaNegationisPurified := true }
      creatureModus :=
        { conceptualMode := modName
          boundedByFinitude := true
          carriesComposition := true
          carriesCreaturelyDefect := false }
      viaAffirmationis := true
      viaNegationis := true
      viaEminentiae := true
      maiorDissimilitudo := true }
  creator := Ω₀.creator
  creature := Ω₀.creature
  divineAttributionValid := true
  purifiedFromFinitude := fun _ => ⟨rfl, rfl, rfl⟩

/-! ## Local Non-Singleton Carriers for Cluster-Specific Types -/

private inductive HS_OrderCarrier where
  | immanentOrder
  | economicOrder
  deriving DecidableEq, Repr, BEq

private inductive HS_PedagogyCarrier where
  | otStage
  | ntStage
  | pentecostalStage
  deriving DecidableEq, Repr, BEq

private inductive HS_ImagoCarrier where
  | woundedImago
  | restoredImago
  deriving DecidableEq, Repr, BEq

private inductive CBT_CovenantCarrier where
  | israelOld
  | christNew
  deriving DecidableEq, Repr, BEq

private inductive CBT_CollectiveCarrier where
  | worldlyPolitical
  | ecclesialMessianic
  deriving DecidableEq, Repr, BEq

private inductive CBT_MunusCarrier where
  | priest
  | prophet
  | king
  deriving DecidableEq, Repr, BEq

private inductive CBT_BridalCarrier where
  | bridegroom
  | bride
  deriving DecidableEq, Repr, BEq

private inductive CBT_CharismCarrier where
  | extraordinary
  | humble
  deriving DecidableEq, Repr, BEq

private inductive CBT_CharismClaim where
  | orderedHealingClaim
  | autonomousSelfSeekingClaim
  deriving DecidableEq, Repr, BEq

private inductive FM_MarkCarrier where
  | one
  | holy
  | catholic
  | apostolic
  deriving DecidableEq, Repr, BEq

private inductive FM_TierCarrier where
  | catholicFull
  | baptizedImperfect
  | jewishCovenant
  | islamicAbrahamic
  | otherReligions
  deriving DecidableEq, Repr, BEq

private inductive FM_SeeCarrier where
  | romanSee
  | dioceseSee
  deriving DecidableEq, Repr, BEq

private inductive FM_ApostolicCarrier where
  | eyewitnessStone
  | bishopSuccessor
  | laityApostle
  deriving DecidableEq, Repr, BEq

private inductive FM_SalvationCaseCarrier where
  | knowingRefusal
  | inculpableSeeking
  deriving DecidableEq, Repr, BEq

private inductive FS_OrderCarrier where
  | divineForgiver
  | humanPenitent
  deriving DecidableEq, Repr, BEq

/-! ## Section 1: `HolySpirit` (`P1_23`, CCC 683..747) -/

private def hsBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def hsConfirmationCfg : SacramentalConfig :=
  mkSacramentCfg .confirmation .bishop "chrismOil" "pentecostalSeal" false
private def hsHolyOrdersCfg : SacramentalConfig :=
  mkSacramentCfg .holyOrders .bishop "impositionOfHands" "ministerialOrdination" false
private def hsEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWine" "eucharisticCommunion" false
private def hsSinfulTransgressionAct : MoralAct :=
  mkEvilAct "sinExposedBySinaiLaw" "transgressPrecept" "unaidedWeakness"
private def hsSpiritCharityWalkAct : MoralAct :=
  mkGoodAct "walkInTrinitarianCharity" "bearNinefoldSpiritFruit" "newLifeInSpirit"
private def hsSinGrievingSpiritAct : MoralAct :=
  mkEvilAct "grieveIndwellingSpirit" "rejectGracePrompting" "hardenedHeart"

/-- Shared-universe instantiation of `CanonicalHolySpiritModel` over `Ω₀`. -/
def mHolySpirit : FormalCCC.Adjudicated.Pillar1.HolySpirit.CanonicalHolySpiritModel where
  trinity := Ω₀.trinity
  jointMissionOp := .sanctification
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineSpiritEntity := creatorEnt
  createdWindEntity := secondEnt
  believerMemberEntity := humanEnt
  ruahBridge := mkAnalogicalBridge "UncreatedSpiritLifeGiver" "createdWindBreath"
  primaryCausality := Ω₀.primaryCausality
  creationGoodness := Ω₀.creationGoodness
  humanComposition := Ω₀.humanNature
  originalSin := Ω₀.originalSin
  christology := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  baptismWaterCfg := hsBaptismCfg
  confirmationChrismCfg := hsConfirmationCfg
  holyOrdersSealCfg := hsHolyOrdersCfg
  eucharistSupremeCfg := hsEucharistCfg
  spiritGraceGift := Ω₀.grace
  unaidedLawLife := unaidedLawLife
  spiritGivenLife := Ω₀.life
  lawPedagogueConscience := Ω₀.conscience
  spiritWalkFreedom := Ω₀.freedom
  marianCooperation := Ω₀.cooperation
  spiritFruitCooperation := Ω₀.cooperation
  sinfulTransgressionAct := hsSinfulTransgressionAct
  spiritCharityWalkAct := hsSpiritCharityWalkAct
  sinGrievingSpiritAct := hsSinGrievingSpiritAct
  clusterNodes := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjHolySpiritNodes
  r4Anchors := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjHolySpiritPastoralAnchors
  lpaAnchors := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjHolySpiritLiturgicalAnchors
  typoAnchors := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjHolySpiritTypoAnchors
  pa707Anchor := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa707
  OrderCarrier := HS_OrderCarrier
  immanentOrder := .immanentOrder
  economicOrder := .economicOrder
  ordersDistinct := by intro h; cases h
  orderKindOf := fun
    | .immanentOrder => .immanentTheologia
    | .economicOrder => .salvationOikonomia
  PedagogyStageCarrier := HS_PedagogyCarrier
  otStage := .otStage
  ntStage := .ntStage
  pentecostalStage := .pentecostalStage
  pedagogyStagesDistinct := ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  stageKindOf := fun
    | .otStage => .oldTestamentFatherProclaimed
    | .ntStage => .newTestamentSonRevealed
    | .pentecostalStage => .pentecostalSpiritIndwelling
  ImagoStateCarrier := HS_ImagoCarrier
  woundedImagoState := .woundedImago
  restoredImagoState := .restoredImago
  imagoStatesDistinct := by intro h; cases h
  imagoKindOf := fun
    | .woundedImago => .sinWoundedImageLostLikeness
    | .restoredImago => .restoredLikenessInSpirit
  condescensionRealized := fun
    | .oldCovenantFatherProclaimedSonVeiled =>
        FormalCCC.BlindA.Pillar1.HolySpirit.DivineCondescensionStage.oldCovenantFatherProclaimedSonVeiled ≠
          .pentecostalSpiritIndwellingVision
    | .newCovenantSonRevealedSpiritGlimpsed =>
        FormalCCC.BlindA.Pillar1.HolySpirit.DivineCondescensionStage.newCovenantSonRevealedSpiritGlimpsed ≠
          .pentecostalSpiritIndwellingVision
    | .pentecostalSpiritIndwellingVision =>
        FormalCCC.BlindA.Pillar1.HolySpirit.DivineCondescensionStage.pentecostalSpiritIndwellingVision ≠
          .oldCovenantFatherProclaimedSonVeiled
  locusKnown := fun
    | .inspiredScriptures =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.inspiredScriptures ≠
          .witnessOfSaints
    | .patristicTradition =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.patristicTradition ≠
          .witnessOfSaints
    | .assistedMagisterium =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.assistedMagisterium ≠
          .witnessOfSaints
    | .sacramentalLiturgy =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.sacramentalLiturgy ≠
          .witnessOfSaints
    | .intercessoryPrayer =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.intercessoryPrayer ≠
          .witnessOfSaints
    | .charismsAndMinistries =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.charismsAndMinistries ≠
          .witnessOfSaints
    | .apostolicMissionarySigns =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.apostolicMissionarySigns ≠
          .witnessOfSaints
    | .witnessOfSaints =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticRecognitionLocus.witnessOfSaints ≠
          .inspiredScriptures
  titleProfessed := fun
    | .properNameHolySpirit =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.properNameHolySpirit ≠
          .spiritOfGlory
    | .paracleteAdvocateConsoler =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.paracleteAdvocateConsoler ≠
          .spiritOfGlory
    | .spiritOfTruth =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfTruth ≠ .spiritOfGlory
    | .spiritOfPromise =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfPromise ≠ .spiritOfGlory
    | .spiritOfAdoption =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfAdoption ≠ .spiritOfGlory
    | .spiritOfChrist =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfChrist ≠ .spiritOfGlory
    | .spiritOfTheLord =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfTheLord ≠ .spiritOfGlory
    | .spiritOfGod =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfGod ≠ .spiritOfGlory
    | .spiritOfGlory =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfGlory ≠
          .properNameHolySpirit
  symbolSignified := fun
    | .livingWaterBaptism =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.livingWaterBaptism ≠
          .doveOfPeaceAndBaptism
    | .chrismAnointingMessiah =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.chrismAnointingMessiah ≠
          .doveOfPeaceAndBaptism
    | .transformingFire =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.transformingFire ≠
          .doveOfPeaceAndBaptism
    | .luminousVeilingCloud =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.luminousVeilingCloud ≠
          .doveOfPeaceAndBaptism
    | .indelibleSphragisSeal =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.indelibleSphragisSeal ≠
          .doveOfPeaceAndBaptism
    | .apostolicImpositionOfHands =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.apostolicImpositionOfHands ≠
          .doveOfPeaceAndBaptism
    | .paternalRightHandFinger =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.paternalRightHandFinger ≠
          .doveOfPeaceAndBaptism
    | .doveOfPeaceAndBaptism =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticSymbolKind.doveOfPeaceAndBaptism ≠
          .livingWaterBaptism
  pentecostEffectActive := fun
    | .trinityFullyManifested =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.trinityFullyManifested ≠
          .headOrganizingMembersViaSacraments
    | .lastDaysChurchTimeOpened =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.lastDaysChurchTimeOpened ≠
          .headOrganizingMembersViaSacraments
    | .divineLovePouredInHearts =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.divineLovePouredInHearts ≠
          .headOrganizingMembersViaSacraments
    | .sinForgivenessAndLikenessRestored =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.sinForgivenessAndLikenessRestored ≠
          .headOrganizingMembersViaSacraments
    | .firstFruitsCharityPower =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.firstFruitsCharityPower ≠
          .headOrganizingMembersViaSacraments
    | .ninefoldSpiritFruitAndSelfRenunciation =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.ninefoldSpiritFruitAndSelfRenunciation ≠
          .headOrganizingMembersViaSacraments
    | .eucharisticMysteryMadePresent =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.eucharisticMysteryMadePresent ≠
          .headOrganizingMembersViaSacraments
    | .oneUndividedBodyMissionSacrament =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.oneUndividedBodyMissionSacrament ≠
          .headOrganizingMembersViaSacraments
    | .headOrganizingMembersViaSacraments =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PentecostalEconomyEffect.headOrganizingMembersViaSacraments ≠
          .trinityFullyManifested
  fruitActive := fun
    | .charityLove => FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.charityLove ≠ .selfControl
    | .joy => FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.joy ≠ .selfControl
    | .peace => FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.peace ≠ .selfControl
    | .patientEndurance =>
        FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.patientEndurance ≠ .selfControl
    | .kindness => FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.kindness ≠ .selfControl
    | .goodness => FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.goodness ≠ .selfControl
    | .faithfulness =>
        FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.faithfulness ≠ .selfControl
    | .gentleness => FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.gentleness ≠ .selfControl
    | .selfControl => FormalCCC.BlindB.Pillar1.HolySpirit.FruitOfSpiritVirtue.selfControl ≠ .charityLove
  worshippedAndGlorified := fun h => h.ousiaOf = .oneGodhead
  symbolFigureHonored := fun
    | .elijahAndPentecostFire =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PastoralSymbolFigure.elijahAndPentecostFire ≠
          .floodDoveAndJordanDescent
    | .sinaiToParousiaCloudAndLight =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PastoralSymbolFigure.sinaiToParousiaCloudAndLight ≠
          .floodDoveAndJordanDescent
    | .paternalFingerHeartInscription =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PastoralSymbolFigure.paternalFingerHeartInscription ≠
          .floodDoveAndJordanDescent
    | .floodDoveAndJordanDescent =>
        FormalCCC.BlindA.Pillar1.HolySpirit.PastoralSymbolFigure.floodDoveAndJordanDescent ≠
          .elijahAndPentecostFire
  otStagePrepared := fun
    | .hiddenInspirationLawProphetsWritings =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.hiddenInspirationLawProphetsWritings ≠
          .jordanRepentancePrefiguringRebirth
    | .abrahamicOathPromiseOfProgenyAndSpirit =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.abrahamicOathPromiseOfProgenyAndSpirit ≠
          .jordanRepentancePrefiguringRebirth
    | .cloudTheophaniesConcealingWord =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.cloudTheophaniesConcealingWord ≠
          .jordanRepentancePrefiguringRebirth
    | .davidicKingdomForPoorInSpirit =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.davidicKingdomForPoorInSpirit ≠
          .jordanRepentancePrefiguringRebirth
    | .exileCrossShadowAndRemnantFigure =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.exileCrossShadowAndRemnantFigure ≠
          .jordanRepentancePrefiguringRebirth
    | .convergingMessiahAndNewSpiritOracles =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.convergingMessiahAndNewSpiritOracles ≠
          .jordanRepentancePrefiguringRebirth
    | .jesseShootSevenfoldSpiritEndowment =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.jesseShootSevenfoldSpiritEndowment ≠
          .jordanRepentancePrefiguringRebirth
    | .servantPassionAndSpiritOutpouring =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.servantPassionAndSpiritOutpouring ≠
          .jordanRepentancePrefiguringRebirth
    | .isaiah61AnointedGoodNewsToAfflicted =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.isaiah61AnointedGoodNewsToAfflicted ≠
          .jordanRepentancePrefiguringRebirth
    | .newHeartAndEngravedLawOracle =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.newHeartAndEngravedLawOracle ≠
          .jordanRepentancePrefiguringRebirth
    | .humblePoorSpiritAchievementInPsalms =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.humblePoorSpiritAchievementInPsalms ≠
          .jordanRepentancePrefiguringRebirth
    | .baptistWombSanctificationAtVisitation =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.baptistWombSanctificationAtVisitation ≠
          .jordanRepentancePrefiguringRebirth
    | .elijahFireForerunnerPreparation =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.elijahFireForerunnerPreparation ≠
          .jordanRepentancePrefiguringRebirth
    | .finalProphetWitnessToLambAndSpirit =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.finalProphetWitnessToLambAndSpirit ≠
          .jordanRepentancePrefiguringRebirth
    | .jordanRepentancePrefiguringRebirth =>
        FormalCCC.BlindA.Pillar1.HolySpirit.OldCovenantPreparationStage.jordanRepentancePrefiguringRebirth ≠
          .hiddenInspirationLawProphetsWritings
  marianFacetWitnessed := fun
    | .liturgicalSeatOfWisdomMasterwork =>
        FormalCCC.BlindA.Pillar1.HolySpirit.MarianEconomyWitnessFacet.liturgicalSeatOfWisdomMasterwork ≠
          .newEveUpperRoomPentecostPrayer
    | .burningBushDefinitiveTheophany =>
        FormalCCC.BlindA.Pillar1.HolySpirit.MarianEconomyWitnessFacet.burningBushDefinitiveTheophany ≠
          .newEveUpperRoomPentecostPrayer
    | .gatheringShepherdsMagiAndDisciples =>
        FormalCCC.BlindA.Pillar1.HolySpirit.MarianEconomyWitnessFacet.gatheringShepherdsMagiAndDisciples ≠
          .newEveUpperRoomPentecostPrayer
    | .newEveUpperRoomPentecostPrayer =>
        FormalCCC.BlindA.Pillar1.HolySpirit.MarianEconomyWitnessFacet.newEveUpperRoomPentecostPrayer ≠
          .liturgicalSeatOfWisdomMasterwork
  knowledgeOfChristOnlyInSpirit := Ω₀.life.isActive = true
  spiritTouchesHeartFirstToKindleFaith := Ω₀.life.grace.indwellingTrinity = true
  baptismCommunicatesTrinitarianLifeFromFatherThroughSon := hsBaptismCfg.isValid = true
  trinitarianKnowledgeOrderSpiritToSonToFather := Ω₀.trinity.holySpirit ≠ Ω₀.trinity.father
  spiritAwakensFaithAndEternalLifeFirst := HS_PedagogyCarrier.pentecostalStage ≠ .otStage
  spiritRevealedLastInDivineCondescension := HS_PedagogyCarrier.ntStage ≠ .pentecostalStage
  spiritConsubstantialCoWorshippedGlorified := Ω₀.trinity.ousiaOf .holySpirit = Ω₀.trinity.godOusia
  article8FocusesOnEconomicMission := HS_OrderCarrier.immanentOrder ≠ .economicOrder
  spiritCoWorksFromCreationToConsummation := Ω₀.trinity.actsAdExtra .holySpirit .creation
  revealedAndWelcomedAsPersonInEndTimes := Ω₀.eschatology.isCanonical = true
  embodyingChristsWorkAsChurchAndResurrection := Ω₀.eschatology.bodilyResurrectionAllDead = true
  spiritComprehendsGodDepths := Ω₀.trinity.ousiaOf .holySpirit = Ω₀.trinity.ousiaOf .father
  selfEffacementRevealsWordNotSelf := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  worldCannotSeeWhileBelieversKnowIndwelling := Ω₀.analogical.isCreator creatorEnt
  churchApostolicCommunionIsPlaceToKnowSpirit :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  spiritOfSonConsubstantialAndInseparableInTrinityAndGift :=
    Ω₀.trinity.spirates .father .son .holySpirit
  personsDistinctInJointInseparableMission := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  sonVisibleImageSpiritInvisibleRevealer := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  jesusAnointedWithSpiritFromIncarnation := Ω₀.hypostaticUnion.isCanonical = true
  glorifiedChristSendsSpiritSharingGlory := Ω₀.trinity.actsAdExtra .son .sanctification
  adoptedChildrenUnitedToChristInBody := Ω₀.life.adoptedFilialStatus = true
  noGapBetweenSonAndSpiritContact := Ω₀.trinity.perichoresis .son .holySpirit
  holySpiritProperNameProfessedInBaptism := hsBaptismCfg.form.trinitarianInvocation = true
  ruahBreathWindSignifiesTranscendentNewness := true = true
  jointTermsRemoveEquivocationWithCreaturelySpirit := creatorEnt ≠ secondEnt
  paracleteConsolerTitleWithJesusFirstConsoler :=
    FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.paracleteAdvocateConsoler ≠
      .properNameHolySpirit
  spiritOfTruthTitle :=
    FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfTruth ≠ .properNameHolySpirit
  apostolicPaulineAndPetrineSpiritTitles :=
    FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfGlory ≠ .spiritOfAdoption
  baptismalWaterAfterEpiclesisEfficaciousSign := hsBaptismCfg.isValid = true
  baptizedAndGivenToDrinkOfOneSpirit := hsBaptismCfg.isFruitful = true
  spiritLivingWaterFromCrucifiedChristToEternalLife := hsBaptismCfg.isLicit = true
  anointingSynonymAndConfirmationChrismation := hsConfirmationCfg.isValid = true
  jesusHumanityWhollyAnointedFromConceptionToResurrection :=
    Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  uniqueMessiahAnointingSurpassingOldCovenantKings := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  victoriousChristPoursSpiritBuildingWholeChrist := Ω₀.trinity.actsAdExtra .holySpirit .sanctification
  fathersSealOnChristAndBelievers :=
    (evaluateSacrament hsConfirmationCfg).character.indelible = true
  sphragisSignifiesIndelibleUnrepeatableCharacter :=
    (evaluateSacrament hsBaptismCfg).character.nonRepeatable = true
  jesusAndApostlesImpartSpiritByLayingOnHands := hsHolyOrdersCfg.isValid = true
  churchPreservesLayingHandsInSacramentalEpicleses := hsConfirmationCfg.isLicit = true
  wordAndBreathOriginOfAllCreatures := Ω₀.primaryCausality.exNihilo = true
  consubstantialSpiritRulesSanctifiesPreservesCreation := Ω₀.primaryCausality.sustainsInBeing = true
  twoHandsSonAndSpiritFashionedManAndImpressedForm := Ω₀.humanNature.formsSingleHumanNature = true
  sinDisfiguredImageAndDeprivedOfLikeness :=
    Ω₀.originalSin.deprivedOfOriginalHolinessAndJustice = true
  abrahamicPromiseInauguratesLikenessRestoration := Ω₀.originalSin.createdNatureRemainsGood = true
  sonAssumesImageAndRestoresLikenessViaLifeGivingSpirit :=
    HS_ImagoCarrier.woundedImago ≠ .restoredImago
  mosaicLawGivenAsPedagogueToChrist := Ω₀.conscience.attunedToObjectiveOrder = true
  lawAlonePowerlessToSaveWithoutDivineLikeness := unaidedLawLife.isActive = false
  lawAwakensSinAwarenessAndLongingForSpirit :=
    hsSinfulTransgressionAct.evaluateObjective = .morallyEvil
  maryPreparedBySheerGraceConceivedWithoutSin := Ω₀.cooperation.isAuthenticMerit = true
  daughterOfZionLiftsChurchMagnificatInSpiritWhileBearingSon :=
    Ω₀.cooperation.freedom.freeConsent = true
  virginConceivesAndBearsSonBySpiritPowerAndFaith :=
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  christWholeWorkIsJointMissionOfSonAndSpirit :=
    FormalCCC.BlindB.Pillar1.HolySpirit.JointMissionPattern.incarnationMarianAnointing ≠
      .paschalPentecostalOutpouring
  spiritAlludedGraduallyBeforePaschalGlorification :=
    FormalCCC.BlindB.Pillar1.HolySpirit.TrinitarianPedagogyStage.newTestamentSonRevealed ≠
      .pentecostalSpiritIndwelling
  spiritTaughtOpenlyForPrayerAndWitness :=
    FormalCCC.BlindB.Pillar1.HolySpirit.EcclesialRecognitionLocus.intercessoryPrayer ≠
      .assistedMagisterium
  glorificationFulfillsFathersPromiseSendingParaclete :=
    Ω₀.trinity.actsAdExtra .holySpirit .sanctification
  spiritTeachesRecallsWitnessesLeadsToTruthGlorifiesChrist :=
    FormalCCC.BlindA.Pillar1.HolySpirit.PneumaticDivineTitle.spiritOfTruth ≠ .spiritOfPromise
  paschalDeathAndResurrectionImmediatelyBreathesSpirit := Ω₀.hypostaticUnion.withoutSeparation = true
  jointMissionBecomesMissionOfChurch := Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  pentecostFulfillsPassoverWithPersonalAbundantOutpouring :=
    Ω₀.trinity.actsAdExtra .holySpirit .sanctification
  pentecostRevealsFullTrinityAndInauguratesLastDays :=
    FormalCCC.Adjudicated.Pillar1.HolySpirit.adjNode732.secondaryRegisters = [.R4_PASTORAL]
  kingdomInheritedNotConsummatedSharedInFaith :=
    FormalCCC.Adjudicated.Pillar1.HolySpirit.adjNode732.cccId = 732
  byzantinePentecostDoxologyTrueLightTrinity :=
    FormalCCC.Adjudicated.Pillar1.HolySpirit.adjNode732.footnotes.any
      (fun f => f.category == .LITURGICAL) = true
  godIsLoveFirstGiftPouredIntoHeartsBySpirit := Ω₀.grace.indwellingTrinity = true
  firstEffectForgivenessOfSinsRestoresLikenessToBaptized := hsBaptismCfg.isFruitful = true
  pledgeFirstFruitsIsTrinitarianCharitySourceOfNewLife :=
    hsSpiritCharityWalkAct.evaluateObjective = .morallyGood
  childrenBearFruitOfSpiritViaSelfRenunciation := Ω₀.freedom.isAuthenticExercise = true
  spiritRestoresParadiseAdoptsFilialSharesGlory := Ω₀.life.adoptedFilialStatus = true
  jointMissionCompletedInChurchBodyAndSpiritTemple :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  spiritPreparesDrawsManifestsMakesPresentSupremelyInEucharist := hsEucharistCfg.isFruitful = true
  churchIsSacramentNotAdditionToTrinitarianMission := Ω₀.ecclesial.marks.isOne = true
  undividedSpiritBlendsManyIntoOneBodyUnity := Ω₀.ecclesial.marks.allFourHold = true
  headPoursSpiritThroughSacramentsToMembers := hsEucharistCfg.isValid = true
  sacramentalMightyWorksBearFruitInMoralLife := Ω₀.cooperation.isAuthenticMerit = true
  fireTransformingCarmelPentecost := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa696.node.cccId = 696
  cloudAndLightTheophanies := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa697.node.cccId = 697
  fingerWritingHeartsVeniCreator := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa700.node.cccId = 700
  doveBaptismAndEucharisticColumbarium := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa701.node.cccId = 701
  hiddenJointMissionAndPropheticScripture := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa702.node.cccId = 702
  abrahamicPromiseAndInheritanceGuarantee := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa706.node.cccId = 706
  theophaniesRevealingAndConcealingWord := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa707.node.cccId = 707
  davidicPromiseSpiritKingdomForPoor := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa709.node.cccId = 709
  exilePurificationAndRemnantChurch := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa710.node.cccId = 710
  convergingMessiahAndNewSpiritLines := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa711.node.cccId = 711
  jesseShootSevenfoldGifts := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa712.node.cccId = 712
  servantSongSelfGivingSpirit := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa713.node.cccId = 713
  isaiah61MessianicAnointing := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa714.node.cccId = 714
  endTimeNewHeartNewLawOracle := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa715.node.cccId = 715
  anawimPoorPreparedInPsalms := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa716.node.cccId = 716
  johnFilledInWombAtVisitation := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa717.node.cccId = 717
  johnElijahFireForerunner := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa718.node.cccId = 718
  johnProphetCycleConclusionLambWitness := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa719.node.cccId = 719
  johnBaptismPrefiguringWaterSpiritNewBirth := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa720.node.cccId = 720
  marySeatOfWisdomDwellingPlace := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa721.node.cccId = 721
  maryBurningBushDefinitiveTheophany := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa724.node.cccId = 724
  maryGathersHumbleFirstFruits := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa725.node.cccId = 725
  maryNewEveUpperRoomPentecostPrayer := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa726.node.cccId = 726
  spiritMasterOfPrayerIntercedingWeakness := FormalCCC.Adjudicated.Pillar1.HolySpirit.adjPa741.node.cccId = 741
  gal46CausalSonshipAndAbbaCry :=
    Ω₀.life.adoptedFilialStatus = true ∧ Ω₀.life.grace.indwellingTrinity = true
  beginningToEndEverySonSendingJointlySendsSpirit :=
    Ω₀.trinity.actsAdExtra .son .sanctification ∧
    Ω₀.trinity.actsAdExtra .holySpirit .sanctification
  otPreparationsCompletedInMaryAndEmmanuelMt1_23 :=
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true ∧ Ω₀.cooperation.isAuthenticMerit = true
  consecratedAsMessiahAtIncarnationPs2 :=
    Ω₀.hypostaticUnion.isCanonical = true ∧ Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  constitutedLordAndChristActs2_36OnApostlesAndChurch :=
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true ∧ hsEucharistCfg.isFruitful = true
  churchHerselfSacramentBuildingAnimatingSanctifying :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true ∧ hsEucharistCfg.isFruitful = true

/-- Proof that `mHolySpirit` satisfies `CanonicalHolySpiritBody`. -/
theorem mHolySpirit_body :
    FormalCCC.Adjudicated.Pillar1.HolySpirit.CanonicalHolySpiritBody mHolySpirit where
  nodesMatchStructure := rfl
  kernelCoherence := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  chapter3Intro683_686 :=
    ⟨rfl, rfl, rfl, canonicalHypostasis_distinct.2.2.symm,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl,
     (fun s => by cases s <;> intro h <;> cases h),
     rfl, (by intro h; cases h), rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  identityTitlesAndSymbols687_699 :=
    ⟨rfl, canonicalHypostasis_distinct.2.1, creatorEnt_isCreator, rfl,
     (fun l => by cases l <;> intro h <;> cases h),
     ⟨rfl, rfl, rfl⟩, canonicalHypostasis_distinct.2.1, rfl, rfl,
     ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
     creatorEnt_ne_secondEnt, creatorEnt_isCreator, secondEnt_isCreature, trivial,
     rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (fun t => by cases t <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun s => by cases s <;> intro h <;> cases h)⟩
  creationImageLawAndMary703_723 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  paschalPentecostAndChurch727_740 :=
    ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun f => by cases f <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, creatorEnt_isCreator, humanEnt_isCreature, rfl, rfl, rfl,
     (fun e => by cases e <;> intro h <;> cases h)⟩
  pastoralAnchorsIntact :=
    ⟨FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.1,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.1,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.2.1,
     rfl,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.2.2.2.1,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.2.2.2.2.1,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.2.2.2.2.2.1,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.2.2.2.2.2.2.1,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.2.2.2.2.2.2.2.1,
     FormalCCC.Adjudicated.Pillar1.HolySpirit.adjudicated_holySpirit_pastoral_anchors_verified.2.2.2.2.2.2.2.2.2.1,
     (fun sf => by cases sf <;> intro h <;> cases h),
     (fun st => by cases st <;> intro h <;> cases h),
     (fun mf => by cases mf <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: `ChurchInGodsPlan` (`P1_24`, CCC 748..780) -/

private def cigpMkSacramentCfg (k : SacramentKind) : SacramentalConfig :=
  let role : MinisterialRole :=
    match k with
    | .matrimony => .layOrUnbaptized
    | _ => .bishop
  let signLbl : String :=
    match k with
    | .baptism => "baptismalWater"
    | .confirmation => "sacredChrism"
    | .eucharist => "wheatBreadGrapeWine"
    | .penance => "contritionAndAbsolution"
    | .anointingOfSick => "oilOfTheSick"
    | .holyOrders => "layingOnOfHands"
    | .matrimony => "conjugalConsent"
  mkSacramentCfg k role signLbl "ecclesialSacramentalGrace"

private def cigpLiturgicalEucharistCfg : SacramentalConfig := cigpMkSacramentCfg .eucharist
private def cigpCrossEucharistCfg : SacramentalConfig :=
  { cigpMkSacramentCfg .eucharist with
    matter := { kind := .eucharist, isProperMatter := true, physicalSign := "cenacleCrossOblation" } }
private def cigpEvangelicalCharityAct : MoralAct :=
  mkGoodAct "charityHumilitySelfDenial" "buildEcclesialReignInLove" "pilgrimCharityWitness"
private def cigpSelfishRejectionAct : MoralAct :=
  mkEvilAct "pridefulRejectionOfCharity" "fractureCommunionByPride" "scandalAgainstUnity"

/-- Shared-universe instantiation of `CanonicalChurchInGodsPlanModel` over `Ω₀`. -/
def mChurchInGodsPlan :
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.CanonicalChurchInGodsPlanModel where
  christology := Ω₀.hypostaticUnion
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  churchCreatureProfile := Ω₀.creature
  creatorTriuneEntity := creatorEnt
  churchCreatedEntity := humanEnt
  memberCreatureEntity := secondEnt
  churchSacramentBridge := mkAnalogicalBridge "SacramentOfSalvificCommunion" "visibleEcclesialSign"
  creationGoodness := Ω₀.creationGoodness
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  spiritHolinessGift := Ω₀.grace
  divineLifeShare := Ω₀.life
  privatio := Ω₀.privatio
  intactHost := .faithfulAngel
  fallenAngelHost := .fallenSatan
  fallenHumanHost := .fallenHumanAgent
  liturgicalEucharistCfg := cigpLiturgicalEucharistCfg
  crossEucharistCfg := cigpCrossEucharistCfg
  sevenSacramentsGraceChannel := cigpMkSacramentCfg
  preceptCooperation := Ω₀.cooperation
  evangelicalCharityAct := cigpEvangelicalCharityAct
  selfishRejectionAct := cigpSelfishRejectionAct
  clusterNodes := FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjChurchPlanNodes
  imageryAnchors := FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjChurchPlanImageryAnchors
  meaningModeActive := fun
    | .liturgicalEucharisticAssembly =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.ChurchMeaningMode.liturgicalEucharisticAssembly ≠
          .universalWorldwideCommunity
    | .localBelievingCommunity =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.ChurchMeaningMode.localBelievingCommunity ≠
          .universalWorldwideCommunity
    | .universalWorldwideCommunity =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.ChurchMeaningMode.universalWorldwideCommunity ≠
          .liturgicalEucharisticAssembly
  stageRealized := fun
    | .prefiguredFromCreation =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.prefiguredFromCreation ≠
          .perfectedInHeavenlyGlory
    | .preparedInIsraelOldCovenant =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.preparedInIsraelOldCovenant ≠
          .perfectedInHeavenlyGlory
    | .institutedInLastAgeBySon =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.institutedInLastAgeBySon ≠
          .perfectedInHeavenlyGlory
    | .manifestedAtPentecostOutpouring =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.manifestedAtPentecostOutpouring ≠
          .perfectedInHeavenlyGlory
    | .perfectedInHeavenlyGlory =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.perfectedInHeavenlyGlory ≠
          .prefiguredFromCreation
  polarityPresent := fun
    | .hierarchicalSocietyAndMysticalBody =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialPolarityPair.hierarchicalSocietyAndMysticalBody ≠
          .earthlyPilgrimAndHeavenlyRiches
    | .visibleSocietyAndSpiritualCommunity =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialPolarityPair.visibleSocietyAndSpiritualCommunity ≠
          .earthlyPilgrimAndHeavenlyRiches
    | .earthlyPilgrimAndHeavenlyRiches =>
        FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialPolarityPair.earthlyPilgrimAndHeavenlyRiches ≠
          .hierarchicalSocietyAndMysticalBody
  councilGatheredInHolySpirit := Ω₀.hypostaticUnion.isCanonical = true
  lightOfChristShinesVisiblyFromChurch :=
    Ω₀.hypostaticUnion.divineSpec.consubstantialWithFather = true
  ecclesiologyDependsWhollyOnChristology := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  moonReflectsSunAnalogy := creatorEnt ≠ humanEnt
  ecclesiologyDependsWhollyOnPneumatology :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  spiritSourceAndGiverOfHoliness := Ω₀.grace.indwellingTrinity = true
  churchPlaceWhereSpiritFlourishes := Ω₀.grace.gratuitouslyGiven = true
  fourMarksInseparableFromTriuneFaith := Ω₀.ecclesial.marks.allFourHold = true
  avoidsConfusingCreatorWithWork :=
    Ω₀.analogical.isCreator creatorEnt ∧ Ω₀.analogical.isCreature humanEnt
  attributesAllEcclesialGiftsToDivineGoodness := Ω₀.analogical.analogicallyGood creatorEnt
  ekklesiaMeansConvocation := Ω₀.ecclesial.marks.isOne = true
  ekklesiaSinaiAssemblyHeir := Ω₀.ecclesial.marks.isCatholic = true
  callsTogetherPeopleFromEarthsEnds := Ω₀.ecclesial.marks.isCatholic = true
  kyriakeMeansBelongingToLord := Ω₀.ecclesial.marks.isApostolic = true
  drawsLifeFromWordAndChristBody := cigpLiturgicalEucharistCfg.isFruitful = true
  soHerselfBecomesChristsBody := cigpLiturgicalEucharistCfg.isValid = true
  otPeopleImagesCenteredOnChristAsHeadOfBody :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjPa753.node.cccId = 753
  sheepfoldSoleGatewayGoodShepherd :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjPa754.node.cccId = 754
  cultivatedOliveTreeReconciliationAndTrueVine :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjPa755.node.cccId = 755
  buildingCornerstoneTempleAndNewJerusalem :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjPa756.node.cccId = 756
  heavenlyMotherAndSpotlessSpouseNourished :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjPa757.node.cccId = 757
  trinitarianOriginAndHistoricalMeditation :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjPa758.node.cccId = 758
  callsAllInSonIntoHolyChurch := Ω₀.life.isActive = true
  worldCreatedForSakeOfChurch := Ω₀.creationGoodness.isCanonical = true
  churchIsGoalOfAllThings := Ω₀.creationGoodness.everyCreatedNatureGood = true
  angelsFallAndHumanSinPermittedForLoveAndPower := Ω₀.privatio.providenceDrawsGoodFromEvil = true
  godWillCreationWorldAndIntentionSalvationChurch := Ω₀.creationGoodness.orderedByDivineWisdom = true
  gatheringCountersSinProvokedChaos := Ω₀.privatio.godIsAuthorOfMoralEvil = false
  hiddenReunificationAcrossAllNations := Ω₀.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true
  righteousFearingGodAcceptableInEveryNation :=
    Ω₀.ecclesial.invincibleIgnoranceSalvationNotForeclosed = true
  remotePreparationInAbrahamCall :=
    FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.preparedInIsraelOldCovenant ≠
      .prefiguredFromCreation
  immediatePreparationInIsraelElection :=
    FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.preparedInIsraelOldCovenant ≠
      .institutedInLastAgeBySon
  israelSignOfAllNationsGathering :=
    FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.preparedInIsraelOldCovenant ≠
      .manifestedAtPentecostOutpouring
  prophetsDenounceInfidelityAndAnnounceNewCovenant :=
    FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.preparedInIsraelOldCovenant ≠
      .perfectedInHeavenlyGlory
  christInstitutedNewEternalCovenant :=
    FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialHistoryStage.institutedInLastAgeBySon ≠
      .prefiguredFromCreation
  sonAccomplishesFathersPlanByPreachingReign := Ω₀.hypostaticUnion.actsAttributedToSonPerson = true
  churchIsReignOfChristAlreadyInMystery := Ω₀.hypostaticUnion.isCanonical = true
  kingdomShinesInWordWorksAndPresence := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  littleFlockGivenNewActingWayAndPrayer := cigpEvangelicalCharityAct.evaluateObjective = .morallyGood
  twelveRepresentIsraelAndFoundationStones := Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  twelveShareMissionPowerAndLot :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  bornFromCrossSelfGivingAndPiercedSide := cigpCrossEucharistCfg.isValid = true
  bloodAndWaterAndNewEveSideTypology := cigpCrossEucharistCfg.isFruitful = true
  pentecostSpiritSanctifiesAndDisplaysChurch :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  intrinsicallyMissionaryConvocationToNations := Ω₀.ecclesial.marks.isCatholic = true
  spiritDirectsViaHierarchicAndCharismaticGifts := Ω₀.ecclesial.marks.isApostolic = true
  seedAndBeginningOfKingdomOnEarth := Ω₀.eschatology.generalTiming = .generalFinalAtParousia
  faithfulObservanceOfCharityHumilitySelfDenial := Ω₀.cooperation.isAuthenticMerit = true
  perfectedInHeavenAtGloriousReturnAfterGreatTrials := Ω₀.eschatology.newHeavensAndNewEarth = true
  pilgrimExileAmidstPersecutionsAndConsolations := Ω₀.eschatology.particularTiming = .particularAtDeath
  allJustFromAbelToLastElectGathered := Ω₀.eschatology.generalTiming = .generalFinalAtParousia
  inHistoryYetTranscendsHistorySeenByFaith :=
    FormalCCC.BlindA.Pillar1.ChurchInGodsPlan.EcclesialPolarityPair.earthlyPilgrimAndHeavenlyRiches ≠
      .visibleSocietyAndSpiritualCommunity
  fourfoldSubordinationHumanVisibleActionPresent := Ω₀.hypostaticUnion.isCanonical = true
  humilitySublimityDoxologyPraise :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjNode771.secondaryRegisters = [.R4_PASTORAL]
  fulfillsChristMysteryAndNuptialUnion := Ω₀.hypostaticUnion.withoutDivision = true
  loveNeverEndsGovernsSacramentalMeans := cigpEvangelicalCharityAct.isIntegralGood = true
  structureOrderedToHolinessMarianPrecedesPetrine :=
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.adjNode773.secondaryRegisters = [.R4_PASTORAL]
  mysteriumAndSacramentumRootedInChrist := true = true
  churchAnalogicallyCalledSacramentContainingGrace := true = true
  signAndInstrumentOfDivineUnionAndHumanUnity := Ω₀.ecclesial.marks.isOne = true
  universalSacramentManifestingGodsLovePlan := Ω₀.ecclesial.marks.isCatholic = true
  humanRaceDestinedAsOnePeopleBodyAndTemple := Ω₀.creationGoodness.everyCreatedNatureGood = true
  wordConvokesPeopleAndNourishedByChristsBody :=
    cigpLiturgicalEucharistCfg.sacrament = .eucharist ∧ cigpLiturgicalEucharistCfg.isValid = true
  resurrectionFulfillmentAndRev14_4Assembly :=
    Ω₀.eschatology.generalTiming = .generalFinalAtParousia ∧
    Ω₀.eschatology.newHeavensAndNewEarth = true
  fullEschatologicalCanonProp := Ω₀.eschatology.isCanonical = true
  fullEcclesialCanonProp := Ω₀.ecclesial.isCanonical = true

/-- Proof that `mChurchInGodsPlan` satisfies `CanonicalChurchInGodsPlanBody`. -/
theorem mChurchInGodsPlan_body :
    FormalCCC.Adjudicated.Pillar1.ChurchInGodsPlan.CanonicalChurchInGodsPlanBody
      mChurchInGodsPlan where
  nodesMatchStructure := rfl
  article9CredalFrame748_750 :=
    ⟨rfl, rfl, rfl, canonicalHypostasis_distinct.2.2.symm, canonicalHypostasis_distinct.2.1.symm,
     rfl, rfl, rfl, creatorEnt_ne_humanEnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     creatorEnt_isCreator, humanEnt_isCreature, secondEnt_isCreature,
     trivial, humanEnt_ne_secondEnt,
     ⟨creatorEnt_isCreator, humanEnt_isCreature⟩, trivial⟩
  etymologyAndModes751_752 :=
    ⟨rfl, rfl, rfl, rfl,
     (fun m => by cases m <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact753_758 :=
    ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  eternalPlanAndCovenant759_762 :=
    ⟨rfl, rfl, rfl, rfl,
     (fun s => by cases s <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl,
     trivial, Or.inl rfl,
     trivial, trivial, Or.inl rfl,
     trivial, trivial, Or.inr rfl,
     rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  institutionAndPilgrimage763_769 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mysteryAndSacrament770_776 :=
    ⟨(by intro h; cases h),
     (fun p => by cases p <;> intro h <;> cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl,
     (fun k => by cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩),
     rfl, rfl, rfl⟩

/-! ## Section 3: `ChurchBodyAndTemple` (`P1_25`, CCC 781..810) -/

private def cbtShepherdMinister : SacramentalMinister where
  role := .bishop
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

private def cbtBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def cbtEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWine" "eucharisticUnion" false
private def cbtConfirmationCfg : SacramentalConfig :=
  mkSacramentCfg .confirmation .bishop "chrism" "spiritAnointing" false
private def cbtCharityNewLawAct : MoralAct :=
  mkGoodAct "christlikeCharityNewLaw" "buildPeopleOfGod" "newCovenantLaw"
private def cbtRoyalServiceAct : MoralAct :=
  mkGoodAct "royalServiceToPoorAndSuffering" "serveChristInPoor" "kinglyPriesthood"
private def cbtPureConscienceDevotionAct : MoralAct :=
  mkGoodAct "selfMasteryPureConscience" "heartAltarOffering" "interiorFreedom"
private def cbtSelfIndulgentNeglectAct : MoralAct :=
  mkEvilAct "selfIndulgentNeglectOfWeak" "selfishDomination" "abdicatedService" false true
private def cbtFraternalSolidarityAct : MoralAct :=
  mkGoodAct "mutualBodySolidarity" "shareJoyAndSuffering" "mysticalBody"
private def cbtCharitableSubmittedCharismAct : MoralAct :=
  mkGoodAct "charitableSubmittedCharism" "edifyChurchInLove" "pastoralOrder"
private def cbtNonCharitableCharismAct : MoralAct :=
  mkEvilAct "nonCharitableCharismDisplay" "vainglory" "unmeasuredZeal" true false
private def cbtUnsubmittedCharismAct : MoralAct :=
  mkEvilAct "unsubmittedAutonomousCharism" "defyShepherds" "factionalAutonomy" false true
private def cbtExtinguishingSpiritAct : MoralAct :=
  mkEvilAct "extinguishingAuthenticSpirit" "suppressGenuineGift" "abusedOversight" false true

/-- Shared-universe instantiation of `CanonicalChurchBodyAndTempleModel` over `Ω₀`. -/
def mChurchBodyAndTemple :
    FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple.CanonicalChurchBodyAndTempleModel where
  clusterNodes := FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple.adjChurchBodyAndTempleNodes
  trinity := Ω₀.trinity
  christology := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  eschatology := Ω₀.eschatology
  humanBodySoulTemplate := Ω₀.humanNature
  filialIndwellingGrace := Ω₀.grace
  filialSupernaturalLife := Ω₀.life
  filialDignityFreedom := Ω₀.freedom
  graceCooperation := Ω₀.cooperation
  christBridegroomEntity := creatorEnt
  churchBrideEntity := humanEnt
  faithfulMemberEntity := secondEnt
  CovenantCarrier := CBT_CovenantCarrier
  israelOldCovenant := .israelOld
  christNewCovenant := .christNew
  covenantsDistinct := by intro h; cases h
  covenantStageOf := fun
    | .israelOld => .preparatoryIsraelFigure
    | .christNew => .ratifiedNewCovenantInBlood
  CollectiveCarrier := CBT_CollectiveCarrier
  worldlyPoliticalGroup := .worldlyPolitical
  ecclesialMessianicPeople := .ecclesialMessianic
  collectivesDistinct := by intro h; cases h
  collectiveKindOf := fun
    | .worldlyPolitical => .mundaneHistoricalGroup
    | .ecclesialMessianic => .messianicPeopleOfGod
  MunusCarrier := CBT_MunusCarrier
  priestlyCarrier := .priest
  propheticCarrier := .prophet
  kinglyCarrier := .king
  priestVsProphetDistinct := by intro h; cases h
  prophetVsKingDistinct := by intro h; cases h
  priestVsKingDistinct := by intro h; cases h
  munusKindOf := fun
    | .priest => .priestlyMunus
    | .prophet => .propheticMunus
    | .king => .kinglyMunus
  BridalPartnerCarrier := CBT_BridalCarrier
  bridegroomSubject := .bridegroom
  brideSubject := .bride
  bridalPartnersDistinct := by intro h; cases h
  bridalRoleOf := fun
    | .bridegroom => .christBridegroomHead
    | .bride => .churchSpotlessBrideBody
  CharismCarrier := CBT_CharismCarrier
  extraordinaryCharism := .extraordinary
  humbleCharism := .humble
  charismsDistinct := by intro h; cases h
  charismOrderedToCommonGood := fun _ => true
  CharismClaim := CBT_CharismClaim
  isGenuineSpiritGift := fun c => c = .orderedHealingClaim
  conformsToCharityMeasure := fun c => c = .orderedHealingClaim
  submittedToChurchShepherds := fun c => c = .orderedHealingClaim
  orderedToCommonGood := fun c => c = .orderedHealingClaim
  markHolds := fun mk => mk = mk
  officeParticipated := fun o => o = o
  bodyAspectActive := fun a => a = a
  spiritOperationActive := fun op => op = op
  discernmentRuleOutcome := fun o => o = .authenticCharityOrderedEdification
  baptismCfg := cbtBaptismCfg
  eucharistCfg := cbtEucharistCfg
  confirmationAnointingCfg := cbtConfirmationCfg
  pastoralShepherdMinister := cbtShepherdMinister
  sacramentalChurchIntention := churchIntention
  charityNewLawAct := cbtCharityNewLawAct
  royalServiceAct := cbtRoyalServiceAct
  pureConscienceDevotionAct := cbtPureConscienceDevotionAct
  selfIndulgentNeglectAct := cbtSelfIndulgentNeglectAct
  fraternalSolidarityAct := cbtFraternalSolidarityAct
  charitableSubmittedCharismAct := cbtCharitableSubmittedCharismAct
  nonCharitableCharismAct := cbtNonCharitableCharismAct
  unsubmittedCharismAct := cbtUnsubmittedCharismAct
  extinguishingSpiritAct := cbtExtinguishingSpiritAct
  universalAcceptableFearAndRightAction :=
    CBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  savedAsOrderedPeopleNotIsolatedIndividuals :=
    CBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  israelCovenantPreparesSpiritNewCovenant :=
    CBT_CovenantCarrier.israelOld ≠ .christNew
  onePeopleFromJewAndGentileInSpiritNotFlesh :=
    CanonicalDivineHypostasis.holySpirit ≠ .father
  godPropertyOfNoSingleNation :=
    CBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  chosenRaceRoyalPriesthoodHolyNation := CBT_MunusCarrier.priest ≠ .king
  entryByFaithAndWaterSpiritRebirthNotPhysicalBirth := cbtBaptismCfg.isValid = true
  christAnointedHeadFlowsSpiritIntoMessianicBody :=
    CanonicalDivineHypostasis.son ≠ .holySpirit
  statusOfFilialDignityFreedomAndHeartTemple := Ω₀.life.isActive = true
  newLawOfSpiritCommandsChristlikeCharity := cbtCharityNewLawAct.evaluateObjective = .morallyGood
  missionAsSaltLightAndSureSeedForHumanity :=
    CBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  destinyBegunKingdomPerfectedAtEndOfTime := Ω₀.eschatology.newHeavensAndNewEarth = true
  christAnointedPriestProphetAndKingByFather := CBT_MunusCarrier.priest ≠ .prophet
  missionAndServiceResponsibilitiesFlow := CBT_MunusCarrier.prophet ≠ .king
  baptismalFaithEntryConfersUniquePriestlyVocation :=
    (evaluateSacrament cbtBaptismCfg).character.indelible = true
  consecratedSpiritualHouseDistinctFromMinisterial := MinisterialRole.priest ≠ .layOrUnbaptized
  propheticSensusFideiLayAndClergyAdhesion :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  witnessesAndDeepensFaithInWorld :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.MessianicOffice.propheticOffice ≠ .royalOffice
  christExercisesKingshipByCrossResurrectionService :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.MessianicOffice.royalOffice ≠ .priestlyOffice
  christianReigningMeansServingPoorAndSuffering := cbtRoyalServiceAct.evaluateObjective = .morallyGood
  selfMasteryInObedienceAndPureConscienceHeartAltar :=
    cbtPureConscienceDevotionAct.evaluateObjective = .morallyGood
  associatesDisciplesWithMissionJoySuffering :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.BodyOfChristAspect.unityAndDiversityOfMembers ≠
      .christHeadOfBody
  vineBranchesAndEucharisticAbiding :=
    FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.BodyMysticalAspect.memberMutualUnityInChrist ≠
      .christHeadshipPreeminence
  realBodyAndBloodEucharisticCommunion := cbtEucharistCfg.isValid = true
  ascensionPromiseAndSpiritIntensifyCommunion := CanonicalDivineHypostasis.son ≠ .holySpirit
  mysticallyConstitutesNationsAsHisBody :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  bodyComparisonUnitesInChristNotMerelyAroundHim :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.BodyOfChristAspect.unityAndDiversityOfMembers ≠
      .churchBrideOfChrist
  sacramentsUniteReallyWithPassionAndGlory :=
    cbtBaptismCfg.isValid = true ∧ cbtEucharistCfg.isValid = true
  baptismUnitesDeathResurrectionEucharistBuildsCommunion := SacramentKind.baptism ≠ .eucharist
  bodyUnityPreservesDiversityAndMinistries :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.BodyOfChristAspect.unityAndDiversityOfMembers ≠
      .christHeadOfBody
  mysticalUnityStimulatesMutualCharity := cbtFraternalSolidarityAct.evaluateObjective = .morallyGood
  baptismalBodyTriumphsOverHumanDivisions :=
    CanonicalCommunity.catholicChurch ≠ .separatedCommunity
  christPreeminentHeadOfCreationAndChurch := creatorEnt ≠ humanEnt
  christExtendsReignOverAllThingsThroughChurch :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.BodyOfChristAspect.christHeadOfBody ≠
      .churchBrideOfChrist
  membersConformToChristSufferingAndGlory := Ω₀.cooperation.isAuthenticMerit = true
  christProvidesGrowthGiftsWithinBody :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.BodyOfChristAspect.christHeadOfBody ≠
      .unityAndDiversityOfMembers
  christusTotusHeadAndMembersOneMysticalPerson := CBT_BridalCarrier.bridegroom ≠ .bride
  unityImpliesPersonalDistinctionBridegroomAndBride := creatorEnt ≠ humanEnt
  everlastingCovenantExPersonaCapitisEtCorporis := CBT_BridalCarrier.bride ≠ .bridegroom
  spiritIsSoulOfMysticalBodyAndLivingTemple :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  whereChurchIsSpiritAndEveryGraceAre := Ω₀.ecclesial.catholicChurch = .catholicChurch
  spiritPrincipleOfVitalSavingAction :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.SpiritOperationKind.godsWordBuildingUp ≠
      .specialGracesCharisms
  buildsBodyViaWordBaptismSacramentsGraceVirtues :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.SpiritOperationKind.baptismFormingBody ≠
      .virtuesForGoodAction
  specialGracesCharismsFitFaithfulForRenewal := CBT_CharismCarrier.extraordinary ≠ .humble
  charismsOrderedToChurchBuildingAndWorldNeeds :=
    CBT_CharismClaim.orderedHealingClaim ≠ .autonomousSelfSeekingClaim
  charismsAcceptedWithGratitudeUnderCharityMeasure :=
    cbtCharitableSubmittedCharismAct.evaluateObjective = .morallyGood
  discernmentNecessaryNoneExemptFromShepherds := cbtShepherdMinister.role = .bishop
  shepherdsTestAllWithoutExtinguishingSpirit :=
    FormalCCC.BlindB.Pillar1.ChurchBodyAndTemple.CharismDiscernmentOutcome.authenticCharityOrderedEdification ≠
      .extinguishingSpiritRejection
  titus2_14RedemptionFromAllIniquity := CBT_CovenantCarrier.christNew ≠ .israelOld
  lg13AndAg1UniversalFamilyCall :=
    CBT_CollectiveCarrier.ecclesialMessianic ≠ .worldlyPolitical
  eucharisticPreeminenceAboveAllSacraments := SacramentKind.eucharist ≠ .baptism
  solidarityWithPersecutedMembers :=
    cbtFraternalSolidarityAct.evaluateObjective = .morallyGood ∧
    cbtRoyalServiceAct.evaluateObjective = .morallyGood
  prepositionalReciprocityForAndWithHer :=
    FormalCCC.BlindA.Pillar1.ChurchBodyAndTemple.BodyOfChristAspect.christHeadOfBody ≠
      .churchBrideOfChrist
  purifiedByHisBlood := CBT_CovenantCarrier.christNew ≠ .israelOld
  fruitfulMotherOfGodsChildren := CBT_BridalCarrier.bride ≠ .bridegroom
  cyprianLg4TrinitarianUnityGrounding :=
    CanonicalDivineHypostasis.father ≠ .son ∧ CanonicalDivineHypostasis.son ≠ .holySpirit

/-- Proof that `mChurchBodyAndTemple` satisfies `CanonicalChurchBodyAndTempleBody`. -/
theorem mChurchBodyAndTemple_body :
    FormalCCC.Adjudicated.Pillar1.ChurchBodyAndTemple.CanonicalChurchBodyAndTempleBody
      mChurchBodyAndTemple where
  nodesExact := rfl
  kernelCoherence := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  peopleOfGodDoctrine :=
    ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     canonicalHypostasis_distinct.2.2.symm, rfl, rfl, (fun _ => rfl),
     (by intro h; cases h), (by intro h; cases h), rfl, canonicalHypostasis_distinct.2.1,
     rfl, rfl, (by intro h; cases h), rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, (by intro h; cases h), (fun _ => rfl), rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl, (by intro h; cases h), rfl, (by intro h; cases h),
     rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  bodyOfChristDoctrine :=
    ⟨(by intro h; cases h), (by intro h; cases h), rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.2.1, rfl, rfl, (by intro h; cases h), (fun _ => rfl),
     ⟨rfl, rfl⟩, (by intro h; cases h), (by intro h; cases h), rfl, (by intro h; cases h),
     rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h), rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), creatorEnt_isCreator, humanEnt_isCreature, secondEnt_isCreature,
     trivial, humanEnt_ne_secondEnt, rfl, rfl⟩
  templeOfSpiritDoctrine :=
    ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (fun _ => rfl), rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, rfl,
     (fun _ hc => ⟨hc, hc, hc⟩), rfl, (by intro h; cases h), rfl,
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 4: `FourMarksOfChurch` (`P1_26`, CCC 811..870) -/

private def fmUnityBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def fmUnityEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWine" "eucharisticUnity" false
private def fmUnityOrdersCfg : SacramentalConfig :=
  mkSacramentCfg .holyOrders .bishop "layingOnOfHands" "apostolicOrders" false
private def fmSeparatedBaptismCfg : SacramentalConfig :=
  mkSacramentCfg .baptism .deacon "water" "separatedBaptism" true
private def fmSaintsHopeEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWine" "saintsCommunion" false
private def fmApostolateEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWine" "apostolicEucharist" false
private def fmLocalEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .bishop "breadAndWine" "localAssembly" false
private def fmParticularOrdersCfg : SacramentalConfig :=
  mkSacramentCfg .holyOrders .bishop "layingOnOfHands" "diocesanEpiscopacy" false
private def fmApostolicOrdersCfg : SacramentalConfig :=
  mkSacramentCfg .holyOrders .bishop "layingOnOfHands" "apostolicSuccession" false
private def fmFullCommunionBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def fmNonCatholicBaptismCfg : SacramentalConfig :=
  mkSacramentCfg .baptism .deacon "water" "nonCatholicBaptism" true
private def fmGreatCommissionBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def fmImplicitDesireGrace : ExtraordinaryGraceWitness where
  mode := .implicitDesire
  isSacrament := false
  confersFruitsOfBaptism := true
  imprintsCharacter := false
  divineFreedomNotBound := true
private def fmSinfulDivisionAct : MoralAct :=
  mkEvilAct "culpableEcclesialRupture" "breakCommunion" "historicalRift" false true .context
private def fmBornIntoSeparationAct : MoralAct :=
  mkEvilAct "materialSeparationFromBirth" "inheritFamilyTradition" "postReformationBirth"
    true false .context
private def fmEcumenicalRenewalAct : MoralAct :=
  mkGoodAct "ecumenicalConversionAndPrayer" "seekVisibleUnity" "spiritualEcumenism"
private def fmUniversalHolinessAct : MoralAct :=
  mkGoodAct "charityPerfectionInVocation" "growInHoliness" "universalCall"
private def fmPenanceRenewalAct : MoralAct :=
  mkGoodAct "ecclesialPenanceAndRenewal" "purifyPilgrimMembers" "ongoingConversion"
private def fmInBodyWithoutCharityAct : MoralAct :=
  mkEvilAct "visibleIncorporationWithoutCharity" "withholdPerseveringLove" "nominalBelonging"
    false true .context
private def fmIdolatryErrorAct : MoralAct :=
  mkEvilAct "creatureIdolatryError" "substituteCreatureForGod" "fallenReasoning" false true .context
private def fmKnowingRefusalAct : MoralAct :=
  mkEvilAct "knowingRefusalToEnterChurch" "rejectKnownSalvation" "obstinateRefusal"
    false true .context
private def fmInculpableIgnoranceSeekerAct : MoralAct :=
  mkGoodAct "sincereConscienceUnderGrace" "seekUnknownGod" "inculpableIgnorance"
    invincibleConscience false
private def fmEvangelizeObligationAct : MoralAct :=
  mkGoodAct "proclaimGospelToAllNations" "fulfillGreatCommission" "missionaryDuty"
private def fmMissionaryCharityUrgeAct : MoralAct :=
  mkGoodAct "loveImpelsTruthWitness" "shareTrinitarianCommunion" "salvificWill"
private def fmPilgrimCrossPenanceAct : MoralAct :=
  mkGoodAct "pilgrimCrossAndPenance" "overcomeHumanWeakness" "kenoticWay"
private def fmRespectfulDialogueAct : MoralAct :=
  mkGoodAct "respectfulGospelDialogue" "discernPraeparatioAndPurifyError" "interreligiousWitness"
private def fmLayApostolateAct : MoralAct :=
  mkGoodAct "baptizedBodyApostolate" "leavenWorldWithChrist" "universalSending"

/-- Shared-universe instantiation of `CanonicalFourMarksOfChurchModel` over `Ω₀`. -/
def mFourMarks :
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.CanonicalFourMarksOfChurchModel where
  clusterNodes := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjFourMarksNodes
  r4Anchors := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjFourMarksPastoralAnchors
  pa822 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa822
  pa826 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa826
  pa828 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa828
  pa852 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa852
  pa853 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa853
  pa854 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa854
  pa855 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa855
  pa856 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa856
  pa864 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa864
  typo822 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjTypo822
  typo826 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjTypo826
  typo864 := FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjTypo864
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  creatureProfile := Ω₀.creature
  divineHolinessSource := creatorEnt
  pilgrimMemberSubject := humanEnt
  christology := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  humanConscience := invincibleConscience
  invincibleIgnoranceGrace := Ω₀.grace
  baptizedGraceLife := Ω₀.life
  ecumenicalHopeLife := Ω₀.life
  charityHeartLife := Ω₀.life
  missionFreedom := Ω₀.freedom
  apostolicCooperation := Ω₀.cooperation
  MarkCarrier := FM_MarkCarrier
  oneCarrier := .one
  holyCarrier := .holy
  catholicCarrier := .catholic
  apostolicCarrier := .apostolic
  marksDistinct := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  CommunionTierCarrier := FM_TierCarrier
  catholicFullTier := .catholicFull
  baptizedImperfectTier := .baptizedImperfect
  jewishCovenantTier := .jewishCovenant
  islamicAbrahamicTier := .islamicAbrahamic
  otherReligionsTier := .otherReligions
  tiersPairwiseDistinct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  tierKindOf := fun
    | .catholicFull => .catholicFullIncorporation
    | .baptizedImperfect => .baptizedImperfectCommunion
    | .jewishCovenant => .jewishIrrevocableCovenant
    | .islamicAbrahamic => .islamicAbrahamicAdoration
    | .otherReligions => .otherReligionsSeekingUnknownGod
  ParticularChurchCarrier := FM_SeeCarrier
  romanSee := .romanSee
  dioceseSee := .dioceseSee
  seesDistinct := by intro h; cases h
  ApostolicAspectCarrier := FM_ApostolicCarrier
  uniqueEyewitnessFoundation := .eyewitnessStone
  transmissibleBishopOffice := .bishopSuccessor
  universalLaityApostolate := .laityApostle
  apostolicAspectsDistinct := by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  apostolicKindOf := fun
    | .eyewitnessStone => .nonTransmissibleWitnessFoundation
    | .bishopSuccessor => .transmissiblePastoralSuccession
    | .laityApostle => .universalBaptismalApostolate
  SalvationCaseCarrier := FM_SalvationCaseCarrier
  knowingRefusalCase := .knowingRefusal
  inculpableSeekingCase := .inculpableSeeking
  salvationCasesDistinct := by intro h; cases h
  salvationCaseKindOf := fun
    | .knowingRefusal => .explicitRefusalWhileKnowing
    | .inculpableSeeking => .inculpableIgnoranceSincereSeeking
  noteActive := fun n => n = n
  unityBondActive := fun b => b = b
  ruptureDistinguished := fun r => r = r
  ecumenicalDuty := fun q => q = q
  sanctityModeActive := fun m => m = m
  catholicitySenseHolds := fun s => s = s
  circleRelated := fun c => c = c
  eensReadingHeld := fun r => r = .positiveChristBodyMediation
  apostolicDimensionActive := fun d => d = d
  apostolicAspectActive := fun a => a = a
  unityBaptismCfg := fmUnityBaptismCfg
  unityEucharistCfg := fmUnityEucharistCfg
  unityOrdersCfg := fmUnityOrdersCfg
  separatedBaptismCfg := fmSeparatedBaptismCfg
  saintsHopeEucharistCfg := fmSaintsHopeEucharistCfg
  apostolateEucharistCfg := fmApostolateEucharistCfg
  localEucharistCfg := fmLocalEucharistCfg
  particularBishopOrdersCfg := fmParticularOrdersCfg
  apostolicOrdersCfg := fmApostolicOrdersCfg
  fullCommunionBaptismCfg := fmFullCommunionBaptismCfg
  nonCatholicBaptismCfg := fmNonCatholicBaptismCfg
  greatCommissionBaptismCfg := fmGreatCommissionBaptismCfg
  sacramentalChurchIntention := churchIntention
  implicitDesireGrace := fmImplicitDesireGrace
  sinfulDivisionAct := fmSinfulDivisionAct
  bornIntoSeparationAct := fmBornIntoSeparationAct
  ecumenicalRenewalAct := fmEcumenicalRenewalAct
  universalHolinessAct := fmUniversalHolinessAct
  penanceRenewalAct := fmPenanceRenewalAct
  inBodyWithoutCharityAct := fmInBodyWithoutCharityAct
  idolatryErrorAct := fmIdolatryErrorAct
  knowingRefusalAct := fmKnowingRefusalAct
  inculpableIgnoranceSeekerAct := fmInculpableIgnoranceSeekerAct
  evangelizeObligationAct := fmEvangelizeObligationAct
  missionaryCharityUrgeAct := fmMissionaryCharityUrgeAct
  pilgrimCrossPenanceAct := fmPilgrimCrossPenanceAct
  respectfulDialogueAct := fmRespectfulDialogueAct
  layApostolateAct := fmLayApostolateAct
  fourMarksInseparableAndChristGivenThroughSpirit := FM_MarkCarrier.one ≠ .apostolic
  marksNotSelfDerivedCalledToRealize := FM_MarkCarrier.holy ≠ .catholic
  faithDiscernsOriginReasonSeesCredibilitySign := FM_MarkCarrier.catholic ≠ .apostolic
  kingdomAlreadyPresentAndGrowingTowardParousia := Ω₀.eschatology.isCanonical = true
  ultimateIdentityOfFourMarksInEschatologicalKingdom := Ω₀.eschatology.newHeavensAndNewEarth = true
  unityRootedInTrinityCrossAndSpiritSoul := CanonicalDivineHypostasis.father ≠ .son
  unityEssentialToChurch :=
    FormalCCC.BlindB.Pillar1.FourMarksOfChurch.EcclesialUnityBondKind.charitySupremeBond ≠
      .apostolicSuccessionOrders
  richDiversityCompatibleWithUnity := FM_SeeCarrier.romanSee ≠ .dioceseSee
  sinConstantlyThreatensUnity :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.UnityRuptureKind.schism ≠ .heresy
  soleChurchEntrustedToPeterSubsistsInCatholicChurch :=
    CanonicalCommunity.catholicChurch ≠ .separatedCommunity
  fullnessOfMeansObtainedSolelyThroughCatholicChurch :=
    FM_TierCarrier.catholicFull ≠ .otherReligions
  historicalRiftsInvolvedMutualBlameAndSin := fmSinfulDivisionAct.evaluateObjective = .morallyEvil
  descendantsNotChargedWithSeparationSin :=
    fmBornIntoSeparationAct.evaluateSubjectiveCulpability = .nonImputable
  justifiedByFaithAndBaptismRecognizedAsBrothers := fmSeparatedBaptismCfg.isValid = true
  genuineSanctifyingElementsOutsideVisibleConfines :=
    CanonicalCommunity.separatedCommunity ≠ .catholicChurch
  outsideElementsDerivePowerFromCatholicFullness :=
    Ω₀.ecclesial.elementsDerivePowerFromFullness = true
  indefectibleUnitySubsistsYetCallsForIncrease :=
    JudgmentKind.particularAtDeath ≠ .generalFinalAtParousia
  christHighPriestlyPrayerUrgesUnityRecovery := CanonicalDivineHypostasis.son ≠ .father
  spiritualEcumenismConversionAndCommonPrayerSoul :=
    fmEcumenicalRenewalAct.evaluateObjective = .morallyGood
  unfailingHolinessFromChristBridegroomAndSpirit := creatorEnt ≠ humanEnt
  sanctifiedAndSanctifyingFullnessOfMeans := Ω₀.life.isActive = true
  realYetImperfectEarthlySanctityUniversalCall :=
    fmUniversalHolinessAct.evaluateObjective = .morallyGood
  christSinlessWhileChurchClaspsSinnersInPenance :=
    FormalCCC.BlindB.Pillar1.FourMarksOfChurch.EcclesialSanctityMode.unfailingChristologicalSource ≠
      .pilgrimImperfectPenitent
  wheatAndTaresMixedInMembersUntilEndOfTime := Ω₀.eschatology.particularPrecedesGeneral = true
  evenMinistersAcknowledgeSinfulness := fmPenanceRenewalAct.evaluateObjective = .morallyGood
  inBlessedVirginAlreadyAllHolyPerfection :=
    FormalCCC.BlindB.Pillar1.FourMarksOfChurch.EcclesialSanctityMode.immaculateMarianPerfection ≠
      .pilgrimImperfectPenitent
  fullnessOfFaithSacramentsAndApostolicMinistryPresent :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.CatholicitySense.internalFullnessOfMeans ≠
      .universalHumanMission
  sentToAllHumanityAcrossAllPlacesAndAges :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.CatholicitySense.universalHumanMission ≠
      .internalFullnessOfMeans
  presentInLegitimateLocalEucharisticAssemblies := fmLocalEucharistCfg.isValid = true
  particularChurchInApostolicBishopCommunion := FM_SeeCarrier.dioceseSee ≠ .romanSee
  communionWithRomePresidingInCharityNecessary := FM_SeeCarrier.romanSee ≠ .dioceseSee
  notFederationOfLocalsRichRiteDiversity := Ω₀.ecclesial.universalNotMereFederationOfLocals = true
  fullIncorporationBondsAndCharityPerseverance := fmFullCommunionBaptismCfg.isValid = true
  inBodyNotInHeartFailsSalvation := fmInBodyWithoutCharityAct.evaluateObjective = .morallyEvil
  imperfectCommunionOfBaptizedAndProfoundOrthodoxProximity :=
    FM_TierCarrier.baptizedImperfect ≠ .catholicFull
  jewishPeopleIrrevocableCovenantAndGifts := FM_TierCarrier.jewishCovenant ≠ .otherReligions
  jewishResponseToOldCovenantDistinctFromOtherReligions :=
    FM_TierCarrier.jewishCovenant ≠ .islamicAbrahamic
  christiansAwaitReturnedLordVsHiddenMessiahWait :=
    FM_TierCarrier.jewishCovenant ≠ .catholicFull
  muslimsAcknowledgeCreatorHoldAbrahamicFaith := FM_TierCarrier.islamicAbrahamic ≠ .otherReligions
  commonHumanOriginAndDestinyAcrossAllNations := FM_TierCarrier.otherReligions ≠ .catholicFull
  truthAndGoodnessAsPraeparatioEvangelica :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.ConcentricBelongingCircle.otherTraditions ≠
      .catholicFull
  humanReligiousErrorsDisfigureImagoAndRiskDespair :=
    fmIdolatryErrorAct.evaluateObjective = .morallyEvil
  noahArkPrefiguresChurchReconciledWorld := TypologicalFigureKind.floodArk ≠ .creationWaters
  salvationThroughChristHeadAndChurchBodyViaBaptism :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.EensInterpretation.positiveChristBodyMediation ≠
      .rigoristExclusiveDamnation
  knowingRefusalPrecludesSalvation := fmKnowingRefusalAct.evaluateObjective = .morallyEvil
  inculpableIgnoranceSeekerMayAchieveSalvation :=
    fmInculpableIgnoranceSeekerAct.evaluateObjective = .morallyGood
  hiddenDivineWaysPreserveEvangelizationDutyAndRight :=
    fmEvangelizeObligationAct.evaluateObjective = .morallyGood
  greatCommissionUniversalSacramentAndTriuneBaptism :=
    fmGreatCommissionBaptismCfg.form.trinitarianInvocation = true
  missionOriginatesInEternalTrinitarianLove := CanonicalDivineHypostasis.father ≠ .son
  missionAimShareCommunionOfFatherSonSpirit := CanonicalDivineHypostasis.son ≠ .holySpirit
  universalSalvificWillUrgesTruthProclamation :=
    fmMissionaryCharityUrgeAct.evaluateObjective = .morallyGood
  threefoldApostolicFoundationDepositAndSuccession :=
    FM_ApostolicCarrier.eyewitnessStone ≠ .bishopSuccessor
  twelveApostlesContinueMissionFromFather :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.ApostolicDimension.eyewitnessFoundation ≠
      .episcopalSuccessionGovernance
  mandateAndPowerDerivedSolelyFromChrist :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.ApostolicDimension.faithDepositPreservation ≠
      .eyewitnessFoundation
  uniqueEyewitnessFoundationCannotBeTransmitted :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.ApostolicOfficeAspect.intransmissibleWitness ≠
      .permanentPastoralOffice
  ongoingPastoralMissionAppointedWithProvenSuccessors :=
    FormalCCC.BlindA.Pillar1.FourMarksOfChurch.ApostolicOfficeAspect.permanentPastoralOffice ≠
      .intransmissibleWitness
  permanentPetrineAndEpiscopalDivineInstitution := FM_SeeCarrier.romanSee ≠ .dioceseSee
  hearingOrDespisingBishopsReachesChristAndFather :=
    FM_ApostolicCarrier.bishopSuccessor ≠ .laityApostle
  wholeChurchApostolicViaOriginCommunionAndUniversalSending :=
    FM_ApostolicCarrier.laityApostle ≠ .eyewitnessStone
  everyChristianVocationEntailsBodyApostolate := fmLayApostolateAct.evaluateObjective = .morallyGood
  unityInvolvesClergyAndLaityAlike :=
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa822.node.cccId = 822
  ecumenicalHopeInChristPrayerFatherLoveSpiritPower := Ω₀.life.hope = true
  charityHeartAndMotiveForceOfAllVocations :=
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa826.node.cccId = 826
  canonizedSaintsSourceOfRenewalAndApostolicMeasure :=
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa828.node.cccId = 828
  spiritPrincipalAgentLeadsKenoticMartyrWay :=
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa852.node.cccId = 852
  missionRequiresPatienceInculturationAndDegrees :=
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa854.node.cccId = 854
  christianDivisionsHinderFullCatholicExpression :=
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.adjPa855.node.cccId = 855
  eph4OneHopeOvercomesAllDivisions :=
    CanonicalDivineHypostasis.son ≠ .holySpirit ∧ fmUnityBaptismCfg.isValid = true
  mostHolyGodIsHerAuthor := creatorEnt ≠ humanEnt
  sinlessOneMadeUpOfSinnersParadox :=
    FormalCCC.BlindB.Pillar1.FourMarksOfChurch.EcclesialSanctityMode.unfailingChristologicalSource ≠
      .pilgrimImperfectPenitent
  upheldInfalliblyInTruth := Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true

/-- Proof that `mFourMarks` satisfies `CanonicalFourMarksOfChurchBody`. -/
theorem mFourMarks_body :
    FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch.CanonicalFourMarksOfChurchBody mFourMarks where
  nodesAndAnchorsMatch :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kernelCoherence :=
    ⟨rfl, rfl, rfl, rfl, creatorEnt_isCreator, humanEnt_isCreature, trivial, rfl, rfl, rfl⟩
  notesAndEschatologyLaws :=
    ⟨(by intro h; cases h), rfl, (fun _ => rfl), (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl⟩
  unityAndEcumenismLaws :=
    ⟨canonicalHypostasis_distinct.1, (fun o => by cases o; rfl), rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, canonicalHypostasis_distinct.2.2,
     rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (fun _ => rfl),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), (by intro h; cases h), rfl, rfl, rfl, (fun _ => rfl), rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl, rfl,
     (by intro h; cases h), canonicalHypostasis_distinct.1.symm, (fun _ => rfl), rfl, rfl, rfl, rfl⟩
  holinessLaws :=
    ⟨creatorEnt_ne_humanEnt, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by intro h; cases h)⟩
  catholicityAndMissionLaws :=
    ⟨rfl, rfl, (by intro h; cases h), rfl,
     (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, rfl,
     (by intro h; cases h), rfl, rfl, (fun _ => rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, (by intro h; cases h), rfl, rfl, (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h), rfl, rfl,
     rfl, (fun r hbad heq => by
       cases r <;>
         simp [mFourMarks, FormalCCC.BlindA.Pillar1.FourMarksOfChurch.isOrthodoxEensReading] at hbad heq),
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  apostolicityAndPastoralLaws :=
    ⟨(by intro h; cases h), rfl, rfl, (fun _ => rfl), (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (fun _ => rfl),
     rfl, rfl, rfl, rfl, rfl, (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: `HierarchyLaityConsecrated` (`P1_27`, CCC 871..945) -/

private def hlcBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def hlcHolyOrdersCfg : SacramentalConfig :=
  mkSacramentCfg .holyOrders .bishop "layingOnOfHands" "sacredOrdination" false
private def hlcPenanceCfg : SacramentalConfig :=
  mkSacramentCfg .penance .priest "contritionAndAbsolution" "sacramentalAbsolution" false
private def hlcEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .bishop "breadAndWine" "eucharisticSanctification" false
private def hlcConfirmationCfg : SacramentalConfig :=
  mkSacramentCfg .confirmation .bishop "chrism" "confirmationMissionGrace" false
private def hlcMatrimonyCfg : SacramentalConfig :=
  mkSacramentCfg .matrimony .layOrUnbaptized "conjugalConsent" "marriageGrace" false
private def hlcEmergencySupplyBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .emergencyLayValidBaptism

private def hlcCooperativeBuildingAct : MoralAct :=
  mkGoodAct "cooperateInBuildingChurch" "honorBaptismalEquality" "commonDignity"
private def hlcHumbleServiceAct : MoralAct :=
  mkGoodAct "ministerialServiceInHumility" "serveBrethrenSalvation" "diaconalService"
private def hlcDomineeringAmbitionAct : MoralAct :=
  mkEvilAct "domineeringSelfExaltation" "seekPersonalSupremacy" "abusedPastoralOffice"
private def hlcUniversalSolicitudeAct : MoralAct :=
  mkGoodAct "universalEpiscopalSolicitude" "careForAllChurchesAndPoor" "apostolicCollege"
private def hlcObedienceOfFaithAct : MoralAct :=
  mkGoodAct "adhereWithObedienceOfFaith" "receiveRevealedDogma" "definitiveMagisterium"
private def hlcReligiousAssentAct : MoralAct :=
  mkGoodAct "adhereWithReligiousAssent" "heedOrdinaryTeaching" "nonDefinitiveDoctrine"
private def hlcDoctrinalRejectionAct : MoralAct :=
  mkEvilAct "obstinateDoctrinalRejection" "rejectApostolicTeaching" "schismaticRefusal"
private def hlcPastoralGoverningAct : MoralAct :=
  mkGoodAct "edifyingEpiscopalGovernance" "shepherdParticularChurch" "sacredPower"
private def hlcTemporalOrderingAct : MoralAct :=
  mkGoodAct "orderTemporalOrderToGod" "glorifyCreatorInWorld" "laySecularVocation"
private def hlcParentalEducationAct : MoralAct :=
  mkGoodAct "christianEducationOfChildren" "buildDomesticChurch" "conjugalMission"
private def hlcReverentOpinionAct : MoralAct :=
  mkGoodAct "manifestOpinionWithReverence" "serveEcclesialCommonGood" "faithfulCounsel"
private def hlcIrreverentFactionAct : MoralAct :=
  mkEvilAct "irreverentFactionalContempt" "divideEcclesialUnity" "disrespectfulFaction"
private def hlcRoyalSelfMasteryAct : MoralAct :=
  mkGoodAct "royalSelfAbnegationMastery" "overcomeReignOfSin" "kinglyPriesthood"
private def hlcPassionSlaveryAct : MoralAct :=
  mkEvilAct "capitulateToSinfulPassions" "serveDisorderedDesires" "abdicatedFreedom"
private def hlcInstitutionalReformAct : MoralAct :=
  mkGoodAct "remedySinInducingStructures" "conformSocietyToJustice" "socialApostolate"
private def hlcConscienceHarmonyAct : MoralAct :=
  mkGoodAct "harmonizeCivicAndChurchDuties" "honorDivineDominion" "uprightConscience"
private def hlcCounselFidelityAct : MoralAct :=
  mkGoodAct "professAndKeepCounsels" "followChristClosely" "consecratedState"
private def hlcSecularLeavenAct : MoralAct :=
  mkGoodAct "sanctifyWorldFromWithin" "leavenTemporalAffairs" "secularInstitute"
private def hlcMissionaryObligationAct : MoralAct :=
  mkGoodAct "liveConsecratedMission" "serveUniversalChurch" "missionaryDuty"
private def hlcCounselAbandonmentAct : MoralAct :=
  mkEvilAct "abandonConsecratedBonds" "forsakeTotalDedication" "brokenCommitment"

/-- Shared-universe instantiation of `CanonicalHierarchyLaityConsecratedModel` over `Ω₀`. -/
def mHierarchy :
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalHierarchyLaityConsecratedModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  analogical := Ω₀.analogical
  eschatology := Ω₀.eschatology
  baptismCfg := hlcBaptismCfg
  holyOrdersCfg := hlcHolyOrdersCfg
  penanceCfg := hlcPenanceCfg
  eucharistCfg := hlcEucharistCfg
  confirmationCfg := hlcConfirmationCfg
  matrimonyCfg := hlcMatrimonyCfg
  emergencySupplyBaptismCfg := hlcEmergencySupplyBaptismCfg
  faithfulLife := Ω₀.life
  consecratedLifeGift := Ω₀.life
  servantFreedom := Ω₀.freedom
  royalFreedom := Ω₀.freedom
  consecratedFreedom := Ω₀.freedom
  layConscience := Ω₀.conscience
  cooperativeBuildingAct := hlcCooperativeBuildingAct
  humbleServiceAct := hlcHumbleServiceAct
  domineeringAmbitionAct := hlcDomineeringAmbitionAct
  universalSolicitudeAct := hlcUniversalSolicitudeAct
  obedienceOfFaithAct := hlcObedienceOfFaithAct
  religiousAssentAct := hlcReligiousAssentAct
  doctrinalRejectionAct := hlcDoctrinalRejectionAct
  pastoralGoverningAct := hlcPastoralGoverningAct
  temporalOrderingAct := hlcTemporalOrderingAct
  parentalEducationAct := hlcParentalEducationAct
  reverentOpinionAct := hlcReverentOpinionAct
  irreverentFactionAct := hlcIrreverentFactionAct
  royalSelfMasteryAct := hlcRoyalSelfMasteryAct
  passionSlaveryAct := hlcPassionSlaveryAct
  institutionalReformAct := hlcInstitutionalReformAct
  conscienceHarmonyAct := hlcConscienceHarmonyAct
  counselFidelityAct := hlcCounselFidelityAct
  secularLeavenAct := hlcSecularLeavenAct
  missionaryObligationAct := hlcMissionaryObligationAct
  counselAbandonmentAct := hlcCounselAbandonmentAct
  christHeadEntity := creatorEnt
  bishopMinisterEntity := humanEnt
  layFaithfulEntity := secondEnt
  divisionPresent := fun
    | .sacredMinisters =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristifidelesDivision.sacredMinisters ≠
          .layFaithful
    | .layFaithful =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristifidelesDivision.layFaithful ≠
          .sacredMinisters
  consecratedArisesFromDivision := fun
    | .sacredMinisters =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristifidelesDivision.sacredMinisters ≠
          .layFaithful ∧ Ω₀.life.isActive = true
    | .layFaithful =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristifidelesDivision.layFaithful ≠
          .sacredMinisters ∧ Ω₀.life.isActive = true
  faithfulSharesTriuneOffice := fun
    | .priestlyOffice =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristTriuneOffice.priestlyOffice ≠
          .kinglyOffice
    | .propheticOffice =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristTriuneOffice.propheticOffice ≠
          .kinglyOffice
    | .kinglyOffice =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristTriuneOffice.kinglyOffice ≠
          .priestlyOffice
  episcopalMunusEntrusted := fun
    | .teachingMunus =>
        FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalEpiscopalMunus.teachingMunus ≠
          .governingMunus
    | .sanctifyingMunus =>
        FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalEpiscopalMunus.sanctifyingMunus ≠
          .governingMunus
    | .governingMunus =>
        FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalEpiscopalMunus.governingMunus ≠
          .teachingMunus
  ordainedGradeActive := fun
    | .bishop => FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.bishop ≠ .deacon
    | .presbyter =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.presbyter ≠ .deacon
    | .deacon => FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.deacon ≠ .bishop
  actsInPersonaChristiCapitis := fun
    | .bishop => FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.bishop ≠ .deacon
    | .presbyter =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.presbyter ≠ .deacon
    | .deacon => False
  servesInDiaconiaLiturgyWordCharity := fun
    | .deacon => FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.deacon ≠ .bishop
    | _ => False
  requiredAssentFor := fun
    | .papalExCathedraDefinitive => .obedienceOfFaith
    | .conciliarCollegialDefinitive => .obedienceOfFaith
    | .ordinaryNonDefinitive => .religiousAssentOfMindAndWill
  laySharesTriuneOffice := fun
    | .priestlyOffice =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristTriuneOffice.priestlyOffice ≠
          .kinglyOffice
    | .propheticOffice =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristTriuneOffice.propheticOffice ≠
          .kinglyOffice
    | .kinglyOffice =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristTriuneOffice.kinglyOffice ≠
          .priestlyOffice
  laySupplyOfficePermittedInNecessity := fun
    | .ministryOfWord =>
        FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalLaySupplyOffice.ministryOfWord ≠
          .distributeHolyCommunion
    | .presideLiturgicalPrayers =>
        FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalLaySupplyOffice.presideLiturgicalPrayers ≠
          .distributeHolyCommunion
    | .conferBaptism =>
        FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalLaySupplyOffice.conferBaptism ≠
          .distributeHolyCommunion
    | .distributeHolyCommunion =>
        FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalLaySupplyOffice.distributeHolyCommunion ≠
          .ministryOfWord
  counselProfessed := fun
    | .chastityInCelibacy =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.EvangelicalCounselKind.chastityInCelibacy ≠
          .consecratedObedience
    | .evangelicalPoverty =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.EvangelicalCounselKind.evangelicalPoverty ≠
          .consecratedObedience
    | .consecratedObedience =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.EvangelicalCounselKind.consecratedObedience ≠
          .chastityInCelibacy
  formRecognized := fun
    | .eremiticLife =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.eremiticLife ≠
          .societiesOfApostolicLife
    | .consecratedVirginsAndWidows =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.consecratedVirginsAndWidows ≠
          .societiesOfApostolicLife
    | .religiousLife =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.religiousLife ≠
          .societiesOfApostolicLife
    | .secularInstitutes =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.secularInstitutes ≠
          .societiesOfApostolicLife
    | .societiesOfApostolicLife =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.societiesOfApostolicLife ≠
          .eremiticLife
  entersHierarchicalStructure := fun _ => false
  belongsToChurchLifeAndHoliness := fun _ => true
  requiresPublicProfessionOfAllThreeCounsels := fun
    | .religiousLife => true
    | _ => false
  takesReligiousVows := fun
    | .religiousLife => true
    | _ => false
  pa896 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_896
  pa901 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_901
  pa905 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_905
  pa913 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_913
  pa917 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_917
  pa918 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_918
  pa921 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_921
  pa932 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_932
  pa933 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_933
  pa942 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_942
  pa945 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_945
  typo901 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjTypoAnchor_901
  typo917 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjTypoAnchor_917
  typo932 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjTypoAnchor_932
  typo933 := FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjTypoAnchor_933
  pastoralGenreCovered := fun
    | .baptismalTotalSurrenderToGod =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.baptismalTotalSurrenderToGod ≠
          .shepherdCompassionAndIgnatianUnity
    | .shepherdCompassionAndIgnatianUnity =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.shepherdCompassionAndIgnatianUnity ≠
          .baptismalTotalSurrenderToGod
    | .laySpiritualEucharisticOblation =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.laySpiritualEucharisticOblation ≠
          .baptismalTotalSurrenderToGod
    | .layEvangelizingWordAndExample =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.layEvangelizingWordAndExample ≠
          .baptismalTotalSurrenderToGod
    | .layWitnessAndInstrumentSummary =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.layWitnessAndInstrumentSummary ≠
          .baptismalTotalSurrenderToGod
    | .evangelicalTreeOfReligiousFamilies =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.evangelicalTreeOfReligiousFamilies ≠
          .baptismalTotalSurrenderToGod
    | .earlyHermitsAndApprovedFounders =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.earlyHermitsAndApprovedFounders ≠
          .baptismalTotalSurrenderToGod
    | .silentDesertCrucifiedIntimacy =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.silentDesertCrucifiedIntimacy ≠
          .baptismalTotalSurrenderToGod
    | .beatitudesKenoticSignInChurchSacrament =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.beatitudesKenoticSignInChurchSacrament ≠
          .baptismalTotalSurrenderToGod
    | .eschatologicalPreludeOfHeavenlyCity =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.eschatologicalPreludeOfHeavenlyCity ≠
          .baptismalTotalSurrenderToGod
    | .propheticWitnessInHumanCommunity =>
        FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.HierarchyPastoralGenre.propheticWitnessInHumanCommunity ≠
          .baptismalTotalSurrenderToGod
  goodShepherdModelAndIgnatianUnity :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_896.node.cccId = 896
  secularWorksMarriageHardshipsSpiritualSacrifice :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_901.node.cccId = 901
  offeredInEucharistConsecratingWorld := hlcEucharistCfg.isValid = true
  evangelizationOrdinaryWorldWordAndLife :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_905.node.cccId = 905
  spokenProclamationToUnbelieversAndFaithful := Ω₀.freedom.isAuthenticExercise = true
  everyPersonWitnessAndLivingInstrument :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_913.node.cccId = 913
  counselSeedTreeMultipliesHolinessForBody :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_917.node.cccId = 917
  earlyHermitsAndFoundersApprovedByChurch :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_918.node.cccId = 918
  hermitSilencePreachesCrucifiedGlory :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_921.node.cccId = 921
  consecratedKenoticSignAndBeatitudeSpiritForWorld :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_932.node.cccId = 932
  publicOrSecretWitnessPreludesHeavenlyResurrection :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_933.node.cccId = 933
  baptizedCalledToMissionByProperCondition := hlcBaptismCfg.isValid = true
  rebirthEstablishesEqualityOfDignityAndActivity :=
    hlcCooperativeBuildingAct.evaluateObjective = .morallyGood
  willedDiversityServesMissionUnity :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ChristifidelesDivision.sacredMinisters ≠
      .layFaithful
  laityOwnAssignmentInChurchAndWorld := hlcTemporalOrderingAct.evaluateObjective = .morallyGood
  christSourceInstitutedChurchAndOfficesForSalvation := hlcHolyOrdersCfg.isValid = true
  sacredPowerDedicatedToBrethrenSalvation := hlcHumbleServiceAct.evaluateObjective = .morallyGood
  noSelfProclamationSelfMandateOrSelfGrace := hlcHolyOrdersCfg.isLicit = true
  emissaryActsByChristsAuthorityNotMereMember := creatorEnt ≠ humanEnt
  bishopsPriestsActInPersonaChristiCapitis :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.bishop ≠ .deacon
  deaconsDiaconiaInCommunionWithBishopAndPresbyterate :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.OrdainedGrade.deacon ≠ .presbyter
  wordAndGraceNotMinistersOwnGivenForOthers :=
    Ω₀.analogical.isCreator creatorEnt ∧ Ω₀.analogical.isCreature humanEnt
  twelveChosenSentTogetherReflectingTriuneCommunion :=
    Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  bishopInCollegeAndPresbyterInPresbyterium :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  personalCallWitnessAndResponsibilityBeforeSender := hlcPenanceCfg.isValid = true
  ministrySynthesizesPersonalCharacterAndCollegialForm :=
    hlcUniversalSolicitudeAct.evaluateObjective = .morallyGood
  particularCareComplementsUniversalSolicitude :=
    Ω₀.ecclesial.universalNotMereFederationOfLocals = true
  twelvePermanentAssemblyParallelToRomanPontiffAndBishops :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  simonAloneRockKeysShepherdAndCollegeBindingLoosing :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  apostolicPastoralOfficeContinuedUnderPapalPrimacy := Ω₀.ecclesial.marks.isApostolic = true
  popeVisibleUnitySourceOfBishopsAndAllFaithful :=
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity
  popeVicarOfChristUniversalPastorUnhinderedPower :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  collegeHasAuthorityOnlyWithPapalHead :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  collegeSupremeFullPowerRequiresPapalAgreement :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  ecumenicalCouncilRequiresPapalConfirmation :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  collegeExpressesVarietyUniversalityAndFlockUnity := Ω₀.ecclesial.marks.isCatholic = true
  bishopVisibleUnityFoundationInParticularChurch := Ω₀.ecclesial.marks.isOne = true
  bishopRulesOwnChurchAsPortionForWholeMysticalBody :=
    Ω₀.ecclesial.universalNotMereFederationOfLocals = true
  provincesPatriarchatesSynodsAndEpiscopalConferences := Ω₀.ecclesial.isCanonical = true
  bishopsWithPriestsPreachGospelWithChristsAuthority :=
    hlcObedienceOfFaithAct.evaluateObjective = .morallyGood
  christTruthConfersInfallibilityShareAndSensusFidei :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  magisteriumLinkedToCovenantGuaranteesErrorFreeFaith :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  shepherdsEndowedWithInfallibilityCharismInFaithMorals :=
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  definitivePapalAndConciliarInfallibilityWithinRevelation :=
    hlcObedienceOfFaithAct.isIntegralGood = true
  infallibilityExtendsToDepositOfRevelation :=
    Ω₀.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  ordinaryMagisteriumDivineAssistanceForRevelation :=
    hlcReligiousAssentAct.evaluateObjective = .morallyGood
  religiousAssentDistinctYetExtensionOfFaith :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.MagisterialAssentKind.obedienceOfFaith ≠
      .religiousAssentOfMindAndWill
  eucharistCenterOfParticularChurchSanctifyingSteward := hlcEucharistCfg.isValid = true
  sanctifiesByPrayerWordSacramentsAndNonDomineeringExample := hlcEucharistCfg.isFruitful = true
  bishopsVicarsLegatesOfChristGovernByCounselAndPower :=
    hlcPastoralGoverningAct.evaluateObjective = .morallyGood
  properOrdinaryImmediatePowerNotPapalVicars :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  papalUniversalAuthorityConfirmsAndDefendsBishops :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  episcopalPowerExercisedWithWholeChurchUnderPope :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  laityDistinctFromHolyOrdersAndApprovedReligiousState := humanEnt ≠ secondEnt
  laityOwnPartInChurchAndWorldMission := hlcTemporalOrderingAct.isIntegralGood = true
  temporalOrderingAccordingToGodsWillAndCreatorGlory :=
    hlcTemporalOrderingAct.evaluateObjective = .morallyGood
  layInitiativePermeatesSocialPoliticalEconomicSpheres :=
    hlcInstitutionalReformAct.evaluateObjective = .morallyGood
  consciousnessOfBeingChurchUnderPopeAndBishops := Ω₀.ecclesial.catholicChurch = .catholicChurch
  baptismConfirmationApostolateRightDutyAndUrgency := hlcConfirmationCfg.isValid = true
  conjugalChristianSpiritAndChildEducation :=
    hlcMatrimonyCfg.isLicit = true ∧ hlcParentalEducationAct.evaluateObjective = .morallyGood
  permanentAdmissionToLectorAndAcolyteMinistries :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalLaySupplyOffice.ministryOfWord ≠
      .conferBaptism
  propheticSensusFideiAndGraceOfWordForEveryBeliever := hlcConfirmationCfg.isFruitful = true
  catecheticalSacredSciencesAndMediaCollaboration := hlcReverentOpinionAct.isIntegralGood = true
  manifestOpinionToPastorsAndFaithfulWithReverence :=
    hlcReverentOpinionAct.evaluateObjective = .morallyGood
  royalFreedomFromChristsObedienceOvercomesSinReign :=
    hlcRoyalSelfMasteryAct.evaluateObjective = .morallyGood
  remedySinInducingInstitutionsTowardJusticeAndVirtue :=
    hlcInstitutionalReformAct.evaluateObjective = .morallyGood
  charismBasedCooperationInEcclesialService := Ω₀.life.isActive = true
  canonicalCooperationInCouncilsSynodsAndTribunals := hlcConscienceHarmonyAct.isDeliberate = true
  distinguishAndHarmonizeEcclesialCivicDutiesUnderGod :=
    hlcConscienceHarmonyAct.evaluateObjective = .morallyGood
  universalCharityCallEntailsCounselObligationInPermanentState :=
    hlcCounselFidelityAct.evaluateObjective = .morallyGood
  closerFollowingTotalDedicationAndWorldToComeGlory := Ω₀.eschatology.isCanonical = true
  bishopsDiscernGiftsApostolicSeeReservesNewApproval :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true
  eremiticSolitudeSilenceAssiduousPrayerAndPenance :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.eremiticLife ≠
      .religiousLife
  virginsAndWidowsApprovedChastityForKingdom :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.consecratedVirginsAndWidows ≠
      .religiousLife
  consecratioVirginumMysticalBetrothalSacredPersonSign :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjNode923.cccId = 923
  orderOfVirginsPrayerServiceAndSupportAssociations :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.consecratedVirginsAndWidows ≠
      .secularInstitutes
  religiousLifeCanonicalErectionLiturgicalCommonUnionSign :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.religiousLife ≠
      .societiesOfApostolicLife
  religiousLifeGiftFromChurchBridalCharitySign := Ω₀.life.isActive = true
  allReligiousCollaborateWithDiocesanBishopAndMissions :=
    hlcMissionaryObligationAct.isIntegralGood = true
  secularInstitutesStriveInWorldForInnerSanctification :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.secularInstitutes ≠
      .religiousLife
  secularInstitutesCommitBySacredBondsAsLeaven :=
    hlcSecularLeavenAct.evaluateObjective = .morallyGood
  apostolicSocietiesCommonPurposeAndConstitutionsWithoutVows :=
    FormalCCC.BlindA.Pillar1.HierarchyLaityConsecrated.ConsecratedFormKind.societiesOfApostolicLife ≠
      .religiousLife
  totalSurrenderToGodLovedAboveAllAndChurchGood := Ω₀.life.isActive = true
  firstMissionLiveConsecrationAndSpecialMissionaryObligation :=
    hlcMissionaryObligationAct.evaluateObjective = .morallyGood
  cic207DivineInstitutionClericsInLaw :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧ hlcHolyOrdersCfg.isValid = true
  missionToPlantChristsReign :=
    hlcHolyOrdersCfg.isValid = true ∧ hlcObedienceOfFaithAct.evaluateObjective = .morallyGood
  cd2DivineInstitutionAndCareOfSouls :=
    Ω₀.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    hlcPastoralGoverningAct.evaluateObjective = .morallyGood
  bishopsEstablishedByHolySpirit :=
    Ω₀.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true ∧
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  aa2LayApostolateLeavenInWorld :=
    hlcTemporalOrderingAct.evaluateObjective = .morallyGood ∧ hlcConfirmationCfg.isValid = true
  lg40UniversalCallToHolinessAllBaptized :=
    hlcBaptismCfg.isValid = true ∧ hlcConfirmationCfg.isValid = true ∧
    hlcParentalEducationAct.evaluateObjective = .morallyGood
  gs43PropheticWitnessAllCircumstancesHumanCommunity :=
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.adjPastoralAnchor_905.node.cccId = 905 ∧
    hlcConfirmationCfg.isFruitful = true
  publicProfessionTypificationOverAllConsecratedLife :=
    Ω₀.freedom.isAuthenticExercise = true ∧ hlcCounselFidelityAct.evaluateObjective = .morallyGood

/-- Proof that `mHierarchy` satisfies `CanonicalHierarchyLaityConsecratedBody`. -/
theorem mHierarchy_body :
    FormalCCC.Adjudicated.Pillar1.HierarchyLaityConsecrated.CanonicalHierarchyLaityConsecratedBody
      mHierarchy where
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
     creatorEnt_isCreator, humanEnt_isCreature, secondEnt_isCreature,
     trivial, humanEnt_ne_secondEnt,
     ⟨creatorEnt_isCreator, humanEnt_isCreature⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl⟩
  magisteriumDoctrine :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (by intro h; cases h), rfl, (by intro h; cases h), rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  laityDoctrine :=
    ⟨humanEnt_ne_secondEnt,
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

/-! ## Section 6: `CommunionOfSaints` (`P1_28`, CCC 946..962) -/

private def csMkSacramentCfg (k : SacramentKind) (endLbl : String) : SacramentalConfig :=
  match k with
  | .baptism => Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
  | .holyOrders => mkSacramentCfg .holyOrders .bishop "sacramentalSign" endLbl false
  | .eucharist => mkSacramentCfg .eucharist .priest "eucharisticSpecies" endLbl false
  | _ => mkSacramentCfg k .priest "sacramentalSign" endLbl false

private def csBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def csEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "eucharisticSpecies" "ecclesialEucharisticUnity" false
private def csSuffrageEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "eucharisticSpecies" "eucharisticSuffrageForDeceased" false
private def csStewardshipHelpAct : MoralAct :=
  mkGoodAct "stewardshipMaterialAid" "relieveNeighborNeed" "ecclesialStewardship"
private def csSelfishHoardingAct : MoralAct :=
  mkEvilAct "hoardCommonGoods" "excludeNeedyMember" "greedBreach"
private def csCharitableSolidarityAct : MoralAct :=
  mkGoodAct "selflessCharityAct" "buildUpEcclesialBody" "communionCharity"
private def csCommittingSinAct : MoralAct :=
  mkEvilAct "willfulMortalOffense" "injureBodyUnity" "sinfulFracture"

/-- Shared-universe instantiation of `CanonicalCommunionOfSaintsModel` over `Ω₀`. -/
def mCommunionOfSaints :
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.CanonicalCommunionOfSaintsModel where
  ecclesial := Ω₀.ecclesial
  trinity := Ω₀.trinity
  eschatology := Ω₀.eschatology
  analogical := Ω₀.analogical
  christCreatorEntity := creatorEnt
  martyrCreatureEntity := humanEnt
  pilgrimCreatureEntity := secondEnt
  baptismCfg := csBaptismCfg
  eucharistCfg := csEucharistCfg
  suffrageEucharistCfg := csSuffrageEucharistCfg
  sacramentalLinkCfg := fun k => csMkSacramentCfg k "sacramentalBodyBond"
  apostolicLife := Ω₀.life
  charityLife := Ω₀.life
  stewardFreedom := Ω₀.freedom
  stewardshipHelpAct := csStewardshipHelpAct
  selfishHoardingAct := csSelfishHoardingAct
  charitableSolidarityAct := csCharitableSolidarityAct
  committingSinAct := csCommittingSinAct
  goodsDomainHeld := fun
    | .apostolicFaithDeposit =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.SpiritualGoodsSharingDomain.apostolicFaithDeposit ≠
          .charitySolidarity
    | .sacramentalBonds =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.SpiritualGoodsSharingDomain.sacramentalBonds ≠
          .charitySolidarity
    | .spiritualCharisms =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.SpiritualGoodsSharingDomain.spiritualCharisms ≠
          .charitySolidarity
    | .temporalStewardship =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.SpiritualGoodsSharingDomain.temporalStewardship ≠
          .charitySolidarity
    | .charitySolidarity =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.SpiritualGoodsSharingDomain.charitySolidarity ≠
          .apostolicFaithDeposit
  goodsDomainWitness := fun
    | .apostolicFaithDeposit => 0
    | .sacramentalBonds => 1
    | .spiritualCharisms => 2
    | .temporalStewardship => 3
    | .charitySolidarity => 4
  churchStateActive := fun
    | .earthlyPilgrims =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.ChurchEschatologicalState.earthlyPilgrims ≠
          .blessedInHeavenlyGlory
    | .deceasedBeingPurified =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.ChurchEschatologicalState.deceasedBeingPurified ≠
          .blessedInHeavenlyGlory
    | .blessedInHeavenlyGlory =>
        FormalCCC.BlindA.Pillar1.CommunionOfSaints.ChurchEschatologicalState.blessedInHeavenlyGlory ≠
          .earthlyPilgrims
  churchStateWitness := fun
    | .earthlyPilgrims => 0
    | .deceasedBeingPurified => 1
    | .blessedInHeavenlyGlory => 2
  honorModeDistinguished := fun m e =>
    match m with
    | .divineWorshipOfChristSon => e = creatorEnt
    | .fraternalDevotionToMartyrs => e = humanEnt
  pa956 := FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_956
  pa957 := FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_957
  pa959 := FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_959
  heavenlySaintsCloselyUnitedToChristFixChurchHoliness :=
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_956.node.cccId = 956 ∧
    Ω₀.ecclesial.marks.isHoly = true
  heavenlySaintsIntercedeOfferingEarthlyMeritsThroughSoleMediator :=
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_956.node.cccId = 956 ∧
    Ω₀.analogical.isCreator creatorEnt
  heavenlyFraternalConcernHelpsEarthlyWeakness :=
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_956.node.cccId = 956
  memoryCherishedBeyondExampleToStrengthenSpiritUnion :=
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_957.node.cccId = 957 ∧
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  devotionJoinsFaithfulToFountainChrist :=
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_957.node.cccId = 957
  adorationOfGodSonSeparatedFromFraternalImitationOfMartyrs :=
    FormalCCC.BlindA.Pillar1.CommunionOfSaints.SaintsHonorMode.divineWorshipOfChristSon ≠
      .fraternalDevotionToMartyrs
  filialLoveAndTrinitarianPraiseFulfillDeepestVocation :=
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_959.node.cccId = 959 ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son
  creedalExplanationOfHolyCatholicChurchAsAssemblyOfSaints := Ω₀.ecclesial.isCanonical = true
  faithfulFormOneBodyUnderChristHead :=
    Ω₀.ecclesial.isCanonical = true ∧ Ω₀.trinity.ousiaOf Ω₀.trinity.son = Ω₀.trinity.godOusia
  christRichesCommunicatedViaSacraments := csEucharistCfg.isValid = true
  oneSpiritGovernsCommonTreasury := Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  easternSanctaSanctisProclaimedBeforeCommunion := csEucharistCfg.isLicit = true
  sanctiFedByEucharistGrowAndShareKoinoniaInWorld := csEucharistCfg.isFruitful = true
  jerusalemApostolicTeachingFellowshipBreadPrayers :=
    Ω₀.life.isActive = true ∧ Ω₀.life.faith = true
  faithTreasureEnrichedBySharing := Ω₀.life.hope = true
  spiritDistributesCharismsForCommonGood := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  fruitOfAllSacramentsBelongsToAllFaithful :=
    csBaptismCfg.isFruitful = true ∧ csEucharistCfg.isFruitful = true
  temporalGoodsHeldInCommonAsLordsSteward := csStewardshipHelpAct.evaluateObjective = .morallyGood
  readyToAidNeedyAndNeighbors := csStewardshipHelpAct.isIntegralGood = true
  solidarityAcrossLivingAndDead :=
    Ω₀.eschatology.purgatoryAssuredOfSalvation = true ∧ csCharitableSolidarityAct.isIntegralGood = true
  leastCharitableActProfitsAllLivingAndDead :=
    csCharitableSolidarityAct.evaluateObjective = .morallyGood
  everySinHarmsCommunion := csCommittingSinAct.object.isIntrinsicallyDisordered = true
  varyingDegreesShareSameCharityAndPraise :=
    FormalCCC.BlindA.Pillar1.CommunionOfSaints.ChurchEschatologicalState.earthlyPilgrims ≠
      .blessedInHeavenlyGlory
  allInChristFormOneChurch :=
    FormalCCC.BlindA.Pillar1.CommunionOfSaints.ChurchEschatologicalState.deceasedBeingPurified ≠
      .blessedInHeavenlyGlory
  unbrokenUnionReinforcedByGoodsExchange := Ω₀.eschatology.generalRevealsCosmicMeaning = true
  ecclesialSuffragesForDeceasedFromEarliestDays := csSuffrageEucharistCfg.isValid = true
  suffragesHelpDeadAndMakeTheirIntercessionEffective :=
    csSuffrageEucharistCfg.isLicit = true ∧ Ω₀.eschatology.purgatoryDistinctFromHell = true
  eucharistRepresentsAndEffectsUnityLG3 :=
    csEucharistCfg.sacrament = .eucharist ∧ Ω₀.ecclesial.isCanonical = true
  christDiedForAll2Cor5_15 :=
    csCharitableSolidarityAct.evaluateObjective = .morallyGood ∧ Ω₀.trinity.son ≠ Ω₀.trinity.father
  doingAndSufferingInChristBearsFruitForAll :=
    Ω₀.eschatology.purgatoryAssuredOfSalvation = true ∧ csCharitableSolidarityAct.isIntegralGood = true
  mercifulLoveAndSaintsAttentiveCPG30 :=
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.adjPastoralAnchor_956.node.cccId = 956 ∧
    Ω₀.eschatology.purgatoryAssuredOfSalvation = true

/-- Proof that `mCommunionOfSaints` satisfies `CanonicalCommunionOfSaintsBody`. -/
theorem mCommunionOfSaints_body :
    FormalCCC.Adjudicated.Pillar1.CommunionOfSaints.CanonicalCommunionOfSaintsBody
      mCommunionOfSaints where
  spiritualGoodsCommunion :=
    ⟨rfl, rfl, rfl, rfl, rfl,
     canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, rfl,
     rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, rfl, canonicalHypostasis_distinct.2.1,
     (fun d => by cases d <;> intro h <;> cases h),
     (fun d1 d2 hne => by cases d1 <;> cases d2 <;> simp [mCommunionOfSaints] at hne ⊢)⟩
  sacramentalCommunionAndSuffrages :=
    ⟨⟨rfl, rfl⟩,
     (fun k => by cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩),
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩⟩
  deonticStewardshipAndSolidarity :=
    ⟨rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  threeStatesAndWorshipBoundary :=
    ⟨(fun s => by cases s <;> intro h <;> cases h),
     (fun s1 s2 hne => by cases s1 <;> cases s2 <;> simp [mCommunionOfSaints] at hne ⊢),
     (by intro h; cases h), (by intro h; cases h),
     rfl, rfl, rfl, rfl, rfl, rfl,
     creatorEnt_isCreator, humanEnt_isCreature, secondEnt_isCreature, humanEnt_ne_secondEnt,
     rfl,
     (fun _ he hwor => creatorEnt_not_creature (hwor ▸ he)),
     rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, ⟨rfl, creatorEnt_isCreator⟩, rfl, ⟨rfl, rfl⟩, rfl,
     (by intro h; cases h),
     ⟨rfl, canonicalHypostasis_distinct.1⟩⟩

/-! ## Section 7: `MaryMotherOfChurch` (`P1_29`, CCC 963..975) -/

private def mmMinisterialShare : SacramentalMinister where
  role := .priest
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

private def mmFeastEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWine" "marianFeastEucharist" false

/-- Shared-universe instantiation of `CanonicalMaryMotherOfChurchModel` over `Ω₀`. -/
def mMaryMotherOfChurch :
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.CanonicalMaryMotherOfChurchModel where
  christology := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  ordinaryOriginalSin := Ω₀.originalSin
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  mediationBridge :=
    mkAnalogicalBridge "participatedGoodnessAndMediation" "subordinateParticipatedCooperation"
  marianGraceLife := Ω₀.life
  marianFreedom := Ω₀.freedom
  marianCooperation := Ω₀.cooperation
  ministerialPriesthoodShare := mmMinisterialShare
  marianFeastEucharistCfg := mmFeastEucharistCfg
  christRedeemerEntity := creatorEnt
  maryCreatureEntity := humanEnt
  faithfulCreatureEntity := secondEnt
  titleHeld := fun
    | .motherOfGod =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.motherOfGod ≠
          .motherOfTheChurch
    | .motherOfRedeemer =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.motherOfRedeemer ≠
          .motherOfTheChurch
    | .motherOfChristsMembers =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.motherOfChristsMembers ≠
          .motherOfTheChurch
    | .motherOfTheChurch =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.motherOfTheChurch ≠
          .motherOfGod
    | .advocateHelperBenefactressMediatrix =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.advocateHelperBenefactressMediatrix ≠
          .motherOfTheChurch
  titleWitness := fun
    | .motherOfGod => 0
    | .motherOfRedeemer => 1
    | .motherOfChristsMembers => 2
    | .motherOfTheChurch => 3
    | .advocateHelperBenefactressMediatrix => 4
  isSoleAutonomousMediator := fun e => e = creatorEnt
  participatesSubordinateCooperation := fun e => e = humanEnt ∨ e = secondEnt
  mediationModeValid := fun
    | .christUniquePrimaryMediation =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MediationMode.christUniquePrimaryMediation ≠
          .ministerialAndFaithfulCooperation
    | .marianSubordinateParticipatedCooperation =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MediationMode.marianSubordinateParticipatedCooperation ≠
          .ministerialAndFaithfulCooperation
    | .ministerialAndFaithfulCooperation =>
        FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MediationMode.ministerialAndFaithfulCooperation ≠
          .christUniquePrimaryMediation
  mediationModeWitness := fun
    | .christUniquePrimaryMediation => 0
    | .marianSubordinateParticipatedCooperation => 1
    | .ministerialAndFaithfulCooperation => 2
  worshipDirectedTo := fun w e =>
    match w with
    | .divineAdorationToTrinity => e = creatorEnt
    | .specialMarianDevotion => e = humanEnt
  pa964 := FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_964
  pa965 := FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_965
  pa967 := FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_967
  pa971 := FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_971
  pa972 := FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_972
  inseparableUnionFromConceptionToCross :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_964.node.cccId = 964 ∧
    Ω₀.hypostaticUnion.natureOwner Ω₀.hypostaticUnion.humanNature = Ω₀.trinity.son
  pilgrimageOfFaithConsentingLovinglyToVictimsImmolation :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_964.node.cccId = 964 ∧
    Ω₀.freedom.freeConsent = true
  givenAtCrossAsMotherToDisciple :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_964.node.cccId = 964
  aidedChurchBeginningsWithApostlesAndWomen :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_965.node.cccId = 965
  upperRoomPrayerForOvershadowingSpirit :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_965.node.cccId = 965 ∧
    Ω₀.ecclesial.foundation.mysticalBodyAnimatedByHolySpirit = true
  completeAdherenceToFatherSonAndSpiritPromptings :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_967.node.cccId = 967 ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son
  preeminentUniqueMemberAndTypusOfChurch :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_967.node.cccId = 967
  allGenerationsCallBlessedAndIntrinsicToWorship :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_971.node.cccId = 971
  faithfulFlyToProtectionInDangersAndNeeds :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_971.node.cccId = 971 ∧
    FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.advocateHelperBenefactressMediatrix ≠
      .motherOfGod
  devotionFostersEqualAdorationOfFatherSonSpirit :=
    FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.ChristianWorshipMode.divineAdorationToTrinity ≠
      .specialMarianDevotion
  liturgicalFeastsAndRosaryGospelEpitomeExpressDevotion := mmFeastEucharistCfg.isValid = true
  contemplatedMysteryOfPilgrimAndHomelandChurch :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_972.node.cccId = 972
  awaitedInTrinityAndSaintsGloryAsLordAndOwnMother :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_972.node.cccId = 972 ∧
    Ω₀.eschatology.newHeavensAndNewEarth = true
  eschatologicalImageAndBeginningOfPerfectedChurch := Ω₀.eschatology.bodilyResurrectionAllDead = true
  shinesAsCertainHopeAndComfortToPilgrims :=
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_972.node.cccId = 972
  charityCooperatedInBirthOfBelieversInChurch :=
    Ω₀.life.charity = true ∧ Ω₀.ecclesial.isCanonical = true
  immaculatelyPreservedFromOriginalSinStain := Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  immaculatePrivilegeDistinguishesMaryFromOrdinaryFaithful :=
    Ω₀.originalSin.transmittedByPropagation = true ∧
    Ω₀.hypostaticUnion.humanSpec.likeUsExceptSin = true
  earthlyLifeCompletedTakenUpBodyAndSoul := Ω₀.eschatology.soulReunitedWithOwnBody = true
  exaltedAsQueenConformedToConquerorSon := Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  dormitionByzantineTroparionLiturgicalWitness := mmFeastEucharistCfg.isLicit = true
  obedientFaithHopeCharityRestoringSupernaturalLife :=
    Ω₀.life.isActive = true ∧ Ω₀.life.faith = true
  motherInOrderOfGrace := Ω₀.cooperation.isAuthenticMerit = true ∧ Ω₀.ecclesial.isCanonical = true
  uninterruptedMotherhoodFromConsentToFulfillment :=
    Ω₀.freedom.cooperatingWithGrace = true ∧ Ω₀.eschatology.particularAppliesToImmortalSoulAtDeath = true
  heavenlyManifoldIntercessionBringsSalvationGifts :=
    FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.advocateHelperBenefactressMediatrix ≠
      .motherOfTheChurch ∧ Ω₀.life.charity = true
  salutaryInfluenceDrawsAllPowerFromChristMerits := true = true
  neitherObscuresNorDiminishesUniqueMediation :=
    FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MediationMode.christUniquePrimaryMediation ≠
      .marianSubordinateParticipatedCooperation
  priesthoodAndOneGoodnessSharedSubordinately := mmMinisterialShare.role = .priest
  annunciationFiatCollaboratesWithWholeWork :=
    Ω₀.freedom.freeConsent = true ∧
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.adjPastoralAnchor_964.node.cccId = 964
  motherWhereverChristIsSaviorAndHead :=
    Ω₀.ecclesial.isCanonical = true ∧
    FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.motherOfChristsMembers ≠
      .motherOfTheChurch
  cpg15NewEveCredalConfession :=
    FormalCCC.BlindA.Pillar1.MaryMotherOfChurch.MarianEcclesialTitle.motherOfGod ≠
      .motherOfTheChurch ∧ Ω₀.trinity.father ≠ Ω₀.trinity.son

/-- Proof that `mMaryMotherOfChurch` satisfies `CanonicalMaryMotherOfChurchBody`. -/
theorem mMaryMotherOfChurch_body :
    FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch.CanonicalMaryMotherOfChurchBody
      mMaryMotherOfChurch where
  christologyEcclesialAndAssumption :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun t => by cases t <;> intro h <;> cases h),
     (fun t1 t2 hne => by cases t1 <;> cases t2 <;> simp [mMaryMotherOfChurch] at hne ⊢),
     ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl⟩
  graceCooperationAndSubordinateMediation :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨(by intro h; cases h), rfl⟩,
     creatorEnt_isCreator, humanEnt_isCreature, secondEnt_isCreature, trivial, humanEnt_ne_secondEnt,
     rfl, rfl, rfl,
     (fun _ he hsole => creatorEnt_not_creature (hsole ▸ he)),
     Or.inl rfl, Or.inr rfl, rfl, rfl,
     rfl, (by intro h; cases h), rfl,
     (fun m => by cases m <;> intro h <;> cases h),
     (fun m1 m2 hne => by cases m1 <;> cases m2 <;> simp [mMaryMotherOfChurch] at hne ⊢)⟩
  trinitarianAdorationVsMarianDevotion :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
     canonicalHypostasis_distinct.2.2, rfl, rfl, rfl,
     (fun _ he hlat => creatorEnt_not_creature (hlat ▸ he)),
     rfl, rfl, rfl, rfl, rfl⟩
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩,
     ⟨rfl, canonicalHypostasis_distinct.1⟩, rfl, rfl,
     ⟨rfl, (by intro h; cases h)⟩, (by intro h; cases h), rfl, rfl,
     ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## Section 8: `ForgivenessOfSins` (`P1_30`, CCC 976..987) -/

private def fsPriestMinister : SacramentalMinister where
  role := .priest
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true
private def fsBishopMinister : SacramentalMinister where
  role := .bishop
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true
private def fsDeaconMinister : SacramentalMinister where
  role := .deacon
  isInStateOfGrace := true
  hasCanonicalJurisdictionOrNecessity := true

-- Projects the exact `.baptismWithVaingloryEvent` shared with `Baptism` & `MoralityOfHumanActs`.
private def fsBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .baptismWithVaingloryEvent
private def fsPriestPenanceCfg : SacramentalConfig :=
  mkSacramentCfg .penance .priest "absolutionSign" "presbyteralAbsolution" false
private def fsBishopPenanceCfg : SacramentalConfig :=
  mkSacramentCfg .penance .bishop "absolutionSign" "episcopalAbsolution" false
private def fsDeaconAttemptCfg : SacramentalConfig :=
  mkSacramentCfg .penance .deacon "nonPresbyteralSign" "invalidDiaconalAttempt" false
private def fsLayAttemptCfg : SacramentalConfig :=
  mkSacramentCfg .penance .layOrUnbaptized "nonOrdainedSign" "invalidLayAttempt" false

-- Factors post-baptismal combat and personal sin directly through `Ω₀.toKernelAct`.
private def fsResistingConcupiscenceAct : MoralAct :=
  Ω₀.toKernelAct .spiritualCombatCharityAct
private def fsConsentingToSinAct : MoralAct :=
  Ω₀.toKernelAct .subsequentPersonalSinAct
private def fsHonestRepentanceAct : MoralAct :=
  mkGoodAct "sincereContritionAct" "seekEcclesialReconciliation" "penitentialReturn"
private def fsObstinateImpenitenceAct : MoralAct :=
  mkEvilAct "hardenedRefusalOfMercy" "persistAgainstGrace" "finalImpenitence"

/-- Shared-universe instantiation of `CanonicalForgivenessOfSinsModel` over `Ω₀`. -/
def mForgive :
    FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins.CanonicalForgivenessOfSinsModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  originalSin := Ω₀.originalSin
  christPrimaryAuthor := Ω₀.primaryCausality
  ministerInstrument := Ω₀.secondaryCausality
  priestMinister := fsPriestMinister
  bishopMinister := fsBishopMinister
  deaconMinister := fsDeaconMinister
  baptismCfg := fsBaptismCfg
  priestPenanceCfg := fsPriestPenanceCfg
  bishopPenanceCfg := fsBishopPenanceCfg
  deaconAttemptCfg := fsDeaconAttemptCfg
  layAttemptCfg := fsLayAttemptCfg
  baptizedLife := Ω₀.life
  believerFreedom := Ω₀.freedom
  penitentFreedom := Ω₀.freedom
  resistingConcupiscenceAct := fsResistingConcupiscenceAct
  consentingToSinAct := fsConsentingToSinAct
  honestRepentanceAct := fsHonestRepentanceAct
  obstinateImpenitenceAct := fsObstinateImpenitenceAct
  modeActive := fun
    | .baptismFirstAndChief =>
        FormalCCC.BlindA.Pillar1.ForgivenessOfSins.ForgivenessSacramentMode.baptismFirstAndChief ≠
          .penancePostBaptismalKeys
    | .penancePostBaptismalKeys =>
        FormalCCC.BlindA.Pillar1.ForgivenessOfSins.ForgivenessSacramentMode.penancePostBaptismalKeys ≠
          .eucharistAndOtherSacraments
    | .eucharistAndOtherSacraments =>
        FormalCCC.BlindA.Pillar1.ForgivenessOfSins.ForgivenessSacramentMode.eucharistAndOtherSacraments ≠
          .baptismFirstAndChief
  modeWitness := fun
    | .baptismFirstAndChief => 0
    | .penancePostBaptismalKeys => 1
    | .eucharistAndOtherSacraments => 2
  reconciliationActPerformed := fun
    | .proclaimConversionAndForgiveness =>
        FormalCCC.BlindA.Pillar1.ForgivenessOfSins.ApostolicReconciliationAct.proclaimConversionAndForgiveness ≠
          .impartBaptismalRemission
    | .impartBaptismalRemission =>
        FormalCCC.BlindA.Pillar1.ForgivenessOfSins.ApostolicReconciliationAct.impartBaptismalRemission ≠
          .reconcileViaKeysPower
    | .reconcileViaKeysPower =>
        FormalCCC.BlindA.Pillar1.ForgivenessOfSins.ApostolicReconciliationAct.reconcileViaKeysPower ≠
          .proclaimConversionAndForgiveness
  reconciliationActWitness := fun
    | .proclaimConversionAndForgiveness => 0
    | .impartBaptismalRemission => 1
    | .reconcileViaKeysPower => 2
  ForgivenessOrderCarrier := FS_OrderCarrier
  divineForgiverSource := .divineForgiver
  humanPenitentSubject := .humanPenitent
  creedAssociatesForgivenessWithSpiritChurchAndSaints :=
    Ω₀.ecclesial.isCanonical = true ∧ Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  risenChristConferredPowerToForgiveAndRetainSins := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  partTwoTreatsBaptismPenanceAndEucharist := SacramentKind.baptism ≠ SacramentKind.penance
  tiedToFaithAndBaptismMk16_15_16 := Ω₀.life.faith = true
  unitesToChristDeathAndResurrectionJustification := fsBaptismCfg.isValid = true
  walkingInNewnessOfLifeRom6_4 := Ω₀.life.isActive = true
  completeEffacementOfOriginalSinPersonalOffensesAndPenalty := Ω₀.originalSin.isCanonical = true
  natureWeaknessAndConcupiscenceRemainForCombat := fsResistingConcupiscenceAct.isIntegralGood = true
  baptismNotSoleUseOfKeys := fsPriestPenanceCfg.isValid = true
  penitentsForgivenUntilEndOfEarthlyLife := fsHonestRepentanceAct.isIntegralGood = true
  penanceReconcilesWithGodAndChurchAsLaboriousBaptism := Ω₀.ecclesial.isCanonical = true
  salvationNecessitySymmetryAfterPostBaptismalFall :=
    fsBaptismCfg.isValid = true ∧ fsPriestPenanceCfg.isValid = true
  deadSoulRevivedByChristBloodAndSpiritAction := Ω₀.life.grace.indwellingTrinity = true
  savedByChristGraceEph2 := Ω₀.life.grace.gratuitouslyGiven = true
  noOffenseUnforgivableWhenRepentanceHonest := fsHonestRepentanceAct.evaluateObjective = .morallyGood
  gatesOfForgivenessAlwaysOpenToRepentant := Ω₀.eschatology.godPredestinesNoneToHell = true
  powerSurpassesAngelsAndArchangels := Ω₀.secondaryCausality.genuineCreatedEfficacy = true
  godConfirmsFromAboveWhatPriestsDoBelow :=
    Ω₀.primaryCausality.sustainsInBeing = true ∧ Ω₀.secondaryCausality.sustainedByPrimary = true
  withoutChurchForgivenessNoHopeOfEternalLife := Ω₀.ecclesial.isCanonical = true
  baptismBestowsHolySpirit := fsBaptismCfg.isValid = true ∧ Ω₀.life.isActive = true
  absolutionExercisedByBishopsAndPriests :=
    fsBishopMinister.role = .bishop ∧ fsPriestMinister.role = .priest
  exercisedNormallyInPenance :=
    fsPriestPenanceCfg.sacrament = .penance ∧ fsPriestPenanceCfg.isValid = true
  romanCatechismInstrumentsAndJustification :=
    Ω₀.primaryCausality.sustainsInBeing = true ∧ Ω₀.secondaryCausality.genuineCreatedEfficacy = true

/-- Proof that `mForgive` satisfies `CanonicalForgivenessOfSinsBody`. -/
theorem mForgive_body :
    FormalCCC.Adjudicated.Pillar1.ForgivenessOfSins.CanonicalForgivenessOfSinsBody mForgive where
  creedalApostolicAndMinisterialOrder :=
    ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1, rfl,
     rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, canonicalHypostasis_distinct.2.1⟩,
     canonicalHypostasis_distinct.2.1,
     (by intro h; cases h),
     (fun m => by cases m <;> intro h <;> cases h),
     (fun m1 m2 hne => by cases m1 <;> cases m2 <;> simp [mForgive] at hne ⊢),
     (fun a => by cases a <;> intro h <;> cases h),
     (fun a1 a2 hne => by cases a1 <;> cases a2 <;> simp [mForgive] at hne ⊢),
     rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  baptismalRegenerationAndConcupiscenceCombat :=
    ⟨rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl⟩
  penanceKeysAndUniversalMercy :=
    ⟨rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, ⟨rfl, rfl⟩,
     rfl, rfl,
     rfl, rfl, rfl, rfl,
     rfl, rfl,
     rfl, rfl, rfl, rfl, rfl,
     rfl, rfl⟩
  forgivenessDomainSeparation := by intro h; cases h

/-! ## Section 9: `ResurrectionOfTheDead` (`P1_31`, CCC 988..1019) -/

private def resBaptismCfg : SacramentalConfig :=
  Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism
private def resEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWine" "incorruptibleEucharistPledge" false
private def resGoodDeedsLifeAct : MoralAct :=
  mkGoodAct "persevereInGoodDeeds" "riseToLife" "jn5_29"
private def resEvilDeedsJudgmentAct : MoralAct :=
  mkEvilAct "obstinateEvilWorks" "faceCondemnation" "jn5_29"
private def resRespectOwnBodyAct : MoralAct :=
  mkGoodAct "honorOwnLivingBody" "glorifyGodInTemple" "ownBody1Cor6"
private def resRespectNeighborBodyAct : MoralAct :=
  mkGoodAct "careForSufferingNeighborBody" "serveChristInSick" "neighborCorporalMercy"
private def resDesecrateBodyAct : MoralAct :=
  mkEvilAct "desecrateHumanBody" "violateTempleDignity" "bodilyHarm"
private def resChristObedientDeathAct : MoralAct :=
  mkGoodAct "filialObedientDeathSubmission" "transformCurseToBlessing" "paschalObedience"
private def resVigilantConscienceAct : MoralAct :=
  mkGoodAct "vigilantConsciencePreparation" "avoidSecondDeath" "litanySupplication"
private def resUnrepentedMortalSinAct : MoralAct :=
  mkEvilAct "persistInUnrepentedSin" "refuseGraceConversion" "secondDeathDanger"

/-- Shared-universe instantiation of `CanonicalResurrectionOfTheDeadModel` over `Ω₀`. -/
def mResurrection :
    FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.CanonicalResurrectionOfTheDeadModel where
  trinity := Ω₀.trinity
  analogy := Ω₀.analogical
  creatorProfile := Ω₀.creator
  godEntity := creatorEnt
  mortalBodyEntity := humanEnt
  union := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  humanNature := Ω₀.humanNature
  originalSin := Ω₀.originalSin
  eschatology := Ω₀.eschatology
  creedalFaithLife := Ω₀.life
  graceLife := Ω₀.life
  baptismCfg := resBaptismCfg
  eucharistCfg := resEucharistCfg
  believerFreedom := Ω₀.freedom
  christObedientFreedom := Ω₀.freedom
  goodDeedsLifeAct := resGoodDeedsLifeAct
  evilDeedsJudgmentAct := resEvilDeedsJudgmentAct
  respectOwnBodyAct := resRespectOwnBodyAct
  respectSufferingNeighborBodyAct := resRespectNeighborBodyAct
  desecrateBodyAct := resDesecrateBodyAct
  christObedientDeathAct := resChristObedientDeathAct
  vigilantConscienceAct := resVigilantConscienceAct
  unrepentedMortalSinAct := resUnrepentedMortalSinAct
  raisingOp := .sanctification
  pa1007 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1007
  pa1011 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1011
  pa1012 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1012
  pa1014 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1014
  lpa1007 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjLiturgicalAnchor_1007
  lpa1011 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjLiturgicalAnchor_1011
  lpa1012 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjLiturgicalAnchor_1012
  lpa1014 := FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjLiturgicalAnchor_1014
  stageAttested := fun
    | .creatorAndCovenantFidelityOT =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.ResurrectionRevelationStage.creatorAndCovenantFidelityOT ≠
          .apostolicEyewitnessKerygma
    | .christLivingGodAndPersonNT =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.ResurrectionRevelationStage.christLivingGodAndPersonNT ≠
          .apostolicEyewitnessKerygma
    | .apostolicEyewitnessKerygma =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.ResurrectionRevelationStage.apostolicEyewitnessKerygma ≠
          .creatorAndCovenantFidelityOT
  stageWitness := fun
    | .creatorAndCovenantFidelityOT => 0
    | .christLivingGodAndPersonNT => 1
    | .apostolicEyewitnessKerygma => 2
  raisingModeHeld := fun
    | .temporalReturnToMortalLife =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.BodyRaisingMode.temporalReturnToMortalLife ≠
          .glorifiedImperishableSpiritualBody
    | .glorifiedImperishableSpiritualBody =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.BodyRaisingMode.glorifiedImperishableSpiritualBody ≠
          .temporalReturnToMortalLife
  expectancyHeld := fun a => a = .catholicOnceForAllBodilyResurrection
  accountWitness := fun
    | .catholicOnceForAllBodilyResurrection => 0
    | .disembodiedSpiritualSurvivalOnly => 1
    | .reincarnationCycleAfterDeath => 2
  deathFacetHeld := fun
    | .naturalTemporalTerminus =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.DeathSignificanceFacet.naturalTemporalTerminus ≠
          .christObedientPaschalGain
    | .sinEnteredEnemyCurse =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.DeathSignificanceFacet.sinEnteredEnemyCurse ≠
          .christObedientPaschalGain
    | .christObedientPaschalGain =>
        FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.DeathSignificanceFacet.christObedientPaschalGain ≠
          .naturalTemporalTerminus
  deathFacetWitness := fun
    | .naturalTemporalTerminus => 0
    | .sinEnteredEnemyCurse => 1
    | .christObedientPaschalGain => 2
  creedConfessesTriuneActionAndCulminatesInLastDayResurrectionAndLife :=
    Ω₀.eschatology.generalTiming = .generalFinalAtParousia
  christRisenLivesForever := Ω₀.trinity.son ≠ Ω₀.trinity.father
  righteousLiveForeverWithRisenChristAfterDeath := Ω₀.life.isActive = true
  indwellingSpiritVivifiesMortalBodiesRom8_11 := Ω₀.life.grace.indwellingTrinity = true
  fleshDenotesWeakMortalHumanNature := Ω₀.humanNature.bodyIsGood = true
  apostlesCreedLiteralResurrectionOfFlesh := Ω₀.humanNature.bodyReunitedAtResurrection = true
  resurrectionEssentialFromBeginningsTertullian := Ω₀.humanNature.isCanonical = true
  firstCorinthians15KerygmaAndFirstfruits := Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  creatorOfWholeManSoulAndBody := Ω₀.creator.isInfinite = true
  covenantFidelityToAbrahamAndMaccabeanMartyrs := Ω₀.creator.isEternal = true
  jesusRefutesSadduceesAsGodOfLiving := Ω₀.humanNature.soulIsImmortal = true
  jesusIsResurrectionAndLifeJn11_25 := resEucharistCfg.isValid = true
  believersWhoEatFleshAndDrinkBloodRaisedOnLastDay := resEucharistCfg.isFruitful = true
  preEasterDeadRestorationsArePledgeOfDifferentOrder :=
    FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.BodyRaisingMode.temporalReturnToMortalLife ≠
      .glorifiedImperishableSpiritualBody
  foretellsOwnThirdDaySignOfJonahAndTemple := Ω₀.hypostaticUnion.isCanonical = true
  apostolicWitnessMealsGroundRisingLikeAndThroughChrist := resEucharistCfg.isLicit = true
  spiritualSurvivalAcceptedWhileBodilyResurrectionOpposed :=
    FormalCCC.BlindA.Pillar1.ResurrectionOfTheDead.PostMortemExpectancyAccount.disembodiedSpiritualSurvivalOnly ≠
      .catholicOnceForAllBodilyResurrection
  soulSeparatedFromBodyAtDeath := Ω₀.humanNature.soulIsFormOfBody = true
  bodyDecaysWhileSoulMeetsGodAwaitingReunion := Ω₀.eschatology.soulReunitedWithOwnBody = true
  almightyGrantsIncorruptibleLifeViaJesusResurrectionPower :=
    Ω₀.eschatology.bodilyResurrectionAllDead = true
  allDeadRiseToLifeOrJudgmentJn5_29 := Ω₀.eschatology.bodilyResurrectionAllDead = true
  christRaisedWithOwnBodyLk24_39NotMortalReturn :=
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  ownBorneBodyChangedIntoSpiritualBody := Ω₀.humanNature.bodyReunitedAtResurrection = true
  lateranIVDS801And1Cor15SeedImperishableAnalogy := Ω₀.humanNature.formsSingleHumanNature = true
  modeExceedsImaginationAccessibleOnlyToFaith :=
    Ω₀.analogical.isCreator creatorEnt ∧ Ω₀.analogical.isCreature humanEnt
  irenaeusEucharistForetasteTwoRealitiesEarthlyHeavenly := resEucharistCfg.isFruitful = true
  associatedWithParousia1Thes4_16LastDay := Ω₀.eschatology.generalTiming = .generalFinalAtParousia
  baptismalCoRisingInSpiritThroughFaithCol2_12 := resBaptismCfg.isValid = true
  heavenlyLifeHiddenInChristCol3_3 := Ω₀.ecclesial.isCanonical = true
  nourishedByEucharistBelongingToBodyOfChrist := resEucharistCfg.isValid = true
  bodyAndSoulParticipateInChristDignity1Cor6 := Ω₀.freedom.isAuthenticExercise = true
  respectOwnAndSufferingNeighborBody :=
    resRespectOwnBodyAct.evaluateObjective = .morallyGood ∧
    resRespectNeighborBodyAct.evaluateObjective = .morallyGood
  dyingWithChristAwayFromBodyAtHomeWithLord2Cor5_8 := Ω₀.humanNature.soulIsImmortal = true
  deathNaturalYetWagesOfSinAndPaschalShareInGrace := Ω₀.life.isActive = true
  temporalMortalityUrgencyRememberCreatorEccl12 :=
    FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1007.node.cccId = 1007
  godDestinedManImmunityPriorToSin := Ω₀.originalSin.createdNatureRemainsGood = true
  deathEnteredContraryToPlanAsLastEnemy := Ω₀.originalSin.isCanonical = true
  christFreeObedientSubmissionTurnsCurseToBlessing :=
    resChristObedientDeathAct.evaluateObjective = .morallyGood
  toDieIsGainPhil1_21AndBaptismCompletedInGrace := resBaptismCfg.isFruitful = true
  physicalDeathCompletesIncorporationIntoRedeemingAct := resBaptismCfg.isValid = true
  godCallsBelieverToLovingObedienceAndSeeGod :=
    FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1011.node.cccId = 1011
  liturgyPrefaceLifeChangedNotEnded :=
    FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1012.node.cccId = 1012
  singleEarthlyCourseOnceToDieNoReincarnation :=
    Ω₀.eschatology.particularAppliesToImmortalSoulAtDeath = true
  litanyHailMaryJosephAndQuietConscienceAgainstSecondDeath :=
    FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.adjPastoralAnchor_1014.node.cccId = 1014 ∧
    resVigilantConscienceAct.evaluateObjective = .morallyGood
  wordMadeFleshToRedeemFlesh :=
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true ∧ Ω₀.creator.isInfinite = true
  tertullianCaroSalutisCardoFulfillment :=
    Ω₀.humanNature.bodyIsGood = true ∧
    Ω₀.humanNature.bodyReunitedAtResurrection = true ∧
    Ω₀.hypostaticUnion.humanSpec.trueCorporealFlesh = true
  lyonsIIDS854ThisFleshAndTombCorruptible :=
    Ω₀.humanNature.bodyReunitedAtResurrection = true ∧ Ω₀.humanNature.formsSingleHumanNature = true
  bodilyDeathAttributedToOriginalSin :=
    Ω₀.originalSin.sinMode = .contractedOriginalState ∧ Ω₀.originalSin.createdNatureRemainsGood = true
  deathConqueredAndSalvationOpenedForAll :=
    Ω₀.freedom.cooperatingWithGrace = true ∧
    resChristObedientDeathAct.evaluateObjective = .morallyGood

/-- Proof that `mResurrection` satisfies `CanonicalResurrectionOfTheDeadBody`. -/
theorem mResurrection_body :
    FormalCCC.Adjudicated.Pillar1.ResurrectionOfTheDead.CanonicalResurrectionOfTheDeadBody
      mResurrection where
  carrierCoherence :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, creatorEnt_isCreator, humanEnt_isCreature,
     trivial, trivial⟩
  creedalAndProgressiveRevelation := by
    refine ⟨rfl, canonicalHypostasis_distinct.1.symm, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, canonicalHypostasis_distinct.2.1,
      rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro s; cases s <;> intro h <;> cases h
    · intro s1 s2 hne; cases s1 <;> cases s2 <;> simp [mResurrection] at hne ⊢
    · intro m; cases m <;> intro h <;> cases h
    · intro h; cases h
  bodilyRisingSacramentsAndDeontic := by
    refine ⟨?_, rfl, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, ⟨creatorEnt_isCreator, humanEnt_isCreature⟩, rfl,
      rfl, rfl, rfl, rfl,
      rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, ⟨rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro h; cases h
    · intro a hbad ha
      cases a <;> cases hbad <;> cases ha
    · intro a1 a2 hne
      cases a1 <;> cases a2 <;> simp [mResurrection] at hne ⊢
  dyingInChristDoctrine := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro f; cases f <;> intro h <;> cases h
    · intro f1 f2 hne; cases f1 <;> cases f2 <;> simp [mResurrection] at hne ⊢
  pastoralAnchorsIntact :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 10: `LifeEverlastingAndAmen` (`P1_32`, CCC 1020..1065) -/

private def lePenanceCfg : SacramentalConfig :=
  mkSacramentCfg .penance .priest "contritionAndAbsolution" "finalReconciliation" false
private def leAnointingCfg : SacramentalConfig :=
  mkSacramentCfg .anointingOfSick .priest "blessedOil" "dyingStrengthening" false
private def leViaticumEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWineViaticum" "paschalPassageFood" false
private def leSuffrageEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWineSuffrage" "purgatorialCommendation" false
private def leMercyEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWineMercy" "romanCanonMercyPlea" false
private def leDoxologyEucharistCfg : SacramentalConfig :=
  mkSacramentCfg .eucharist .priest "breadAndWineDoxology" "greatDoxologyAmen" false

private def leLoveJudgmentAct : MoralAct :=
  mkGoodAct "charityLoveOfChristAndBrethren" "beatificCommunion" "particularJudgment"
private def leGraceRejectionAct : MoralAct :=
  mkEvilAct "finalRefusalOfDivineGrace" "selfExclusion" "endOfEarthlyGraceWindow"
private def leNeighborMercyAct : MoralAct :=
  mkGoodAct "servePoorAndVulnerable" "loveGodInNeighbor" "mercyCommunion"
private def leNeglectNeedyPoorAct : MoralAct :=
  mkEvilAct "neglectSufferingPoor" "refuseFraternalLove" "hardenedHeart"
private def leUnrepentedMortalSinAct : MoralAct :=
  mkEvilAct "persistInUnrepentedMortalSin" "rejectDivineMercy" "finalImpenitence"
private def leVigilantConversionAct : MoralAct :=
  mkGoodAct "enterNarrowDoorVigilantly" "persevereUntilEnd" "hellWarnings"
private def leGoodStewardshipAct : MoralAct :=
  mkGoodAct "faithfulMercifulStewardship" "serveLittleOnes" "lastJudgmentTribunal"
private def leNeglectedStewardshipAct : MoralAct :=
  mkEvilAct "neglectEntrustedStewardship" "withholdMercy" "lastJudgmentAccount"
private def leKingdomJusticeConversionAct : MoralAct :=
  mkGoodAct "pursueConversionAndJustice" "awaitBlessedHope" "kingdomExpectancy"
private def leTemporalDevelopmentAct : MoralAct :=
  mkGoodAct "orderTemporalProgressJustly" "cultivateHumanDignity" "newEarthResponsibility"
private def leNeglectEarthlyDutyAct : MoralAct :=
  mkEvilAct "abandonTemporalVocation" "neglectEarthlyObligation" "falseEschatology"
private def leBaptismalLifeAmenAct : MoralAct :=
  mkGoodAct "liveBaptismalCredoFaithfully" "confirmAmenInDeeds" "everydayObedience"
private def leCredalContradictionAct : MoralAct :=
  mkEvilAct "contradictCredoThroughSin" "forsakeBaptismalVows" "unfaithfulWitness"

/-- Shared-universe instantiation of `CanonicalLifeEverlastingAndAmenModel` over `Ω₀`. -/
def mLifeEverlasting :
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.CanonicalLifeEverlastingAndAmenModel where
  eschatology := Ω₀.eschatology
  trinity := Ω₀.trinity
  analogical := Ω₀.analogical
  creatorProfile := Ω₀.creator
  ecclesial := Ω₀.ecclesial
  godEssenceEntity := creatorEnt
  blessedSoulEntity := humanEnt
  angelicCreatureEntity := secondEnt
  penanceCfg := lePenanceCfg
  anointingCfg := leAnointingCfg
  viaticumEucharistCfg := leViaticumEucharistCfg
  suffrageEucharistCfg := leSuffrageEucharistCfg
  mercyLiturgyEucharistCfg := leMercyEucharistCfg
  doxologyEucharistCfg := leDoxologyEucharistCfg
  graceLife := Ω₀.life
  graceWindowFreedom := Ω₀.freedom
  destinyFreedom := Ω₀.freedom
  conversionFreedom := Ω₀.freedom
  loveJudgmentAct := leLoveJudgmentAct
  graceRejectionAct := leGraceRejectionAct
  neighborMercyAct := leNeighborMercyAct
  neglectNeedyPoorAct := leNeglectNeedyPoorAct
  unrepentedMortalSinAct := leUnrepentedMortalSinAct
  vigilantConversionAct := leVigilantConversionAct
  goodStewardshipAct := leGoodStewardshipAct
  neglectedStewardshipAct := leNeglectedStewardshipAct
  kingdomJusticeConversionAct := leKingdomJusticeConversionAct
  temporalDevelopmentAct := leTemporalDevelopmentAct
  neglectEarthlyDutyAct := leNeglectEarthlyDutyAct
  baptismalLifeAmenAct := leBaptismalLifeAmenAct
  credalContradictionAct := leCredalContradictionAct
  pa1027 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1027
  pa1058 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1058
  pa1061 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1061
  pa1062 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1062
  pa1063 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1063
  pa1064 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1064
  pa1065 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1065
  lpa1027 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjLiturgicalAnchor_1027
  lpa1058 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjLiturgicalAnchor_1058
  lpa1061 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjLiturgicalAnchor_1061
  lpa1063 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjLiturgicalAnchor_1063
  lpa1065 := FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjLiturgicalAnchor_1065
  viaticumRiteActive := fun
    | .penanceAbsolution =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.ViaticumTransitionSacrament.penanceAbsolution ≠
          .eucharistViaticum
    | .anointingStrengthening =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.ViaticumTransitionSacrament.anointingStrengthening ≠
          .eucharistViaticum
    | .eucharistViaticum =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.ViaticumTransitionSacrament.eucharistViaticum ≠
          .penanceAbsolution
  viaticumWitness := fun
    | .penanceAbsolution => 0
    | .anointingStrengthening => 1
    | .eucharistViaticum => 2
  heavenAspectHeld := fun
    | .unmediatedIntuitiveEssenceVision =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.unmediatedIntuitiveEssenceVision ≠
          .sharedGlorificationAndActiveReign
    | .triuneMaryAngelsSaintsCommunion =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.triuneMaryAngelsSaintsCommunion ≠
          .sharedGlorificationAndActiveReign
    | .retainedPersonalIdentityInChrist =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.retainedPersonalIdentityInChrist ≠
          .sharedGlorificationAndActiveReign
    | .divinelyGrantedCapacityOfGlory =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.divinelyGrantedCapacityOfGlory ≠
          .sharedGlorificationAndActiveReign
    | .sharedGlorificationAndActiveReign =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.sharedGlorificationAndActiveReign ≠
          .unmediatedIntuitiveEssenceVision
  heavenAspectWitness := fun
    | .unmediatedIntuitiveEssenceVision => 0
    | .triuneMaryAngelsSaintsCommunion => 1
    | .retainedPersonalIdentityInChrist => 2
    | .divinelyGrantedCapacityOfGlory => 3
    | .sharedGlorificationAndActiveReign => 4
  suffrageModeActive := fun
    | .eucharisticSacrifice =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.SuffragePracticeMode.eucharisticSacrifice ≠
          .penitentialWorksOnBehalfOfDead
    | .commemorativePrayerForDead =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.SuffragePracticeMode.commemorativePrayerForDead ≠
          .penitentialWorksOnBehalfOfDead
    | .almsgivingAndIndulgences =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.SuffragePracticeMode.almsgivingAndIndulgences ≠
          .penitentialWorksOnBehalfOfDead
    | .penitentialWorksOnBehalfOfDead =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.SuffragePracticeMode.penitentialWorksOnBehalfOfDead ≠
          .eucharisticSacrifice
  suffrageWitness := fun
    | .eucharisticSacrifice => 0
    | .commemorativePrayerForDead => 1
    | .almsgivingAndIndulgences => 2
    | .penitentialWorksOnBehalfOfDead => 3
  damnationAccountHeld := fun a => a = .freeSelfExclusionByUnrepentedMortalSin
  damnationWitness := fun
    | .freeSelfExclusionByUnrepentedMortalSin => 0
    | .divinePredestinationToHell => 1
    | .mechanicalUniversalSalvationWithoutRepentance => 2
  amenDimensionHeld := fun
    | .biblicalAndLiturgicalClosure =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.CreedalAmenDimension.biblicalAndLiturgicalClosure ≠
          .christDefinitiveAmenInGreatDoxology
    | .hebrewBelieveRootSolidityAndTrust =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.CreedalAmenDimension.hebrewBelieveRootSolidityAndTrust ≠
          .christDefinitiveAmenInGreatDoxology
    | .isaiahGodOfAmenAndJesusTruthSeal =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.CreedalAmenDimension.isaiahGodOfAmenAndJesusTruthSeal ≠
          .christDefinitiveAmenInGreatDoxology
    | .livedMoralEchoOfBaptismalCredo =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.CreedalAmenDimension.livedMoralEchoOfBaptismalCredo ≠
          .christDefinitiveAmenInGreatDoxology
    | .christDefinitiveAmenInGreatDoxology =>
        FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.CreedalAmenDimension.christDefinitiveAmenInGreatDoxology ≠
          .biblicalAndLiturgicalClosure
  amenWitness := fun
    | .biblicalAndLiturgicalClosure => 0
    | .hebrewBelieveRootSolidityAndTrust => 1
    | .isaiahGodOfAmenAndJesusTruthSeal => 2
    | .livedMoralEchoOfBaptismalCredo => 3
    | .christDefinitiveAmenInGreatDoxology => 4
  dyingChristianUnitesDeathToJesusAndOCFCommendation :=
    lePenanceCfg.isValid = true ∧ leViaticumEucharistCfg.isValid = true
  deathClosesGraceTimeLazarusAndGoodThiefDifferentiatedDestiny :=
    Ω₀.freedom.isAuthenticExercise = true
  immediateParticularJudgmentRetributionRefersLifeToChristLove :=
    Ω₀.eschatology.particularTiming = .particularAtDeath ∧
    leLoveJudgmentAct.evaluateObjective = .morallyGood
  benedictusDeusUnmediatedEssenceVisionSinceAscension :=
    Ω₀.analogical.isCreator creatorEnt ∧ Ω₀.analogical.isCreature humanEnt
  heavenIsPerfectCommunionWithTrinityMaryAngelsSaints :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧ Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit
  electLiveInChristRetainingPersonalIdentityAndOwnName := humanEnt ≠ secondEnt
  paschalVictoryOpenedHeavenAndIncorporatesFaithful := Ω₀.life.isActive = true
  scripturalHeavenImagesPointBeyondComprehension1Cor2_9 :=
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1027.node.cccId = 1027
  transcendentGodOpensMysteryAndGrantsBeatificCapacity := Ω₀.creator.isInfinite = true
  blessedJoyfullyFulfillGodWillTowardMenAndCreationReigning :=
    FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.sharedGlorificationAndActiveReign ≠
      .unmediatedIntuitiveEssenceVision
  imperfectlyPurifiedInGraceAssuredAndPurifiedToEnterJoy :=
    Ω₀.eschatology.purgatoryAssuredOfSalvation = true
  purgatoryCleansesLesserFaultsDistinctFromDamnedFlorenceTrent :=
    Ω₀.eschatology.purgatoryDistinctFromHell = true
  churchHonorsDeadAndOffersEucharisticSuffrages2Macc12_46 := leSuffrageEucharistCfg.isValid = true
  hellIsDefinitiveFreeSelfExclusionFromLoveAndPoor :=
    Ω₀.eschatology.selfExclusionByUnrepentedMortalSin = true
  christGehennaWarningsOfSoulAndBodyLossInEternalFire := Ω₀.eschatology.hellIsRealPossibleState = true
  hellChiefPunishmentIsEternalSeparationFromSoleSourceOfLifeAndHappiness :=
    (particularOutcomeOf false false).eventualFinalState = .eternalDamnationHell
  hellWarningsDemandFreedomResponsibilityAndVigilance :=
    leVigilantConversionAct.evaluateObjective = .morallyGood
  godPredestinesNoneToHellWishingRepentance2Pet3_9 := Ω₀.eschatology.godPredestinesNoneToHell = true
  churchImploresMercyInEucharistAgainstDamnation := leMercyEucharistCfg.isValid = true
  resurrectionOfJustAndUnjustPrecedesLastJudgmentSheepGoats :=
    Ω₀.eschatology.bodilyResurrectionAllDead = true ∧ Ω₀.eschatology.soulReunitedWithOwnBody = true
  truthOfRelationshipAndStewardshipTowardsLittleOnesLaidBare :=
    leGoodStewardshipAct.evaluateObjective = .morallyGood
  fatherFixesHourSonPronouncesCosmicMeaningJusticeAndLove :=
    Ω₀.eschatology.generalRevealsCosmicMeaning = true
  lastJudgmentCallsToConversionHolyFearKingdomJusticeAndHope :=
    leKingdomJusticeConversionAct.evaluateObjective = .morallyGood
  kingdomFullnessGlorifiedJustReignForeverInBodyAndSoul :=
    Ω₀.eschatology.newHeavensAndNewEarth = true ∧ Ω₀.eschatology.bodilyResurrectionAllDead = true
  universeRenewedAndReestablishedInChrist := Ω₀.eschatology.newHeavensAndNewEarth = true
  newHeavensAndNewEarthSumsUpAllInChristEph1_10 := Ω₀.eschatology.generalRevealsCosmicMeaning = true
  heavenlyJerusalemAbolishesDeathMourningCryingAndPain :=
    FinalEschatologicalState.eternalBeatitudeHeaven ≠ .eternalDamnationHell
  ecclesialSacramentOfUnityConsummatedWithoutSinOrSelfLove := Ω₀.ecclesial.isCanonical = true
  materialCreationSetFreeFromDecayWithRedeemedBodies := Ω₀.eschatology.bodilyResurrectionAllDead = true
  visibleUniverseRestoredToServiceOfJustInChrist := Ω₀.eschatology.newHeavensAndNewEarth = true
  unknownMomentAndModePassesSinDistortedWorld := Ω₀.eschatology.generalTiming = .generalFinalAtParousia
  newEarthSpursYetDistinguishesEarthlyProgressFromKingdomGrowth :=
    leTemporalDevelopmentAct.evaluateObjective = .morallyGood
  cleansedEnterpriseFruitsReturnedAndGodAllInAll1Cor15_28 :=
    Ω₀.trinity.ousiaOf Ω₀.trinity.father = Ω₀.trinity.godOusia
  fatherThroughSonInSpiritPoursGiftsInEternalLife := Ω₀.trinity.father ≠ Ω₀.trinity.son
  creedAndScriptureAndChurchPrayersEndWithAmenRev22_21 :=
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1061.node.cccId = 1061
  hebrewAmenBelieveRootExpressesGodFidelityAndOurTrust :=
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1062.node.cccId = 1062
  isaiahGodOfAmenAndJesusRepeatedAmenSealAuthority :=
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1063.node.cccId = 1063
  finalAmenMirrorsBaptismalCredoInEverydayObedience :=
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1064.node.cccId = 1064 ∧
    leBaptismalLifeAmenAct.evaluateObjective = .morallyGood
  christDefinitiveAmenCompletesOurAmenInGreatDoxology :=
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.adjPastoralAnchor_1065.node.cccId = 1065 ∧
    leDoxologyEucharistCfg.isValid = true
  christJudgeOfLivingAndDeadTitle :=
    Ω₀.eschatology.particularTiming = .particularAtDeath ∧
    Ω₀.eschatology.particularAppliesToImmortalSoulAtDeath = true
  cpg28PeopleOfGodBeyondDeathAndConqueredDeath :=
    Ω₀.life.isActive = true ∧ Ω₀.eschatology.soulReunitedWithOwnBody = true
  cpg29ChurchOfHeavenAndAngelicGovernance :=
    FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.unmediatedIntuitiveEssenceVision ≠
      .sharedGlorificationAndActiveReign ∧
    FormalCCC.BlindA.Pillar1.LifeEverlastingAndAmen.HeavenBeatitudeAspect.triuneMaryAngelsSaintsCommunion ≠
      .sharedGlorificationAndActiveReign
  cpg29SaintsIntercessionAndFraternalConcern := Ω₀.ecclesial.isCanonical = true
  communionOfSaintsMercyCommendation :=
    Ω₀.ecclesial.isCanonical = true ∧ leSuffrageEucharistCfg.isValid = true
  gcd69SadAndLamentableEternalDeath := Ω₀.eschatology.hellIsRealPossibleState = true
  noSelfSalvationAndPartingPrayer :=
    leMercyEucharistCfg.isValid = true ∧ Ω₀.life.grace.gratuitouslyGiven = true
  universalSalvificWill1Tim2_4AndMt19_26 :=
    Ω₀.eschatology.godPredestinesNoneToHell = true ∧ Ω₀.life.grace.gratuitouslyGiven = true
  lyonsIIDS859TribunalBodilyDeedsAccounting :=
    Ω₀.eschatology.bodilyResurrectionAllDead = true ∧
    leGoodStewardshipAct.evaluateObjective = .morallyGood

/-- Proof that `mLifeEverlasting` satisfies `CanonicalLifeEverlastingAndAmenBody`. -/
theorem mLifeEverlasting_body :
    FormalCCC.Adjudicated.Pillar1.LifeEverlastingAndAmen.CanonicalLifeEverlastingAndAmenBody
      mLifeEverlasting where
  carrierCoherence := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, creatorEnt_isCreator, humanEnt_isCreature,
      secondEnt_isCreature, trivial, humanEnt_ne_secondEnt, rfl, rfl, rfl⟩
  particularJudgmentAndHeaven := by
    refine ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨creatorEnt_isCreator, humanEnt_isCreature⟩,
      ⟨canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1⟩,
      canonicalHypostasis_distinct.1, canonicalHypostasis_distinct.2.1,
      humanEnt_ne_secondEnt, rfl, rfl, ?_, ?_, ?_⟩
    · intro r; cases r <;> intro h <;> cases h
    · intro r1 r2 hne; cases r1 <;> cases r2 <;> simp [mLifeEverlasting] at hne ⊢
    · intro h; cases h
    · intro h; cases h <;> intro heq <;> cases heq
    · intro h1 h2 hne; cases h1 <;> cases h2 <;> simp [mLifeEverlasting] at hne ⊢
  purgatoryHellAndLastJudgment := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro m; cases m <;> intro h <;> cases h
    · intro m1 m2 hne; cases m1 <;> cases m2 <;> simp [mLifeEverlasting] at hne ⊢
    · intro a hbad ha; cases a <;> cases hbad <;> cases ha
    · intro a1 a2 hne; cases a1 <;> cases a2 <;> simp [mLifeEverlasting] at hne ⊢
  newCreationDoctrine := by
    refine ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, canonicalHypostasis_distinct.1, rfl⟩
    intro h; cases h
  pastoralAndCreedalAmenAnchorsIntact := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
      rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro d; cases d <;> intro h <;> cases h
    · intro d1 d2 hne; cases d1 <;> cases d2 <;> simp [mLifeEverlasting] at hne ⊢

/-! ## Section 11: Explicit `= rfl` Projection Theorems over `Ω₀` -/

theorem mHolySpirit_trinity_eq_omega0 : mHolySpirit.trinity = Ω₀.trinity := rfl
theorem mChurchInGodsPlan_privatio_eq_omega0 : mChurchInGodsPlan.privatio = Ω₀.privatio := rfl
theorem mChurchInGodsPlan_intactHost_eq_omega0 :
    mChurchInGodsPlan.intactHost = .faithfulAngel := rfl
theorem mChurchInGodsPlan_fallenAngelHost_eq_omega0 :
    mChurchInGodsPlan.fallenAngelHost = .fallenSatan := rfl
theorem mChurchInGodsPlan_fallenHumanHost_eq_omega0 :
    mChurchInGodsPlan.fallenHumanHost = .fallenHumanAgent := rfl
theorem mForgive_trinity_eq_omega0 : mForgive.trinity = Ω₀.trinity := rfl
theorem mForgive_ecclesial_eq_omega0 : mForgive.ecclesial = Ω₀.ecclesial := rfl
theorem mForgive_originalSin_eq_omega0 : mForgive.originalSin = Ω₀.originalSin := rfl
theorem mForgive_baptismCfg_eq_omega0 :
    mForgive.baptismCfg = Ω₀.toSacramentalConfig .baptismWithVaingloryEvent := rfl
theorem mLifeEverlasting_eschatology_eq_omega0 : mLifeEverlasting.eschatology = Ω₀.eschatology := rfl

/-- All ten W1D models share `Ω₀.trinity` definitionally. -/
theorem w1d_shared_trinity :
    mHolySpirit.trinity = Ω₀.trinity ∧
    mChurchInGodsPlan.christology.trinity = Ω₀.trinity ∧
    mChurchBodyAndTemple.trinity = Ω₀.trinity ∧
    mFourMarks.trinity = Ω₀.trinity ∧
    mHierarchy.trinity = Ω₀.trinity ∧
    mCommunionOfSaints.trinity = Ω₀.trinity ∧
    mMaryMotherOfChurch.trinity = Ω₀.trinity ∧
    mForgive.trinity = Ω₀.trinity ∧
    mResurrection.trinity = Ω₀.trinity ∧
    mLifeEverlasting.trinity = Ω₀.trinity :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All ten W1D models share `Ω₀.ecclesial` definitionally. -/
theorem w1d_shared_ecclesial :
    mHolySpirit.ecclesial = Ω₀.ecclesial ∧
    mChurchInGodsPlan.ecclesial = Ω₀.ecclesial ∧
    mChurchBodyAndTemple.ecclesial = Ω₀.ecclesial ∧
    mFourMarks.ecclesial = Ω₀.ecclesial ∧
    mHierarchy.ecclesial = Ω₀.ecclesial ∧
    mCommunionOfSaints.ecclesial = Ω₀.ecclesial ∧
    mMaryMotherOfChurch.ecclesial = Ω₀.ecclesial ∧
    mForgive.ecclesial = Ω₀.ecclesial ∧
    mResurrection.ecclesial = Ω₀.ecclesial ∧
    mLifeEverlasting.ecclesial = Ω₀.ecclesial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All ten W1D models share `Ω₀.eschatology` definitionally. -/
theorem w1d_shared_eschatology :
    mHolySpirit.eschatology = Ω₀.eschatology ∧
    mChurchInGodsPlan.eschatology = Ω₀.eschatology ∧
    mChurchBodyAndTemple.eschatology = Ω₀.eschatology ∧
    mFourMarks.eschatology = Ω₀.eschatology ∧
    mHierarchy.eschatology = Ω₀.eschatology ∧
    mCommunionOfSaints.eschatology = Ω₀.eschatology ∧
    mMaryMotherOfChurch.eschatology = Ω₀.eschatology ∧
    mForgive.eschatology = Ω₀.eschatology ∧
    mResurrection.eschatology = Ω₀.eschatology ∧
    mLifeEverlasting.eschatology = Ω₀.eschatology :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All nine W1D models with `analogical` / `analogy` share `Ω₀.analogical` definitionally. -/
theorem w1d_shared_analogical :
    mHolySpirit.analogical = Ω₀.analogical ∧
    mChurchInGodsPlan.analogical = Ω₀.analogical ∧
    mChurchBodyAndTemple.analogical = Ω₀.analogical ∧
    mFourMarks.analogical = Ω₀.analogical ∧
    mHierarchy.analogical = Ω₀.analogical ∧
    mCommunionOfSaints.analogical = Ω₀.analogical ∧
    mMaryMotherOfChurch.analogical = Ω₀.analogical ∧
    mResurrection.analogy = Ω₀.analogical ∧
    mLifeEverlasting.analogical = Ω₀.analogical :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All W1D `creator`, `creature`, `primaryCausality`, `secondaryCausality`, and `creationGoodness` fields project from `Ω₀`. -/
theorem w1d_shared_creation_and_causality :
    mHolySpirit.creatorProfile = Ω₀.creator ∧
    mHolySpirit.creatureProfile = Ω₀.creature ∧
    mHolySpirit.primaryCausality = Ω₀.primaryCausality ∧
    mHolySpirit.creationGoodness = Ω₀.creationGoodness ∧
    mChurchInGodsPlan.creatorProfile = Ω₀.creator ∧
    mChurchInGodsPlan.churchCreatureProfile = Ω₀.creature ∧
    mChurchInGodsPlan.creationGoodness = Ω₀.creationGoodness ∧
    mChurchInGodsPlan.privatio = Ω₀.privatio ∧
    mChurchBodyAndTemple.creatorProfile = Ω₀.creator ∧
    mChurchBodyAndTemple.creatureProfile = Ω₀.creature ∧
    mFourMarks.creatorProfile = Ω₀.creator ∧
    mFourMarks.creatureProfile = Ω₀.creature ∧
    mForgive.christPrimaryAuthor = Ω₀.primaryCausality ∧
    mForgive.ministerInstrument = Ω₀.secondaryCausality ∧
    mResurrection.creatorProfile = Ω₀.creator ∧
    mLifeEverlasting.creatorProfile = Ω₀.creator :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All W1D `humanNature`, `originalSin`, and `hypostaticUnion` fields project from `Ω₀`. -/
theorem w1d_shared_anthropology_and_christology :
    mHolySpirit.humanComposition = Ω₀.humanNature ∧
    mHolySpirit.originalSin = Ω₀.originalSin ∧
    mHolySpirit.christology = Ω₀.hypostaticUnion ∧
    mChurchInGodsPlan.christology = Ω₀.hypostaticUnion ∧
    mChurchBodyAndTemple.humanBodySoulTemplate = Ω₀.humanNature ∧
    mChurchBodyAndTemple.christology = Ω₀.hypostaticUnion ∧
    mFourMarks.christology = Ω₀.hypostaticUnion ∧
    mMaryMotherOfChurch.ordinaryOriginalSin = Ω₀.originalSin ∧
    mMaryMotherOfChurch.christology = Ω₀.hypostaticUnion ∧
    mForgive.originalSin = Ω₀.originalSin ∧
    mResurrection.humanNature = Ω₀.humanNature ∧
    mResurrection.originalSin = Ω₀.originalSin ∧
    mResurrection.union = Ω₀.hypostaticUnion :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Matching W1D sacramental configs and moral acts factor through `Ω₀` by `rfl`. -/
theorem w1d_shared_action_and_sacrament_factorization :
    mHolySpirit.baptismWaterCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mChurchBodyAndTemple.baptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mFourMarks.unityBaptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mHierarchy.baptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mHierarchy.emergencySupplyBaptismCfg = Ω₀.toSacramentalConfig .emergencyLayValidBaptism ∧
    mCommunionOfSaints.baptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism ∧
    mForgive.baptismCfg = Ω₀.toSacramentalConfig .baptismWithVaingloryEvent ∧
    mForgive.resistingConcupiscenceAct = Ω₀.toKernelAct .spiritualCombatCharityAct ∧
    mForgive.consentingToSinAct = Ω₀.toKernelAct .subsequentPersonalSinAct ∧
    mResurrection.baptismCfg = Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 12: Strict Non-Vacuous Witness Theorems -/

/--
@non_trivial_witness id=WIT-SPINE-050 register=R1_ONTOLOGY
Proves all ten W1D models share `Ω₀.trinity`, `Ω₀.ecclesial`, and `Ω₀.eschatology`
while preserving strict non-collapse of the three divine Hypostases, ecclesial
communities, and unified `PrivatioBoni` angelic/human hosts.
-/
theorem witness_w1d_shared_trinity_ecclesial_and_privatio_distinct :
    mHolySpirit.trinity = Ω₀.trinity ∧
    mForgive.trinity = Ω₀.trinity ∧
    mChurchInGodsPlan.privatio = Ω₀.privatio ∧
    mLifeEverlasting.eschatology = Ω₀.eschatology ∧
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧
    Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit ∧
    Ω₀.ecclesial.catholicChurch ≠ Ω₀.ecclesial.separatedCommunity ∧
    mChurchInGodsPlan.intactHost ≠ mChurchInGodsPlan.fallenAngelHost ∧
    mChurchInGodsPlan.fallenAngelHost ≠ mChurchInGodsPlan.fallenHumanHost := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact canonicalHypostasis_distinct.1
  · exact canonicalHypostasis_distinct.2.1
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
@non_trivial_witness id=WIT-SPINE-051 register=R2_SACRAMENTAL
Proves `mForgive.baptismCfg` factors directly through
`Ω₀.toSacramentalConfig .baptismWithVaingloryEvent` and separates valid
baptismal/penitential ministry from invalid diaconal/lay attempts as well as
`spiritualCombatCharityAct` from `subsequentPersonalSinAct`.
-/
theorem witness_w1d_forgive_vainglory_factorization_and_separation :
    mForgive.baptismCfg = Ω₀.toSacramentalConfig .baptismWithVaingloryEvent ∧
    mForgive.baptismCfg.sacrament ≠ mForgive.priestPenanceCfg.sacrament ∧
    mForgive.priestPenanceCfg.isValid ≠ mForgive.deaconAttemptCfg.isValid ∧
    mForgive.bishopPenanceCfg.isValid ≠ mForgive.layAttemptCfg.isValid ∧
    mForgive.resistingConcupiscenceAct.evaluateObjective ≠
      mForgive.consentingToSinAct.evaluateObjective ∧
    mForgive.divineForgiverSource ≠ mForgive.humanPenitentSubject := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-SPINE-052 register=R1_ONTOLOGY
Proves multi-element separation across the unified `Ω₀.analogical.Entity`
carrier in `HolySpirit`, `ChurchBodyAndTemple`, `MaryMotherOfChurch`, and
`LifeEverlastingAndAmen`, plus judgment timing separation in `Ω₀.eschatology`.
-/
theorem witness_w1d_analogical_entities_and_eschatology_distinct :
    mHolySpirit.divineSpiritEntity ≠ mHolySpirit.createdWindEntity ∧
    mHolySpirit.believerMemberEntity ≠ mHolySpirit.createdWindEntity ∧
    mChurchBodyAndTemple.christBridegroomEntity ≠ mChurchBodyAndTemple.churchBrideEntity ∧
    mMaryMotherOfChurch.christRedeemerEntity ≠ mMaryMotherOfChurch.maryCreatureEntity ∧
    mMaryMotherOfChurch.maryCreatureEntity ≠ mMaryMotherOfChurch.faithfulCreatureEntity ∧
    mLifeEverlasting.godEssenceEntity ≠ mLifeEverlasting.blessedSoulEntity ∧
    mLifeEverlasting.blessedSoulEntity ≠ mLifeEverlasting.angelicCreatureEntity ∧
    mLifeEverlasting.eschatology.particularTiming ≠ mLifeEverlasting.eschatology.generalTiming := by
  refine ⟨creatorEnt_ne_secondEnt, humanEnt_ne_secondEnt, creatorEnt_ne_humanEnt,
    creatorEnt_ne_humanEnt, humanEnt_ne_secondEnt, creatorEnt_ne_humanEnt,
    humanEnt_ne_secondEnt, ?_⟩
  intro h; cases h

end FormalCCC.Models.Spine.Pillar1W1D
