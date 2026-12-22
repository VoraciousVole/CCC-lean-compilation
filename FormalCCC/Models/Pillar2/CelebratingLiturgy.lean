import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar2.CelebratingLiturgy
import FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy
import FormalCCC.Adjudicated.Pillar2.CelebratingLiturgy

/-!
Constructive non-trivial `Ω₀`-anchored consistency model for Cluster
`P2_04_CelebratingLiturgy` (`CCC 1135..1199`, `B36: 1187..1199`).

Tightened Option B invariants:
1. Imports `FormalCCC.Models.CanonicalUniverse` and projects all 11 shared
   ontological singletons (`trinity`, `creator`, `creature`, `analogical`,
   `primaryCausality`, `creationGoodness`, `privatio`, `humanNature`,
   `hypostaticUnion`, `ecclesial`, `eschatology`) directly from `Ω₀` by `rfl`.
2. Binds `Person := Ω₀.Person`,
   `personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace`
   (explicitly distinct from `isBaptized`, witnessed by a baptized person in
   mortal sin!), and `personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized`.
3. Binds `liturgyAxes := Ω₀.liturgicalEconomy.axes` and
   `trinitarianLiturgy := Ω₀.liturgicalEconomy.trinitarian` by `rfl`.
4. Instantiates all three declared structures (`CanonicalCelebratingLiturgyModel`,
   `CanonicalCelebratingLiturgyBody`, `CelebratingLiturgyInBriefPredicates`) plus
   `toBlindASystem`, and exports strict non-triviality witness theorems
   (`WIT-1720..WIT-1722`).
-/

namespace FormalCCC.Models.Pillar2.CelebratingLiturgy

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy
open FormalCCC.BlindA.Pillar2.CelebratingLiturgy
  (AssemblyOffice NonOrdainedOfficeKind CovenantSignKind WordProclamationElement
   SacredMusicCriterion SacredImageSubject ImageHonorMode AltarSymbolismAspect
   CelebratingLiturgySystem)
open FormalCCC.Adjudicated.Pillar2.CelebratingLiturgy

/-! ## Section 1: Concrete `Ω₀`-Anchored Model Instantiation -/

/--
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Assigns mutually disjoint ritual part slots to ordained, non-ordained, and lay roles.
-/
def canonicalPermittedPart : AssemblyOffice → Nat → Bool
  | .ordainedRole _, n => n % 3 == 0
  | .nonOrdainedRole, n => n % 3 == 1
  | .baptizedFaithful, n => n % 3 == 2

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Concrete `Ω₀`-anchored witness for `CanonicalCelebratingLiturgyModel`.
-/
def canonicalCelebratingLiturgyModel : CanonicalCelebratingLiturgyModel where
  trinity := Ω₀.trinity
  creator := Ω₀.creator
  creature := Ω₀.creature
  analogical := Ω₀.analogical
  primaryCausality := Ω₀.primaryCausality
  creationGoodness := Ω₀.creationGoodness
  privatio := Ω₀.privatio
  humanNature := Ω₀.humanNature
  hypostaticUnion := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  Person := Ω₀.Person
  sampleFaithfulPerson := ⟨.adultConvert, .baptizedInGrace⟩
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace
  personIsBaptized := fun p => (Ω₀.personLedger p).isBaptized
  liturgyAxes := Ω₀.liturgicalEconomy.axes
  trinitarianLiturgy := Ω₀.liturgicalEconomy.trinitarian
  AssemblyParticipant := AssemblyOffice
  ordainedParticipant := .ordainedRole .priest
  nonOrdainedParticipant := .nonOrdainedRole
  layParticipant := .baptizedFaithful
  officeOf := id
  permittedPart := canonicalPermittedPart
  performsPart := canonicalPermittedPart
  iconHonorOf := SacredImageSubject.canonicalHonor
  actionOfWholeChrist := true
  headAndBodyUnited := true
  heavenlyCelebrationWithoutSigns := true
  heavenlyCommunionAndFeast := true
  spiritAndChurchEnableParticipation := true
  earthlySacramentsShareEternalLiturgy := true
  maryInHeavenlyAssembly := true
  eldersOfBothCovenantsInHeaven := true
  heavenlyMultitudeIncluded := true
  isPrivateFunction := false
  isCelebrationOfWholeChurch := true
  unitedUnderEpiscopalAuthority := true
  manifestsAndAffectsWholeBody := true
  affectsMembersByOrderAndRole := true
  prefersCommunalCelebration := true
  assemblyIsBaptizedCommunity := true
  consecratedByRegenerationAndSpirit := true
  sharesChristsOnePriesthood := true
  desiresFullConsciousActiveParticipation := true
  participationIsRightAndObligation := true
  distinctFunctionsAmongMembers := true
  ordainedConsecratedByHolyOrders := true
  actsInPersonaChristiCapitis := true
  ministerIsIconOfChristPriest := true
  bishopPresidesInEucharistMostVisibly := true
  priestsAndDeaconsInCommunionWithBishop := true
  nonOrdainedAssistsCommonPriesthood := true
  nonOrdainedConferredByHolyOrders := false
  nonOrdainedDeterminedByBishops := true
  nonOrdainedCoversOffice := fun _ => true
  nonOrdainedGenuineLiturgicalFunction := true
  wholeAssemblyIsLeitourgos := true
  actsInUnityOfSpirit := true
  wovenFromSignsAndSymbols := true
  rootedInCreationAndCulture := true
  specifiedByOldCovenant := true
  fullyRevealedInChrist := true
  humanBodySpiritNeedsSensibleSigns := true
  socialCommunicationAppliesToGod := true
  creaturelyRealitiesSignifySanctification := true
  socialSignsWashingAnointingBreadCup := true
  includesCovenantSign := fun _ => true
  oldCovenantPrefiguresNewSacraments := true
  christTakesUpCreationAndHealingSigns := true
  christIsMeaningOfCovenantSigns := true
  spiritActsViaChurchSacramentalSigns := true
  abolishesCosmicAndSocialSigns := false
  purifiesAndIntegratesCosmicAndSocialSigns := true
  fulfillsOldCovenantTypes := true
  makesChristSalvationPresent := true
  anticipatesHeavenlyGlory := true
  inseparableAsSignsAndInstruction := true
  inseparableAsAccomplishingSignified := true
  spiritAwakensFaithAndUnderstanding := true
  sacramentsMakeProclaimedWondersPresent := true
  spiritCommunicatesFathersWorkViaSon := true
  dialogueOfFatherAndChildren := true
  wordAccompaniesSymbolicAction := true
  liturgyOfWordIntegral := true
  coversWordElement := fun _ => true
  musicIntegralToSolemnLiturgy := true
  musicLinkedToLiturgicalAction := true
  musicSatisfiesCriterion := fun _ => true
  musicTextsConformToDoctrine := true
  musicFromScriptureAndLiturgy := true
  cannotDepictInvisibleGodhead := true
  incarnationGroundsImageEconomy := true
  iconsConfirmRealIncarnation := true
  imageAndWordIlluminateEachOther := true
  iconsDisplayedInChurchesAndHomes := true
  iconsMoveToContemplation := true
  iconsOfChristAndSaintsVenerable := true
  sundayIsFirstAndEighthDay := true
  sundayPreeminentEucharistAssembly := true
  easterIsFeastOfFeasts := true
  nicaeaEquinoxFullMoonRule := true
  eastWestSeekingCommonDate := true
  yearUnfoldsWholeMystery := true
  incarnationCycleSharesPaschalFruits := true
  maryHonoredSpecially := true
  saintsMemorialsProclaimPasch := true
  hoursSanctifyDayAndNight := true
  hoursUnitePsalmsWordAndHymns := true
  hoursPublicPrayerOfWholePeople := true
  hoursExtendEucharist := true
  todayOfPaschalMystery := true
  tiedExclusivelyToOnePlace := false
  christIsTrueSpiritualTemple := true
  faithfulAreLivingStones := true
  visibleBuildingsSignifyLivingChurch := true
  altarSignifiesAspect := fun _ => true
  tabernacleWorthyAndSecure := true
  tabernacleFostersRealPresenceAdoration := true
  chrismAndOilsReservedInSanctuary := true
  cathedraSignifiesPresidency := true
  amboHonorsWordDignity := true
  hasBaptistryAndFont := true
  hasPenanceSpace := true
  invitesRecollectionAndSilentPrayer := true
  eschatologicalFathersHouse := true
  houseOfGodSonPresenceWorshipped := true
  apostlesInHeavenlyLiturgy := Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  christReceivesAdorationOnly := SacredImageSubject.canonicalHonor .christIncarnate = .adoration
  creaturesReceiveVenerationOnly :=
    ∀ s : SacredImageSubject, s ≠ .christIncarnate → SacredImageSubject.canonicalHonor s = .veneration
  sundayChristianFamilyDay := Ω₀.liturgicalEconomy.axes.orderedToSundayAndLiturgicalYear = true
  sundayJoyAndRestFromWork := Ω₀.creationGoodness.everyCreatedNatureGood = true
  sundayFoundationAndKernel := Ω₀.liturgicalEconomy.axes.isCanonical = true
  liturgicalYearAscensionPentecostHope := Ω₀.eschatology.generalIncludesBodilyResurrection = true
  sanctoralIncludesApostles := Ω₀.ecclesial.foundation.builtOnTwelveApostles = true
  sanctoralUnitedWithHeaven := Ω₀.ecclesial.marks.isHoly = true
  hoursCanticlesAndBlessings := Ω₀.liturgicalEconomy.trinitarian.spiritAnamnesis = true
  hoursImploresSpiritOnWorld := Ω₀.liturgicalEconomy.trinitarian.spiritEpiclesis = true
  visibleChurchImageOfHeavenlyJerusalem := Ω₀.eschatology.newHeavensAndNewEarth = true
  publicWorshipToGloryOfTrinity :=
    Ω₀.trinity.father ≠ Ω₀.trinity.son ∧ Ω₀.trinity.son ≠ Ω₀.trinity.holySpirit

/-! ## Section 2: Exact `= rfl` `Ω₀` Projection Theorem -/

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
Proves all 11 shared singletons, `Person`, `personLedger` grace/baptism accessors,
and `SacramentsExt` liturgical records project from `Ω₀` definitionally by `rfl`.
-/
theorem celebratingLiturgy_projects_omega0_by_rfl :
    canonicalCelebratingLiturgyModel.trinity = Ω₀.trinity ∧
    canonicalCelebratingLiturgyModel.creator = Ω₀.creator ∧
    canonicalCelebratingLiturgyModel.creature = Ω₀.creature ∧
    canonicalCelebratingLiturgyModel.analogical = Ω₀.analogical ∧
    canonicalCelebratingLiturgyModel.primaryCausality = Ω₀.primaryCausality ∧
    canonicalCelebratingLiturgyModel.creationGoodness = Ω₀.creationGoodness ∧
    canonicalCelebratingLiturgyModel.privatio = Ω₀.privatio ∧
    canonicalCelebratingLiturgyModel.humanNature = Ω₀.humanNature ∧
    canonicalCelebratingLiturgyModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalCelebratingLiturgyModel.ecclesial = Ω₀.ecclesial ∧
    canonicalCelebratingLiturgyModel.eschatology = Ω₀.eschatology ∧
    canonicalCelebratingLiturgyModel.Person = Ω₀.Person ∧
    canonicalCelebratingLiturgyModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace) ∧
    canonicalCelebratingLiturgyModel.personIsBaptized =
      (fun p => (Ω₀.personLedger p).isBaptized) ∧
    canonicalCelebratingLiturgyModel.liturgyAxes = Ω₀.liturgicalEconomy.axes ∧
    canonicalCelebratingLiturgyModel.trinitarianLiturgy = Ω₀.liturgicalEconomy.trinitarian :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Body, Implicit-Premise Bundle, `B36` *In Brief*, & `BlindA` Instantiation -/

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Proves `canonicalCelebratingLiturgyModel` satisfies `CanonicalCelebratingLiturgyBody`.
-/
theorem canonicalCelebratingLiturgyBody :
    CanonicalCelebratingLiturgyBody canonicalCelebratingLiturgyModel where
  kernelLiturgySync :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     Ω₀.trinity.threeDistinctHypostases.1, Ω₀.trinity.threeDistinctHypostases.2.1, rfl⟩
  personGraceDisposition := ⟨rfl, rfl⟩
  whoAndHeavenlyLiturgy :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  communityAndOrders :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  orderedParticipantsAndExclusiveOffices := by
    refine ⟨?_, ?_, ?_, ⟨.priest, rfl⟩, rfl, rfl, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro p part; rfl
    · intro p hp heq
      rcases hp with ⟨r, hr⟩
      rw [hr] at heq
      cases heq
  signsAndWordAction :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  wordMusicImagesTimeAndSpace :=
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
@provenance ccc_id=1193 span=0..329 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Concrete `IP-1720..IP-1728` bundle closing `B36` on `canonicalCelebratingLiturgyModel`.
-/
theorem canonicalCelebratingLiturgyIPs :
    CelebratingLiturgyImplicitPremiseBundle
      (canonicalCelebratingLiturgyModel.eldersOfBothCovenantsInHeaven = true)
      canonicalCelebratingLiturgyModel.apostlesInHeavenlyLiturgy
      (canonicalCelebratingLiturgyModel.iconsOfChristAndSaintsVenerable = true)
      canonicalCelebratingLiturgyModel.christReceivesAdorationOnly
      canonicalCelebratingLiturgyModel.creaturesReceiveVenerationOnly
      (canonicalCelebratingLiturgyModel.sundayPreeminentEucharistAssembly = true)
      canonicalCelebratingLiturgyModel.sundayChristianFamilyDay
      canonicalCelebratingLiturgyModel.sundayJoyAndRestFromWork
      (canonicalCelebratingLiturgyModel.sundayIsFirstAndEighthDay = true)
      canonicalCelebratingLiturgyModel.sundayFoundationAndKernel
      (canonicalCelebratingLiturgyModel.yearUnfoldsWholeMystery = true)
      canonicalCelebratingLiturgyModel.liturgicalYearAscensionPentecostHope
      (canonicalCelebratingLiturgyModel.maryHonoredSpecially = true ∧
        canonicalCelebratingLiturgyModel.saintsMemorialsProclaimPasch = true)
      (canonicalCelebratingLiturgyModel.earthlySacramentsShareEternalLiturgy = true)
      canonicalCelebratingLiturgyModel.sanctoralIncludesApostles
      canonicalCelebratingLiturgyModel.sanctoralUnitedWithHeaven
      (canonicalCelebratingLiturgyModel.hoursUnitePsalmsWordAndHymns = true)
      canonicalCelebratingLiturgyModel.hoursCanticlesAndBlessings
      canonicalCelebratingLiturgyModel.hoursImploresSpiritOnWorld
      (canonicalCelebratingLiturgyModel.eschatologicalFathersHouse = true)
      canonicalCelebratingLiturgyModel.visibleChurchImageOfHeavenlyJerusalem
      (canonicalCelebratingLiturgyModel.houseOfGodSonPresenceWorshipped = true)
      canonicalCelebratingLiturgyModel.publicWorshipToGloryOfTrinity where
  ip1720 := ⟨fun _ => rfl⟩
  ip1721 := ⟨fun _ => ⟨rfl, fun s hne => by cases s <;> first | exact absurd rfl hne | rfl⟩⟩
  ip1722 := ⟨fun _ => ⟨rfl, rfl⟩⟩
  ip1723 := ⟨fun _ => rfl⟩
  ip1724 := ⟨fun _ => rfl⟩
  ip1725 := ⟨fun _ => rfl, fun _ _ => rfl⟩
  ip1726 := ⟨fun _ => rfl, fun _ => rfl⟩
  ip1727 := ⟨fun _ => rfl⟩
  ip1728 := ⟨fun _ => ⟨Ω₀.trinity.threeDistinctHypostases.1, Ω₀.trinity.threeDistinctHypostases.2.1⟩⟩

/--
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL
@provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Instantiates `CelebratingLiturgyInBriefPredicates` over `canonicalCelebratingLiturgyModel`.
-/
theorem canonicalCelebratingLiturgyInBrief :
    CelebratingLiturgyInBriefPredicates canonicalCelebratingLiturgyModel :=
  adjudicated_entails_B36_complete
    canonicalCelebratingLiturgyModel
    canonicalCelebratingLiturgyBody
    canonicalCelebratingLiturgyIPs

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Canonical `BlindA` system derived from `canonicalCelebratingLiturgyModel`.
-/
def canonicalBlindACelebratingLiturgySystem :
    CelebratingLiturgySystem canonicalCelebratingLiturgyModel.AssemblyParticipant :=
  toBlindASystem
    canonicalCelebratingLiturgyModel
    canonicalCelebratingLiturgyBody
    (fun _ => rfl)

/-! ## Section 4: Strict Non-Vacuous Witnesses (`WIT-1720..WIT-1722`) -/

/--
@non_trivial_witness id=WIT-1720 register=R2_SACRAMENTAL
Proves pairwise distinctness among ordained, non-ordained, and lay assembly
participants with disjoint ritual part assignments and distinct Trinitarian Hypostases.
-/
theorem witness_assembly_participants_and_offices_distinct :
    canonicalCelebratingLiturgyModel.ordainedParticipant ≠
      canonicalCelebratingLiturgyModel.nonOrdainedParticipant ∧
    canonicalCelebratingLiturgyModel.ordainedParticipant ≠
      canonicalCelebratingLiturgyModel.layParticipant ∧
    canonicalCelebratingLiturgyModel.nonOrdainedParticipant ≠
      canonicalCelebratingLiturgyModel.layParticipant ∧
    canonicalCelebratingLiturgyModel.performsPart
      canonicalCelebratingLiturgyModel.ordainedParticipant 0 = true ∧
    canonicalCelebratingLiturgyModel.performsPart
      canonicalCelebratingLiturgyModel.nonOrdainedParticipant 0 = false ∧
    canonicalCelebratingLiturgyModel.performsPart
      canonicalCelebratingLiturgyModel.nonOrdainedParticipant 1 = true ∧
    canonicalCelebratingLiturgyModel.performsPart
      canonicalCelebratingLiturgyModel.layParticipant 2 = true ∧
    canonicalCelebratingLiturgyModel.trinity.father ≠
      canonicalCelebratingLiturgyModel.trinity.son ∧
    canonicalCelebratingLiturgyModel.trinity.son ≠
      canonicalCelebratingLiturgyModel.trinity.holySpirit := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1721 register=R2_SACRAMENTAL
Proves strict separation of icon honor modes (Christ adored vs. creatures venerated)
and proves `personHasSanctifyingGrace` separates `⟨.adultConvert, .baptizedInGrace⟩`
from `⟨.adultConvert, .baptizedMortalSinCharacterIntact⟩` while `personIsBaptized`
remains `true` for both on the exact same `CanonicalPersonId`.
-/
theorem witness_icon_honor_and_grace_distinct_from_baptism :
    let p_graced : Ω₀.Person := ⟨.adultConvert, .baptizedInGrace⟩
    let p_lapsed : Ω₀.Person := Ω₀.stepAct p_graced .calumnyAct
    canonicalCelebratingLiturgyModel.iconHonorOf .christIncarnate ≠
      canonicalCelebratingLiturgyModel.iconHonorOf .motherOfGod ∧
    canonicalCelebratingLiturgyModel.iconHonorOf .christIncarnate = .adoration ∧
    canonicalCelebratingLiturgyModel.iconHonorOf .motherOfGod = .veneration ∧
    canonicalCelebratingLiturgyModel.iconHonorOf .holyAngels = .veneration ∧
    canonicalCelebratingLiturgyModel.iconHonorOf .saintsAndJust = .veneration ∧
    p_graced ≠ p_lapsed ∧
    p_graced.id = p_lapsed.id ∧
    canonicalCelebratingLiturgyModel.personIsBaptized p_graced = true ∧
    canonicalCelebratingLiturgyModel.personIsBaptized p_lapsed = true ∧
    canonicalCelebratingLiturgyModel.personHasSanctifyingGrace p_graced = true ∧
    canonicalCelebratingLiturgyModel.personHasSanctifyingGrace p_lapsed = false := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> intro h <;> cases h

/--
@non_trivial_witness id=WIT-1722 register=R1_ONTOLOGY
Proves joint satisfaction of `CanonicalCelebratingLiturgyBody`,
`CelebratingLiturgyInBriefPredicates`, `liturgyAxes` agreement with `BlindA`, and
distinct liturgical rites (`romanLatin ≠ byzantine`) in `Ω₀.liturgicalEconomy`.
-/
theorem witness_body_inbrief_and_rite_diversity :
    CanonicalCelebratingLiturgyBody canonicalCelebratingLiturgyModel ∧
    CelebratingLiturgyInBriefPredicates canonicalCelebratingLiturgyModel ∧
    canonicalBlindACelebratingLiturgySystem.axes = Ω₀.liturgicalEconomy.axes ∧
    Ω₀.liturgicalEconomy.diversity.primaryRite ≠
      Ω₀.liturgicalEconomy.diversity.secondaryRite :=
  ⟨canonicalCelebratingLiturgyBody,
   canonicalCelebratingLiturgyInBrief,
   rfl,
   Ω₀.liturgicalEconomy.diversity.distinctRites⟩

end FormalCCC.Models.Pillar2.CelebratingLiturgy
