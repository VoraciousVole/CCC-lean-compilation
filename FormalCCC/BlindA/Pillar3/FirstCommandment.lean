import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3

/-!
Track-A (`BlindA`) formalization of Pillar 3, Cluster `P3_17_FirstCommandment`
(`CCC 2083..2141`, 59 paragraphs: `R1=8, R2=1, R3=47, R4=3`, *In Brief* `B61:2133..2141`).

Covers:
1. Monotheistic foundations and the call to total love of God (`CCC 2083..2086`).
2. Theological virtues of faith, hope, and charity and opposed sins (`CCC 2087..2094`).
3. Virtue of religion: adoration, prayer, sacrifice, promises, and vows (`CCC 2095..2103`).
4. Individual and social duty of worship and civil religious liberty (`CCC 2104..2109`).
5. Superstition, idolatry, divination, magic, and irreligion (`CCC 2110..2122`).
6. Atheism, agnosticism, dignity, and subjective imputability (`CCC 2123..2128`).
7. Sacred images: Old Testament types, Incarnation economy, and `venerateDulia` vs. `adoreLatria` (`CCC 2129..2132`).
8. *In Brief* (`B61:2133..2141`) entailment theorems and non-trivial anti-collapse checks.

Strict epistemic silo: Track A imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All prose comments are original paraphrases.
-/

namespace FormalCCC.BlindA.Pillar3.FirstCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-!
### 1. Monotheistic Foundations and Call to Love (`CCC 2083..2086`)
@provenance ccc_id=2083 span=0..438 register=R3_DEONTIC
@provenance ccc_id=2084 span=0..421 register=R3_DEONTIC
@provenance ccc_id=2085 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=2086 span=0..590 register=R1_ONTOLOGY
-/

/-- Foundation tying the first Decalogue precept to God's prior love and unique lordship. -/
structure FirstCommandmentFoundation where
  creator : CreatorDomain
  creature : CreatureDomain
  godLovesFirst : Bool
  oneTrueGodOnly : Bool
  savingActionRevealsGod : Bool
  manReflectsDivineImage : Bool
  unchangingFaithfulJust : Bool
  almightyMercifulBeneficent : Bool
  groundsTheologicalVirtues : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `FirstCommandmentFoundation`. -/
def FirstCommandmentFoundation.isCanonical (f : FirstCommandmentFoundation) : Bool :=
  f.creator.isInfinite &&
  f.creator.isSimple &&
  f.creator.isEternal &&
  f.creature.isFinite &&
  f.godLovesFirst &&
  f.oneTrueGodOnly &&
  f.savingActionRevealsGod &&
  f.manReflectsDivineImage &&
  f.unchangingFaithfulJust &&
  f.almightyMercifulBeneficent &&
  f.groundsTheologicalVirtues

/-- Creator and creature subjects remain disjoint across the first commandment horizon. -/
theorem foundation_creator_creature_disjoint (f : FirstCommandmentFoundation) :
    DomainSubject.divine f.creator ≠ DomainSubject.creature f.creature :=
  creator_ne_creature f.creator f.creature

/-!
### 2. Theological Virtues and Sins Against Faith, Hope, and Charity (`CCC 2087..2094`)
@provenance ccc_id=2087 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2088 span=0..544 register=R3_DEONTIC
@provenance ccc_id=2089 span=0..437 register=R3_DEONTIC
@provenance ccc_id=2090 span=0..390 register=R3_DEONTIC
@provenance ccc_id=2091 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2092 span=0..276 register=R3_DEONTIC
@provenance ccc_id=2093 span=0..215 register=R3_DEONTIC
@provenance ccc_id=2094 span=0..716 register=R3_DEONTIC
-/

/-- Modes of failing against theological faith (`CCC 2088..2089`). -/
inductive FaithSinKind where
  | voluntaryDoubt
  | involuntaryDoubt
  | incredulity
  | heresy
  | apostasy
  | schism
  deriving DecidableEq, Repr, BEq

/-- True iff the mode represents a culpable breach rather than uncultivated hesitation. -/
def FaithSinKind.isObjectivelyCulpable (k : FaithSinKind) : Bool :=
  match k with
  | .involuntaryDoubt => false
  | _ => true

/-- True iff the offense presupposes prior baptismal incorporation (heresy). -/
def FaithSinKind.requiresPriorBaptism (k : FaithSinKind) : Bool :=
  match k with
  | .heresy => true
  | _ => false

/-- Specification of faith duty and vigilance (`CCC 2087..2089`). -/
structure FaithDutySpec where
  moralLifeRootedInFaith : Bool
  obligationToBelieveAndWitness : Bool
  mustNourishAndProtectFaith : Bool
  involuntaryDoubtNotSameAsIncredulity : Bool
  heresyRequiresPostBaptismalObstinacy : Bool
  apostasyIsTotalRepudiation : Bool
  schismRefusesCommunionWithPontiff : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `FaithDutySpec`. -/
def FaithDutySpec.isCanonical (s : FaithDutySpec) : Bool :=
  s.moralLifeRootedInFaith &&
  s.obligationToBelieveAndWitness &&
  s.mustNourishAndProtectFaith &&
  s.involuntaryDoubtNotSameAsIncredulity &&
  s.heresyRequiresPostBaptismalObstinacy &&
  s.apostasyIsTotalRepudiation &&
  s.schismRefusesCommunionWithPontiff

/-- Assessment record pairing a faith-sin mode with baptismal status and cultivation flag. -/
structure FaithOffenseCase where
  kind : FaithSinKind
  isBaptized : Bool
  deliberatelyCultivated : Bool
  deriving DecidableEq, Repr, BEq

/-- Classifies whether a concrete faith-offense case breaches divine-catholic faith duties. -/
def FaithOffenseCase.isSinAgainstFaith (c : FaithOffenseCase) : Bool :=
  match c.kind with
  | .involuntaryDoubt => c.deliberatelyCultivated
  | .heresy => c.isBaptized
  | _ => true

/-- Uncultivated involuntary hesitation does not equal willful refusal of belief. -/
theorem involuntary_doubt_uncultivated_not_sin :
    FaithOffenseCase.isSinAgainstFaith
      { kind := .involuntaryDoubt, isBaptized := true, deliberatelyCultivated := false } = false := by
  rfl

/-- Distinctness of heresy, apostasy, and schism as separate categories. -/
theorem faith_sin_categories_distinct :
    FaithSinKind.heresy ≠ FaithSinKind.apostasy ∧
    FaithSinKind.apostasy ≠ FaithSinKind.schism ∧
    FaithSinKind.heresy ≠ FaithSinKind.schism := by
  decide

/-- Modes of failing against theological hope (`CCC 2091..2092`). -/
inductive HopeSinKind where
  | despair
  | presumptionOwnCapacity
  | presumptionMercyWithoutConversion
  deriving DecidableEq, Repr, BEq

/-- Specification of hope grounded in divine assistance and beatific vision (`CCC 2090..2092`). -/
structure HopeDutySpec where
  cooperation : GraceFreeWillCooperation
  manCannotRespondByOwnPowersAlone : Bool
  expectsDivineBlessingAndBeatificVision : Bool
  fearsOffendingDivineLove : Bool
  despairViolatesGoodnessJusticeMercy : Bool
  rejectsSelfSavingPresumption : Bool
  rejectsMercyWithoutConversionPresumption : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `HopeDutySpec`. -/
def HopeDutySpec.isCanonical (s : HopeDutySpec) : Bool :=
  s.cooperation.grace.gratuitouslyGiven &&
  s.manCannotRespondByOwnPowersAlone &&
  s.expectsDivineBlessingAndBeatificVision &&
  s.fearsOffendingDivineLove &&
  s.despairViolatesGoodnessJusticeMercy &&
  s.rejectsSelfSavingPresumption &&
  s.rejectsMercyWithoutConversionPresumption

/-- Both Pelagian self-salvation and antinomian presumption oppose canonical hope. -/
theorem hope_presumptions_distinct_from_despair :
    HopeSinKind.despair ≠ HopeSinKind.presumptionOwnCapacity ∧
    HopeSinKind.despair ≠ HopeSinKind.presumptionMercyWithoutConversion ∧
    HopeSinKind.presumptionOwnCapacity ≠ HopeSinKind.presumptionMercyWithoutConversion := by
  decide

/-- Modes of failing against theological charity (`CCC 2094`). -/
inductive CharitySinKind where
  | indifference
  | ingratitude
  | lukewarmness
  | acedia
  | hatredOfGod
  deriving DecidableEq, Repr, BEq

/-- True iff the charity offense actively curses divine goodness out of pride. -/
def CharitySinKind.isPridefulHatred (k : CharitySinKind) : Bool :=
  match k with
  | .hatredOfGod => true
  | _ => false

/-- Specification of total charity ordered toward God above all creatures (`CCC 2093..2094`). -/
structure CharityDutySpec where
  respondsToDivineLove : Bool
  lovesGodAboveAllThings : Bool
  lovesCreaturesForGod : Bool
  rejectsIndifference : Bool
  rejectsIngratitude : Bool
  rejectsLukewarmness : Bool
  rejectsAcedia : Bool
  rejectsHatredOfGod : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `CharityDutySpec`. -/
def CharityDutySpec.isCanonical (s : CharityDutySpec) : Bool :=
  s.respondsToDivineLove &&
  s.lovesGodAboveAllThings &&
  s.lovesCreaturesForGod &&
  s.rejectsIndifference &&
  s.rejectsIngratitude &&
  s.rejectsLukewarmness &&
  s.rejectsAcedia &&
  s.rejectsHatredOfGod

/-- Bundles the three theological-virtue duties referenced by the first commandment (`CCC 2086..2094`). -/
structure TheologicalVirtuesTriad where
  faithDuty : FaithDutySpec
  hopeDuty : HopeDutySpec
  charityDuty : CharityDutySpec
  informMoralVirtues : Bool
  coversAllThreeVirtues : TheologicalVirtueKind → Bool
  allThreeCovered :
    coversAllThreeVirtues .faith = true ∧
    coversAllThreeVirtues .hope = true ∧
    coversAllThreeVirtues .charity = true

/-- Canonical check for `TheologicalVirtuesTriad`. -/
def TheologicalVirtuesTriad.isCanonical (t : TheologicalVirtuesTriad) : Bool :=
  t.faithDuty.isCanonical &&
  t.hopeDuty.isCanonical &&
  t.charityDuty.isCanonical &&
  t.informMoralVirtues

/-!
### 3. Virtue of Religion: Adoration, Prayer, Sacrifice, Promises & Vows (`CCC 2095..2103`)
@provenance ccc_id=2095 span=0..236 register=R3_DEONTIC
@provenance ccc_id=2096 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2097 span=0..430 register=R4_PASTORAL
@provenance ccc_id=2098 span=0..361 register=R3_DEONTIC
@provenance ccc_id=2099 span=0..222 register=R3_DEONTIC
@provenance ccc_id=2100 span=0..566 register=R4_PASTORAL
@provenance ccc_id=2101 span=0..403 register=R3_DEONTIC
@provenance ccc_id=2102 span=0..433 register=R3_DEONTIC
@provenance ccc_id=2103 span=0..615 register=R3_DEONTIC
-/

/-- Looks up a canonical paragraph node directly from `FormalCCC.Structure.p3Chunk08`. -/
private def lookupP3Chunk08 (cid : Nat) : ParagraphNode :=
  (p3Chunk08.find? (·.cccId == cid)).getD {
    cccId := cid,
    pillar := 3,
    hierarchyPath := [],
    isInBrief := false,
    summarizesBodyIds := [],
    summarizedByInBriefIds := [],
    textSha256 := "",
    charLength := 0,
    editionNote := none,
    marginCrossRefs := [],
    footnotes := [],
    primaryRegister := .R4_PASTORAL,
    secondaryRegisters := []
  }

/-- Any found element of `p3Chunk08` belongs to `p3Chunk08`. -/
private theorem lookupP3Chunk08_mem (cid : Nat)
    (h : (p3Chunk08.find? (·.cccId == cid)).isSome = true) :
    lookupP3Chunk08 cid ∈ p3Chunk08 := by
  unfold lookupP3Chunk08
  cases hfind : p3Chunk08.find? (·.cccId == cid) with
  | none => simp [hfind] at h
  | some n =>
    simp only [Option.getD_some]
    exact List.mem_of_find?_eq_some hfind

/-- Canonical `ParagraphNode` for `CCC 2097` (`R4_PASTORAL`, sourced from `p3Chunk08`). -/
def node2097 : ParagraphNode := lookupP3Chunk08 2097

/-- Structural `PastoralAnchor` binding `CCC 2097` (humble adoration liberating from idolatry). -/
def firstCmdPastoral2097 : PastoralAnchor := {
  node := node2097,
  span := { cccId := 2097, spanStart := 0, spanEnd := 430, register := .R4_PASTORAL },
  isPastoral := by decide,
  validNode := by decide,
  validSpan := by decide
}

/-- Confirms `node2097` is present in the repository structural chunk `p3Chunk08`. -/
theorem node2097_mem_structure : node2097 ∈ p3Chunk08 :=
  lookupP3Chunk08_mem 2097 (by decide)

/-- Canonical `ParagraphNode` for `CCC 2100` (`R4_PASTORAL`, sourced from `p3Chunk08`). -/
def node2100 : ParagraphNode := lookupP3Chunk08 2100

/-- Structural `PastoralAnchor` binding `CCC 2100` (interior sacrifice united to Christ's cross). -/
def firstCmdPastoral2100 : PastoralAnchor := {
  node := node2100,
  span := { cccId := 2100, spanStart := 0, spanEnd := 566, register := .R4_PASTORAL },
  isPastoral := by decide,
  validNode := by decide,
  validSpan := by decide
}

/-- Confirms `node2100` is present in the repository structural chunk `p3Chunk08`. -/
theorem node2100_mem_structure : node2100 ∈ p3Chunk08 :=
  lookupP3Chunk08_mem 2100 (by decide)

/-- Forms of prayer fulfilling the first commandment (`CCC 2098`). -/
inductive PrayerFormKind where
  | praise
  | thanksgiving
  | intercession
  | petition
  deriving DecidableEq, Repr, BEq

/-- Sacraments that inherently involve binding promises to God (`CCC 2101`). -/
inductive PromiseSacramentKind where
  | baptism
  | confirmation
  | matrimony
  | holyOrders
  deriving DecidableEq, Repr, BEq

/-- Principal acts of the virtue of religion (`CCC 2095..2103`). -/
inductive ReligionActKind where
  | adoration
  | prayer
  | sacrifice
  | promise
  | vow
  | evangelicalCounselVow
  deriving DecidableEq, Repr, BEq

/-- Structural conditions defining a valid religious vow (`CCC 2102..2103`). -/
structure VowSpec where
  isDeliberate : Bool
  isFree : Bool
  madeToGod : Bool
  possibleGood : Bool
  betterGood : Bool
  evangelicalCounsel : Bool
  churchMayDispenseForProportionateReason : Bool
  deriving DecidableEq, Repr, BEq

/-- Valid religious vow requires deliberate, free dedication of a possible and better good to God. -/
def VowSpec.isValid (v : VowSpec) : Bool :=
  v.isDeliberate && v.isFree && v.madeToGod && v.possibleGood && v.betterGood

/-- Specification of the virtue of religion (`CCC 2095..2103`). -/
structure VirtueOfReligionSpec where
  justiceRendersDueToGod : Bool
  adorationIsFirstAct : Bool
  adorationAnchor2097 : PastoralAnchor
  adorationAnchorMatches : adorationAnchor2097.node.cccId = 2097
  prayerIndispensableForObedience : Bool
  prayerFormsCovered : PrayerFormKind → Bool
  allPrayerFormsCovered :
    prayerFormsCovered .praise = true ∧
    prayerFormsCovered .thanksgiving = true ∧
    prayerFormsCovered .intercession = true ∧
    prayerFormsCovered .petition = true
  outwardSacrificeNeedsInteriorHeart : Bool
  christsCrossIsOnlyPerfectSacrifice : Bool
  sacrificeAnchor2100 : PastoralAnchor
  sacrificeAnchorMatches : sacrificeAnchor2100.node.cccId = 2100
  sacramentalPromisesCovered : PromiseSacramentKind → Bool
  allSacramentalPromisesCovered :
    sacramentalPromisesCovered .baptism = true ∧
    sacramentalPromisesCovered .confirmation = true ∧
    sacramentalPromisesCovered .matrimony = true ∧
    sacramentalPromisesCovered .holyOrders = true
  exemplarVow : VowSpec
  exemplarVowValid : exemplarVow.isValid = true
  evangelicalCounselsExemplary : Bool
  dispensationAllowedWithProportionateReason : Bool

/-- Canonical check for `VirtueOfReligionSpec`. -/
def VirtueOfReligionSpec.isCanonical (r : VirtueOfReligionSpec) : Bool :=
  r.justiceRendersDueToGod &&
  r.adorationIsFirstAct &&
  r.prayerIndispensableForObedience &&
  r.outwardSacrificeNeedsInteriorHeart &&
  r.christsCrossIsOnlyPerfectSacrifice &&
  r.exemplarVow.isValid &&
  r.evangelicalCounselsExemplary &&
  r.dispensationAllowedWithProportionateReason

/-- External sacrifice lacking interior devotion cannot count as genuine worship (`CCC 2100`). -/
theorem sacrifice_requires_interior_disposition (r : VirtueOfReligionSpec)
    (hcan : r.isCanonical = true) :
    r.outwardSacrificeNeedsInteriorHeart = true ∧ r.christsCrossIsOnlyPerfectSacrifice = true := by
  simp only [VirtueOfReligionSpec.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.2, hcan.1.1.1.2⟩

/-!
### 4. Individual & Social Duty of Worship and Religious Liberty (`CCC 2104..2109`)
@provenance ccc_id=2104 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2105 span=0..810 register=R3_DEONTIC
@provenance ccc_id=2106 span=0..527 register=R3_DEONTIC
@provenance ccc_id=2107 span=0..280 register=R3_DEONTIC
@provenance ccc_id=2108 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2109 span=0..440 register=R3_DEONTIC
-/

/-- Duty to seek truth and worship God paired with natural civil religious liberty (`CCC 2104..2109`). -/
structure ReligiousDutyAndLiberty where
  dutyToSeekAndEmbraceTruth : Bool
  respectForRaysOfTruthInOtherReligions : Bool
  charityAndPatienceTowardErring : Bool
  individualWorshipDuty : Bool
  socialWorshipDuty : Bool
  freeFromCoercionInPrivateAndPublic : Bool
  rootedInHumanPersonDignity : Bool
  appliesEvenWhenOneFailsToSeekTruth : Bool
  civilRecognitionRespectsAllReligiousFreedom : Bool
  isNaturalCivilImmunity : Bool
  isMoralLicenseForError : Bool
  limitsSetByCommonGoodAndMoralOrder : Bool
  notPositivistUnlimitedOrArbitrary : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check for `ReligiousDutyAndLiberty`. -/
def ReligiousDutyAndLiberty.isCanonical (d : ReligiousDutyAndLiberty) : Bool :=
  d.dutyToSeekAndEmbraceTruth &&
  d.respectForRaysOfTruthInOtherReligions &&
  d.charityAndPatienceTowardErring &&
  d.individualWorshipDuty &&
  d.socialWorshipDuty &&
  d.freeFromCoercionInPrivateAndPublic &&
  d.rootedInHumanPersonDignity &&
  d.appliesEvenWhenOneFailsToSeekTruth &&
  d.civilRecognitionRespectsAllReligiousFreedom &&
  d.isNaturalCivilImmunity &&
  !d.isMoralLicenseForError &&
  d.limitsSetByCommonGoodAndMoralOrder &&
  d.notPositivistUnlimitedOrArbitrary

/-- Civil religious liberty protects immunity from coercion without granting a moral right to error. -/
theorem religious_liberty_not_license_for_error (d : ReligiousDutyAndLiberty)
    (hcan : d.isCanonical = true) :
    d.isNaturalCivilImmunity = true ∧
    d.isMoralLicenseForError = false ∧
    d.limitsSetByCommonGoodAndMoralOrder = true := by
  simp only [ReligiousDutyAndLiberty.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
  exact ⟨hcan.1.1.1.2, hcan.1.1.2, hcan.1.2⟩

/-!
### 5. Superstition, Idolatry, Divination, Magic & Irreligion (`CCC 2110..2122`)
@provenance ccc_id=2110 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2111 span=0..441 register=R3_DEONTIC
@provenance ccc_id=2112 span=0..490 register=R3_DEONTIC
@provenance ccc_id=2113 span=0..565 register=R3_DEONTIC
@provenance ccc_id=2114 span=0..320 register=R3_DEONTIC
@provenance ccc_id=2115 span=0..310 register=R3_DEONTIC
@provenance ccc_id=2116 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2117 span=0..713 register=R3_DEONTIC
@provenance ccc_id=2118 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2119 span=0..474 register=R3_DEONTIC
@provenance ccc_id=2120 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2121 span=0..549 register=R3_DEONTIC
@provenance ccc_id=2122 span=0..446 register=R2_SACRAMENTAL
-/

/-- Aristotelian-Thomistic mean distinguishing religion from excess and defect (`CCC 2110`). -/
inductive ReligionDefectMode where
  | virtueOfReligion
  | superstitionExcess
  | irreligionDefect
  deriving DecidableEq, Repr, BEq

/-- Targets that can be idolatrously divinized in place of the one Creator (`CCC 2112..2113`). -/
inductive IdolatryTarget where
  | falseGods
  | demonsOrSatanism
  | power
  | pleasure
  | race
  | ancestors
  | state
  | money
  deriving DecidableEq, Repr, BEq

/-- Attitudes toward the future contrasted with trust in divine providence (`CCC 2115`). -/
inductive ProvidenceAttitude where
  | confidentTrust
  | unhealthyCuriosity
  | improvidence
  deriving DecidableEq, Repr, BEq

/-- Forbidden divination practices attempting to seize control over hidden things (`CCC 2116`). -/
inductive DivinationPractice where
  | demonicRecourse
  | necromancy
  | astrologyOrHoroscopes
  | palmReading
  | omensAndLots
  | clairvoyance
  | mediums
  deriving DecidableEq, Repr, BEq

/-- Forbidden magical or occult practices seeking power over hidden forces (`CCC 2117`). -/
inductive MagicPractice where
  | occultDomination
  | harmfulSorcery
  | charms
  | spiritism
  | traditionalCureExploitation
  deriving DecidableEq, Repr, BEq

/-- Principal offenses of irreligion (`CCC 2118..2121`). -/
inductive IrreligionSinKind where
  | temptingGod
  | sacrilege
  | simony
  deriving DecidableEq, Repr, BEq

/-- Evaluation record contrasting unlawful simony with authorized ministerial support (`CCC 2121..2122`). -/
structure MinisterialOfferingConfig where
  isPurchaseOrSaleOfSpiritualGood : Bool
  determinedByCompetentAuthority : Bool
  needyDeprivedByPoverty : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the offering conforms to authorized church support without simony or excluding the poor. -/
def MinisterialOfferingConfig.isLegitimateOffering (cfg : MinisterialOfferingConfig) : Bool :=
  !cfg.isPurchaseOrSaleOfSpiritualGood &&
  cfg.determinedByCompetentAuthority &&
  !cfg.needyDeprivedByPoverty

/-- True iff the arrangement commits simony (`CCC 2121`). -/
def MinisterialOfferingConfig.isSimony (cfg : MinisterialOfferingConfig) : Bool :=
  cfg.isPurchaseOrSaleOfSpiritualGood

/-- Simony and legitimate ministerial offerings are strictly mutually exclusive (`CCC 2121..2122`). -/
theorem simony_ne_legitimate_offering (cfg : MinisterialOfferingConfig)
    (hsim : cfg.isSimony = true) :
    cfg.isLegitimateOffering = false := by
  simp only [MinisterialOfferingConfig.isSimony] at hsim
  simp [MinisterialOfferingConfig.isLegitimateOffering, hsim]

/-- Prohibiting denial of sacraments to the poor keeps authorized offerings non-exclusionary. -/
theorem needy_deprived_invalidates_offering (cfg : MinisterialOfferingConfig)
    (hdep : cfg.needyDeprivedByPoverty = true) :
    cfg.isLegitimateOffering = false := by
  simp [MinisterialOfferingConfig.isLegitimateOffering, hdep]

/-- Consolidated prohibitions against superstition, idolatry, divination, magic, and irreligion. -/
structure SinsAgainstReligionSpec where
  superstitionIsExcess : Bool
  irreligionIsDefect : Bool
  magicViewOfExternalSignsIsSuperstition : Bool
  polytheismRejected : Bool
  idolatryIncompatibleWithCommunion : Bool
  idolatryTargetsForbidden : IdolatryTarget → Bool
  allIdolatryForbidden : ∀ t : IdolatryTarget, idolatryTargetsForbidden t = true
  godAloneOwnsFutureProvidence : Bool
  allDivinationRejected : DivinationPractice → Bool
  divinationAllRejected : ∀ p : DivinationPractice, allDivinationRejected p = true
  allMagicGravelyContrary : MagicPractice → Bool
  magicAllContrary : ∀ m : MagicPractice, allMagicGravelyContrary m = true
  magicEvenForHealingEndIsEvil : Bool
  irreligionForbidden : IrreligionSinKind → Bool
  allIrreligionForbidden : ∀ s : IrreligionSinKind, irreligionForbidden s = true
  sacrilegeAggravatedAgainstEucharist : Bool
  spiritualGoodsNotPurchasable : Bool
  authorizedOfferingsSupportMinistersWithoutExcludingPoor : Bool

/-- Canonical check for `SinsAgainstReligionSpec`. -/
def SinsAgainstReligionSpec.isCanonical (s : SinsAgainstReligionSpec) : Bool :=
  s.superstitionIsExcess &&
  s.irreligionIsDefect &&
  s.magicViewOfExternalSignsIsSuperstition &&
  s.polytheismRejected &&
  s.idolatryIncompatibleWithCommunion &&
  s.godAloneOwnsFutureProvidence &&
  s.magicEvenForHealingEndIsEvil &&
  s.sacrilegeAggravatedAgainstEucharist &&
  s.spiritualGoodsNotPurchasable &&
  s.authorizedOfferingsSupportMinistersWithoutExcludingPoor

/-- Even a healing purpose cannot make an intrinsically disordered occult act morally good (`CCC 2117, 1753`). -/
theorem magic_evil_even_for_healing_end (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hheal : a.intention.voluntary.primaryEnd.conformsToTrueGood = true) :
    a.evaluateObjective = .morallyEvil := by
  have _ := hheal
  exact intrinsic_evil_object_never_good a hdelib hdis

/-- Excess and defect vices are distinct from the virtue of religion (`CCC 2110`). -/
theorem religion_mean_distinct_from_excess_and_defect :
    ReligionDefectMode.virtueOfReligion ≠ ReligionDefectMode.superstitionExcess ∧
    ReligionDefectMode.virtueOfReligion ≠ ReligionDefectMode.irreligionDefect ∧
    ReligionDefectMode.superstitionExcess ≠ ReligionDefectMode.irreligionDefect := by
  decide

/-!
### 6. Atheism & Agnosticism (`CCC 2123..2128`)
@provenance ccc_id=2123 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2124 span=0..608 register=R3_DEONTIC
@provenance ccc_id=2125 span=0..540 register=R3_DEONTIC
@provenance ccc_id=2126 span=0..375 register=R1_ONTOLOGY
@provenance ccc_id=2127 span=0..363 register=R1_ONTOLOGY
@provenance ccc_id=2128 span=0..247 register=R3_DEONTIC
-/

/-- Forms of atheism distinguished in modern contexts (`CCC 2124`). -/
inductive AtheismForm where
  | practicalMaterialism
  | atheisticHumanism
  | economicLiberationAtheism
  | explicitDenial
  deriving DecidableEq, Repr, BEq

/-- Forms of agnosticism (`CCC 2127`). -/
inductive AgnosticismForm where
  | unknowableTranscendent
  | suspendedJudgment
  deriving DecidableEq, Repr, BEq

/-- Specification of atheism, agnosticism, autonomy, and culpability nuance (`CCC 2123..2128`). -/
structure AtheismAgnosticismSpec where
  atheismIsSinAgainstReligion : Bool
  imputabilityCanBeDiminishedByCircumstances : Bool
  believersWitnessCanObscureGod : Bool
  dignityGroundedInGodNotOpposed : Bool
  exaggeratedAutonomyDistorted : Bool
  agnosticismCanSearchYetOftenPracticalAtheism : Bool
  atheismFormsDistinguished : AtheismForm → Bool
  allAtheismFormsCovered : ∀ f : AtheismForm, atheismFormsDistinguished f = true
  agnosticismFormsDistinguished : AgnosticismForm → Bool
  allAgnosticismFormsCovered : ∀ g : AgnosticismForm, agnosticismFormsDistinguished g = true

/-- Canonical check for `AtheismAgnosticismSpec`. -/
def AtheismAgnosticismSpec.isCanonical (s : AtheismAgnosticismSpec) : Bool :=
  s.atheismIsSinAgainstReligion &&
  s.imputabilityCanBeDiminishedByCircumstances &&
  s.believersWitnessCanObscureGod &&
  s.dignityGroundedInGodNotOpposed &&
  s.exaggeratedAutonomyDistorted &&
  s.agnosticismCanSearchYetOftenPracticalAtheism

/-- Non-culpable invincible ignorance removes subjective imputability while objective disorder remains (`CCC 2125, 1793`). -/
theorem atheism_objective_sin_yet_diminished_imputability_possible (a : MoralAct)
    (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true)
    (hign : a.conscience.invincibleIgnorance = true)
    (hnonneg : a.conscience.culpableNegligence = false) :
    a.evaluateObjective = .morallyEvil ∧ a.evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective a hdelib hdis hign hnonneg

/-!
### 7. Sacred Images: Veneration vs. Adoration (`CCC 2129..2132`)
@provenance ccc_id=2129 span=0..497 register=R1_ONTOLOGY
@provenance ccc_id=2130 span=0..234 register=R4_PASTORAL
@provenance ccc_id=2131 span=0..308 register=R1_ONTOLOGY
@provenance ccc_id=2132 span=0..603 register=R1_ONTOLOGY
-/

/-- Canonical `ParagraphNode` for `CCC 2130` (`R4_PASTORAL`, sourced from `p3Chunk08`). -/
def node2130 : ParagraphNode := lookupP3Chunk08 2130

/-- Structural `PastoralAnchor` binding `CCC 2130` (Old Testament symbolic images pointing to the Word). -/
def firstCmdPastoral2130 : PastoralAnchor := {
  node := node2130,
  span := { cccId := 2130, spanStart := 0, spanEnd := 234, register := .R4_PASTORAL },
  isPastoral := by decide,
  validNode := by decide,
  validSpan := by decide
}

/-- Confirms `node2130` is present in the repository structural chunk `p3Chunk08`. -/
theorem node2130_mem_structure : node2130 ∈ p3Chunk08 :=
  lookupP3Chunk08_mem 2130 (by decide)

/-- Old Testament symbolic figures prefiguring salvation through the incarnate Word (`CCC 2130`). -/
inductive OTImageSymbolKind where
  | bronzeSerpent
  | arkOfCovenant
  | cherubim
  deriving DecidableEq, Repr, BEq

/-- Anchor pairing `CCC 2130` with its symbolic Old Testament figures and New Covenant fulfillments. -/
structure OTImagePrefiguration where
  anchor : PastoralAnchor
  anchorMatches2130 : anchor.node.cccId = 2130
  symbols : List OTImageSymbolKind
  symbolsComplete :
    OTImageSymbolKind.bronzeSerpent ∈ symbols ∧
    OTImageSymbolKind.arkOfCovenant ∈ symbols ∧
    OTImageSymbolKind.cherubim ∈ symbols
  fulfillmentIds : List Nat
  fulfillmentIdsValid : fulfillmentIds.all validParagraphId = true

/-- Distinguishes adoration due to God alone (*latria*) from respectful veneration (*dulia*). -/
inductive WorshipActKind where
  | adoreLatria
  | venerateDulia
  deriving DecidableEq, Repr, BEq

/-- Object toward which a cultic or visual act may be directed (`CCC 2131..2132`). -/
inductive ImageTargetKind where
  | christIncarnate
  | motherOfGod
  | angel
  | saint
  | mereMaterialThing
  | falseIdol
  deriving DecidableEq, Repr, BEq

/-- Evaluates whether directing a worship act to an image target conforms to the first commandment. -/
def isPermissibleImageAct (act : WorshipActKind) (target : ImageTargetKind) : Bool :=
  match act, target with
  | .venerateDulia, .christIncarnate => true
  | .venerateDulia, .motherOfGod => true
  | .venerateDulia, .angel => true
  | .venerateDulia, .saint => true
  | _, _ => false

/-- Respectful veneration and divine adoration are categorically distinct acts. -/
theorem venerate_ne_adore : WorshipActKind.venerateDulia ≠ WorshipActKind.adoreLatria := by
  decide

/-- Directing adoration to any sacred image or mere material object is always forbidden (`CCC 2132`). -/
theorem adoration_of_any_image_forbidden (target : ImageTargetKind) :
    isPermissibleImageAct .adoreLatria target = false := by
  cases target <;> rfl

/-- Respectful veneration toward a mere material thing or idol is equally forbidden (`CCC 2132`). -/
theorem veneration_of_mere_thing_or_idol_forbidden :
    isPermissibleImageAct .venerateDulia .mereMaterialThing = false ∧
    isPermissibleImageAct .venerateDulia .falseIdol = false := by
  decide

/-- Theology of sacred images grounded in the Hypostatic Union (`CCC 2129..2132`). -/
structure SacredImageTheology where
  incarnation : HypostaticUnion
  incarnationCanonical : incarnation.isCanonical = true
  otTranscendenceForbadeDirectDivineRepresentation : Bool
  otPrefiguration : OTImagePrefiguration
  nicaea787JustifiedVeneration : Bool
  newEconomyGroundedInIncarnation : Bool
  honorPassesToPrototype : Bool
  directedToPrototypeNotMaterialThing : Bool
  adorationReservedToGodAlone : Bool

/-- Canonical check for `SacredImageTheology`. -/
def SacredImageTheology.isCanonical (si : SacredImageTheology) : Bool :=
  si.incarnation.isCanonical &&
  si.otTranscendenceForbadeDirectDivineRepresentation &&
  si.nicaea787JustifiedVeneration &&
  si.newEconomyGroundedInIncarnation &&
  si.honorPassesToPrototype &&
  si.directedToPrototypeNotMaterialThing &&
  si.adorationReservedToGodAlone

/-- Incarnation grounds non-idolatrous veneration of Christ's icon while reserving adoration to God alone. -/
theorem incarnation_permits_veneration_not_adoration (si : SacredImageTheology)
    (hcan : si.isCanonical = true) :
    si.incarnation.divineNature ≠ si.incarnation.humanNature ∧
    isPermissibleImageAct .venerateDulia .christIncarnate = true ∧
    isPermissibleImageAct .adoreLatria .christIncarnate = false ∧
    si.honorPassesToPrototype = true ∧
    si.adorationReservedToGodAlone = true := by
  simp only [SacredImageTheology.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨si.incarnation.twoDistinctNatures, rfl, rfl, hcan.1.1.2, hcan.2⟩

/-!
### 8. Consolidated System and *In Brief* (`B61:2133..2141`) Entailments
@provenance ccc_id=2133 span=0..117 register=R3_DEONTIC
@provenance ccc_id=2134 span=0..100 register=R3_DEONTIC
@provenance ccc_id=2135 span=0..256 register=R3_DEONTIC
@provenance ccc_id=2136 span=0..97 register=R3_DEONTIC
@provenance ccc_id=2137 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2138 span=0..157 register=R3_DEONTIC
@provenance ccc_id=2139 span=0..112 register=R3_DEONTIC
@provenance ccc_id=2140 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2141 span=0..139 register=R1_ONTOLOGY
-/

/-- Full formal system for Cluster `P3_17_FirstCommandment` (`CCC 2083..2141`). -/
structure FirstCommandmentSystem where
  foundation : FirstCommandmentFoundation
  virtues : TheologicalVirtuesTriad
  religion : VirtueOfReligionSpec
  dutyAndLiberty : ReligiousDutyAndLiberty
  sinsAgainstReligion : SinsAgainstReligionSpec
  atheismAndAgnosticism : AtheismAgnosticismSpec
  sacredImages : SacredImageTheology

/-- Canonical global check across all subsystems of the first commandment. -/
def FirstCommandmentSystem.isCanonical (sys : FirstCommandmentSystem) : Bool :=
  sys.foundation.isCanonical &&
  sys.virtues.isCanonical &&
  sys.religion.isCanonical &&
  sys.dutyAndLiberty.isCanonical &&
  sys.sinsAgainstReligion.isCanonical &&
  sys.atheismAndAgnosticism.isCanonical &&
  sys.sacredImages.isCanonical

/-- Extracts canonical sub-components from a canonical `FirstCommandmentSystem`. -/
private theorem canonical_parts (sys : FirstCommandmentSystem) (h : sys.isCanonical = true) :
    sys.foundation.isCanonical = true ∧
    sys.virtues.isCanonical = true ∧
    sys.religion.isCanonical = true ∧
    sys.dutyAndLiberty.isCanonical = true ∧
    sys.sinsAgainstReligion.isCanonical = true ∧
    sys.atheismAndAgnosticism.isCanonical = true ∧
    sys.sacredImages.isCanonical = true := by
  simp only [FirstCommandmentSystem.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- *In Brief* `CCC 2133`: total love of the one God summed up by the first precept. -/
theorem inBrief_2133_loveGodTotally (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.foundation.oneTrueGodOnly = true ∧
    sys.foundation.godLovesFirst = true ∧
    sys.virtues.charityDuty.lovesGodAboveAllThings = true := by
  have hp := canonical_parts sys h
  have hf := hp.1
  have hv := hp.2.1
  simp only [FirstCommandmentFoundation.isCanonical, Bool.and_eq_true] at hf
  simp only [TheologicalVirtuesTriad.isCanonical, CharityDutySpec.isCanonical, Bool.and_eq_true] at hv
  exact ⟨hf.1.1.1.1.1.2, hf.1.1.1.1.1.1.2, hv.1.2.1.1.1.1.1.1.2⟩

/-- *In Brief* `CCC 2134`: summons to faith, hope, and love above all else. -/
theorem inBrief_2134_believeHopeLove (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.virtues.coversAllThreeVirtues .faith = true ∧
    sys.virtues.coversAllThreeVirtues .hope = true ∧
    sys.virtues.coversAllThreeVirtues .charity = true ∧
    sys.virtues.faithDuty.obligationToBelieveAndWitness = true ∧
    sys.virtues.hopeDuty.expectsDivineBlessingAndBeatificVision = true ∧
    sys.virtues.charityDuty.lovesGodAboveAllThings = true := by
  have hp := canonical_parts sys h
  have hv := hp.2.1
  simp only [TheologicalVirtuesTriad.isCanonical, FaithDutySpec.isCanonical,
    HopeDutySpec.isCanonical, CharityDutySpec.isCanonical, Bool.and_eq_true] at hv
  exact ⟨sys.virtues.allThreeCovered.1, sys.virtues.allThreeCovered.2.1,
    sys.virtues.allThreeCovered.2.2, hv.1.1.1.1.1.1.1.1.2, hv.1.1.2.1.1.1.1.2,
    hv.1.2.1.1.1.1.1.1.2⟩

/-- *In Brief* `CCC 2135`: adoration, prayer, sacrifice, promises, and vows belong to religion. -/
theorem inBrief_2135_religionActs (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.religion.adorationIsFirstAct = true ∧
    sys.religion.prayerIndispensableForObedience = true ∧
    sys.religion.outwardSacrificeNeedsInteriorHeart = true ∧
    sys.religion.exemplarVow.isValid = true := by
  have hp := canonical_parts sys h
  have hr := hp.2.2.1
  simp only [VirtueOfReligionSpec.isCanonical, Bool.and_eq_true] at hr
  exact ⟨hr.1.1.1.1.1.1.2, hr.1.1.1.1.1.2, hr.1.1.1.1.2, hr.1.1.2⟩

/-- *In Brief* `CCC 2136`: authentic worship obligates both individuals and societies. -/
theorem inBrief_2136_individualAndSocialWorship (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.dutyAndLiberty.individualWorshipDuty = true ∧
    sys.dutyAndLiberty.socialWorshipDuty = true := by
  have hp := canonical_parts sys h
  have hd := hp.2.2.2.1
  simp only [ReligiousDutyAndLiberty.isCanonical, Bool.and_eq_true] at hd
  exact ⟨hd.1.1.1.1.1.1.1.1.1.2, hd.1.1.1.1.1.1.1.1.2⟩

/-- *In Brief* `CCC 2137`: freedom to profess religion privately and publicly within due limits. -/
theorem inBrief_2137_freeReligiousProfession (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.dutyAndLiberty.freeFromCoercionInPrivateAndPublic = true ∧
    sys.dutyAndLiberty.isNaturalCivilImmunity = true ∧
    sys.dutyAndLiberty.isMoralLicenseForError = false := by
  have hp := canonical_parts sys h
  have hd := hp.2.2.2.1
  simp only [ReligiousDutyAndLiberty.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hd
  exact ⟨hd.1.1.1.1.1.1.1.2, hd.1.1.1.2, hd.1.1.2⟩

/-- *In Brief* `CCC 2138`: superstition, idolatry, divination, and magic deviate from true worship. -/
theorem inBrief_2138_superstitionIdolatryDivinationMagic (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.sinsAgainstReligion.magicViewOfExternalSignsIsSuperstition = true ∧
    sys.sinsAgainstReligion.idolatryIncompatibleWithCommunion = true ∧
    (∀ t : IdolatryTarget, sys.sinsAgainstReligion.idolatryTargetsForbidden t = true) ∧
    (∀ p : DivinationPractice, sys.sinsAgainstReligion.allDivinationRejected p = true) ∧
    (∀ m : MagicPractice, sys.sinsAgainstReligion.allMagicGravelyContrary m = true) := by
  have hp := canonical_parts sys h
  have hs := hp.2.2.2.2.1
  simp only [SinsAgainstReligionSpec.isCanonical, Bool.and_eq_true] at hs
  exact ⟨hs.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.2,
    sys.sinsAgainstReligion.allIdolatryForbidden,
    sys.sinsAgainstReligion.divinationAllRejected,
    sys.sinsAgainstReligion.magicAllContrary⟩

/-- *In Brief* `CCC 2139`: tempting God, sacrilege, and simony are forbidden irreligion. -/
theorem inBrief_2139_irreligionForbidden (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    (∀ k : IrreligionSinKind, sys.sinsAgainstReligion.irreligionForbidden k = true) ∧
    sys.sinsAgainstReligion.sacrilegeAggravatedAgainstEucharist = true ∧
    sys.sinsAgainstReligion.spiritualGoodsNotPurchasable = true := by
  have hp := canonical_parts sys h
  have hs := hp.2.2.2.2.1
  simp only [SinsAgainstReligionSpec.isCanonical, Bool.and_eq_true] at hs
  exact ⟨sys.sinsAgainstReligion.allIrreligionForbidden, hs.1.1.2, hs.1.2⟩

/-- *In Brief* `CCC 2140`: rejecting or denying God's existence violates the first commandment. -/
theorem inBrief_2140_atheismSin (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.atheismAndAgnosticism.atheismIsSinAgainstReligion = true ∧
    sys.atheismAndAgnosticism.imputabilityCanBeDiminishedByCircumstances = true := by
  have hp := canonical_parts sys h
  have ha := hp.2.2.2.2.2.1
  simp only [AtheismAgnosticismSpec.isCanonical, Bool.and_eq_true] at ha
  exact ⟨ha.1.1.1.1.1, ha.1.1.1.1.2⟩

/-- *In Brief* `CCC 2141`: sacred-image veneration rests on the Incarnation and honors the prototype. -/
theorem inBrief_2141_sacredImagesVenerationValid (sys : FirstCommandmentSystem)
    (h : sys.isCanonical = true) :
    sys.sacredImages.nicaea787JustifiedVeneration = true ∧
    sys.sacredImages.newEconomyGroundedInIncarnation = true ∧
    isPermissibleImageAct .venerateDulia .christIncarnate = true ∧
    isPermissibleImageAct .adoreLatria .christIncarnate = false := by
  have hp := canonical_parts sys h
  have hsi := hp.2.2.2.2.2.2
  simp only [SacredImageTheology.isCanonical, Bool.and_eq_true] at hsi
  exact ⟨hsi.1.1.1.1.2, hsi.1.1.1.2, rfl, rfl⟩

/-- Combined sanity check ensuring the three `R4_PASTORAL` paragraphs stay anchored to exact IDs. -/
theorem pastoral_anchors_verified (sys : FirstCommandmentSystem) :
    sys.religion.adorationAnchor2097.node.cccId = 2097 ∧
    sys.religion.sacrificeAnchor2100.node.cccId = 2100 ∧
    sys.sacredImages.otPrefiguration.anchor.node.cccId = 2130 :=
  ⟨sys.religion.adorationAnchorMatches,
    sys.religion.sacrificeAnchorMatches,
    sys.sacredImages.otPrefiguration.anchorMatches2130⟩

end FormalCCC.BlindA.Pillar3.FirstCommandment
