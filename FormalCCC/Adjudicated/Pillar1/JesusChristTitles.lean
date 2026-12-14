import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.JesusChristTitles
import FormalCCC.ImplicitPremises.Pillar1.JesusChristTitles

/-!
Adjudicated canonical formalization of Cluster `P1_15_JesusChristTitles`
(`CCC 422..455`, Tier 2, `inBriefBlock_13` / `B13`):
- Locks `CanonicalJesusChristTitlesModel`, `CanonicalJesusChristTitlesBody`
  (`CCC 422..451`), and `JesusChristTitlesInBriefPredicates` (`CCC 452..455`).
- Independently audits and strengthens `BlindA.Pillar1.JesusChristTitles`:
  1. Verifies all `7` `R4_PASTORAL` anchors (`425..429, 435, 451`) via
     `Kernel.Pastoral`, explicitly checking `disposesToOpenReception = true` on
     `lpa425`, `lpa428`, and `lpa451` and capturing literal catechetical/prayer
     commitments in `CanonicalJesusChristTitlesBody`.
  2. Verifies all primary and secondary registers across `422..455`, including
     `R3_DEONTIC` on `428, 431, 450, 454` and `R2_SACRAMENTAL` on `424, 435, 436, 451`.
  3. Enforces full pairwise distinctness on `MessianicOfficeKind` (`436`, fixing
     Track A's omitted `king ≠ prophet` pair), full pairwise distinctness on
     `MessianicAnointingPole` (`438`), and fourfold OT adoptive typology (`441`).
  4. Expands `422..424`, `430..434`, `436..445`, and `446..450` from coarse `Bool`
     summaries into explicit structured propositions plus
     `good_end_and_consequences_cannot_redeem_intrinsic_evil` on `450`.
  5. Isolates cross-cluster `HypostaticUnion.isCanonical` linkage (`423 -> 467, 475`)
     inside `IP-1305`, keeps `InBrief452` directly derived with zero bridges, and
     isolates `InBrief453..455` scriptural, Johannine, deontic (`R3_DEONTIC` on `454`),
     confessional, and pneumatological bridges cleanly as `IP-1300 .. IP-1304`.
- Proves bidirectional correspondence (`BlindA ↔ CanonicalJesusChristTitlesModel`).
-/

namespace FormalCCC.Adjudicated.Pillar1.JesusChristTitles

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.JesusChristTitles
open FormalCCC.BlindA.Pillar1.JesusChristTitles
  (HolyNamePrayerMode MessianicOfficeKind MessianicAnointingPole
   SonshipOrderKind JesusChristTitlesBodyDoctrine)

/-! ## Section 1: Block `B13` Alignment, Secondary Registers, & `R4_PASTORAL` Anchors -/

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Verified cluster descriptor for `P1_15_JesusChristTitles` (`CCC 422..455`).
-/
def adjClusterRef_P1_15 : ClusterRef :=
  { clusterId := "P1_15_JesusChristTitles"
    pillar := 1
    startId := 422
    endId := 455
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Ordered slice of all `34` structural nodes (`CCC 422..455`) across `p1Chunk08[21..49]`
and `p1Chunk09[0..4]`.
-/
def adjTitlesNodes : List ParagraphNode :=
  p1Chunk08.drop 21 ++ p1Chunk09.take 5

/-- Four Old Testament bearer kinds receiving the adoptive title in `CCC 441`. -/
inductive OTAdoptiveSonshipRecipient where
  | angels
  | chosenPeople
  | israeliteChildren
  | promisedDavidicKings
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=425 span=0..906 register=R4_PASTORAL -/
def adjNode425 : ParagraphNode := p1Chunk08[24]'(by decide)
/-- @provenance ccc_id=426 span=0..618 register=R4_PASTORAL -/
def adjNode426 : ParagraphNode := p1Chunk08[25]'(by decide)
/-- @provenance ccc_id=427 span=0..397 register=R4_PASTORAL -/
def adjNode427 : ParagraphNode := p1Chunk08[26]'(by decide)
/-- @provenance ccc_id=428 span=0..370 register=R4_PASTORAL -/
def adjNode428 : ParagraphNode := p1Chunk08[27]'(by decide)
/-- @provenance ccc_id=429 span=0..533 register=R4_PASTORAL -/
def adjNode429 : ParagraphNode := p1Chunk08[28]'(by decide)
/-- @provenance ccc_id=435 span=0..438 register=R4_PASTORAL -/
def adjNode435 : ParagraphNode := p1Chunk08[34]'(by decide)
/-- @provenance ccc_id=451 span=0..289 register=R4_PASTORAL -/
def adjNode451 : ParagraphNode := p1Chunk09[0]'(by decide)

/-- @provenance ccc_id=425 span=0..906 register=R4_PASTORAL -/
def adjPastoralAnchor_425 : PastoralAnchor :=
  { node := adjNode425
    span := { cccId := 425, spanStart := 0, spanEnd := 906, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk08_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=425 span=0..906 register=R4_PASTORAL -/
def adjLiturgicalAnchor_425 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_425
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=426 span=0..618 register=R4_PASTORAL -/
def adjPastoralAnchor_426 : PastoralAnchor :=
  { node := adjNode426
    span := { cccId := 426, spanStart := 0, spanEnd := 618, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk08_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=427 span=0..397 register=R4_PASTORAL -/
def adjPastoralAnchor_427 : PastoralAnchor :=
  { node := adjNode427
    span := { cccId := 427, spanStart := 0, spanEnd := 397, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk08_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=428 span=0..370 register=R4_PASTORAL -/
def adjPastoralAnchor_428 : PastoralAnchor :=
  { node := adjNode428
    span := { cccId := 428, spanStart := 0, spanEnd := 370, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk08_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=428 span=0..370 register=R4_PASTORAL -/
def adjLiturgicalAnchor_428 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_428
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=429 span=0..533 register=R4_PASTORAL -/
def adjPastoralAnchor_429 : PastoralAnchor :=
  { node := adjNode429
    span := { cccId := 429, spanStart := 0, spanEnd := 533, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk08_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=435 span=0..438 register=R4_PASTORAL -/
def adjPastoralAnchor_435 : PastoralAnchor :=
  { node := adjNode435
    span := { cccId := 435, spanStart := 0, spanEnd := 438, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk08_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=451 span=0..289 register=R4_PASTORAL -/
def adjPastoralAnchor_451 : PastoralAnchor :=
  { node := adjNode451
    span := { cccId := 451, spanStart := 0, spanEnd := 289, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk09_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=451 span=0..289 register=R4_PASTORAL -/
def adjLiturgicalAnchor_451 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_451
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=425 span=0..906 register=R4_PASTORAL
@provenance ccc_id=426 span=0..618 register=R4_PASTORAL
@provenance ccc_id=427 span=0..397 register=R4_PASTORAL
@provenance ccc_id=428 span=0..370 register=R4_PASTORAL
@provenance ccc_id=429 span=0..533 register=R4_PASTORAL
@provenance ccc_id=435 span=0..438 register=R4_PASTORAL
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
Ordered list of all `7` `R4_PASTORAL` structural anchors in `P1_15_JesusChristTitles`.
-/
def adjTitlesPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_425, adjPastoralAnchor_426, adjPastoralAnchor_427,
   adjPastoralAnchor_428, adjPastoralAnchor_429, adjPastoralAnchor_435,
   adjPastoralAnchor_451]

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=448 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Structural alignment theorem verifying `inBriefBlock_13` (`B13`), exact `34`-node
ID sequence (`422..455`), exact primary counts (`26 R1_ONTOLOGY`, `0 R2_SACRAMENTAL`,
`1 R3_DEONTIC`, `7 R4_PASTORAL`), universal node validity, and all secondary
register tags across `P1_15_JesusChristTitles`.
-/
theorem adjudicated_inBriefBlock_B13_aligned :
    adjClusterRef_P1_15.isValid = true ∧
    inBriefBlock_13.blockId = "B13" ∧
    inBriefBlock_13.pillar = 1 ∧
    blockValid inBriefBlock_13 = true ∧
    inBriefBlock_13.isCrossArticle = false ∧
    inBriefBlock_13.bodyIds = List.range' 430 22 ∧
    inBriefBlock_13.inBriefIds = [452, 453, 454, 455] ∧
    adjTitlesNodes.length = 34 ∧
    adjTitlesNodes.map (·.cccId) = List.range' 422 34 ∧
    adjTitlesNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 26 ∧
    adjTitlesNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjTitlesNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 1 ∧
    adjTitlesNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 7 ∧
    adjTitlesNodes.all nodeValid = true ∧
    (p1Chunk08[23]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk08[30]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk08[35]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p1Chunk08[47]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk08[49]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk09[3]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p1Chunk09[4]'(by decide)).secondaryRegisters = [.R4_PASTORAL] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=425 span=0..906 register=R4_PASTORAL
@provenance ccc_id=426 span=0..618 register=R4_PASTORAL
@provenance ccc_id=427 span=0..397 register=R4_PASTORAL
@provenance ccc_id=428 span=0..370 register=R4_PASTORAL
@provenance ccc_id=429 span=0..533 register=R4_PASTORAL
@provenance ccc_id=435 span=0..438 register=R4_PASTORAL
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
Non-vacuous verification of all `7` `R4_PASTORAL` anchors (`425..429, 435, 451`):
unique IDs, bounded spans, secondary registers, open reception on all three
`LiturgicalPrayerAnchor` instances (`425, 428, 451`), `B13` linkage on `435`
and `451`, and distinctness across all `HolyNamePrayerMode` constructors.
-/
theorem adjudicated_titles_pastoral_anchors_verified :
    adjTitlesPastoralAnchors.length = 7 ∧
    adjTitlesPastoralAnchors.map (fun pa => pa.node.cccId) =
      [425, 426, 427, 428, 429, 435, 451] ∧
    (adjTitlesPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    (∀ pa ∈ adjTitlesPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL) ∧
    adjLiturgicalAnchor_425.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_428.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_451.disposesToOpenReception = true ∧
    adjNode425.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode426.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode427.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode428.secondaryRegisters = [.R3_DEONTIC] ∧
    adjNode429.secondaryRegisters = [.R1_ONTOLOGY] ∧
    adjNode435.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    adjNode451.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    adjNode435.summarizedByInBriefIds = inBriefBlock_13.inBriefIds ∧
    adjNode451.summarizedByInBriefIds = inBriefBlock_13.inBriefIds ∧
    HolyNamePrayerMode.liturgicalConclusionFormula ≠ HolyNamePrayerMode.marianHailMaryClimax ∧
    HolyNamePrayerMode.marianHailMaryClimax ≠ HolyNamePrayerMode.easternJesusPrayerOfHeart ∧
    HolyNamePrayerMode.easternJesusPrayerOfHeart ≠ HolyNamePrayerMode.martyrFinalInvocation := by
  refine ⟨rfl, rfl, by decide, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, ?_, ?_⟩
  · intro pa _
    exact ⟨pa.cccId_in_bounds.1, pa.cccId_in_bounds.2,
           pa.matches_node_id, pa.span_bounded.1, pa.span_bounded.2, pa.isPastoral⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ## Section 2: Frozen Canonical Structures (`CanonicalJesusChristTitlesModel`, `CanonicalJesusChristTitlesBody`, `JesusChristTitlesInBriefPredicates`) -/

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=432 span=0..394 register=R1_ONTOLOGY
@provenance ccc_id=433 span=0..424 register=R1_ONTOLOGY
@provenance ccc_id=434 span=0..308 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=437 span=0..521 register=R1_ONTOLOGY
@provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=439 span=0..339 register=R1_ONTOLOGY
@provenance ccc_id=440 span=0..762 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=442 span=0..724 register=R1_ONTOLOGY
@provenance ccc_id=443 span=0..662 register=R1_ONTOLOGY
@provenance ccc_id=444 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=445 span=0..334 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=447 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=448 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=449 span=0..345 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
Canonical adjudicated model for `P1_15_JesusChristTitles` (`CCC 422..455`)
uniting `Kernel.Ontology`, `Kernel.CreedExt`, `Kernel.Deontic`, and
`Kernel.Pastoral` (`425..429, 435, 451`) while keeping cross-cluster and
*In Brief* bridge targets (`IP-1300 .. IP-1305`) outside the Body specification.
-/
structure CanonicalJesusChristTitlesModel where
  -- Carriers & Kernel structures
  ForgivenessAgent : Type
  isDivineAgent : ForgivenessAgent → Prop
  canForgiveSin : ForgivenessAgent → Prop
  godAgent : ForgivenessAgent
  mereCreatureAgent : ForgivenessAgent
  trinity : TrinitarianOntology
  analogy : AnalogicalPredicationSystem
  fatherEntity : analogy.Entity
  createdKingOrAngelEntity : analogy.Entity
  union : HypostaticUnion
  ecclesial : EcclesialCommunion
  adoptionLife : SupernaturalLife
  believerFreedom : HumanFreedom
  orderedCivicObedienceAct : MoralAct
  absolutizedEarthlySubmissionAct : MoralAct
  baptismalConfessionAct : MoralAct
  -- Pastoral anchors (`425..429, 435, 451`)
  lpa425 : LiturgicalPrayerAnchor
  pa426 : PastoralAnchor
  pa427 : PastoralAnchor
  lpa428 : LiturgicalPrayerAnchor
  pa429 : PastoralAnchor
  pa435 : PastoralAnchor
  lpa451 : LiturgicalPrayerAnchor
  proclaimsChristForCommunionWithFatherAndSon : Prop
  heartOfCatechesisIsPersonOfJesus : Prop
  catechesisRevealsEternalDesignAndTrinity : Prop
  catechistActsAsChristSpokesman : Prop
  catechistTeachesNothingOfSelfJn7_16 : Prop
  catechistSuffersLossToKnowAndShareCrossAndResurrection : Prop
  lovingKnowledgeSparksEvangelization : Prop
  evangelizationFollowsCreedArticlesTwoToSeven : Prop
  holyNamePrayerActive : HolyNamePrayerMode → Prop
  prayerKyriosGreetingConclusionAndMaranatha : Prop
  -- Section intro (`422..424`)
  /-- @provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY -/
  abrahamicPromiseFulfilled : Prop
  bornOfWomanUnderLawRedemption : Prop
  fullnessOfTimeSentBelovedSon : Prop
  /-- @provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY -/
  concreteHistoricalNativityAndCrucifixion : Prop
  wordBecameFleshFullOfGraceUponGrace : Prop
  /-- @provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY -/
  spiritAndFatherDrawPetrineConfession : Prop
  petrineRockFoundingChurch : Prop
  -- Name "Jesus" (`430..434`)
  /-- @provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY -/
  jesusHebrewGodSaves : Prop
  gabrielAnnunciationNameLk1_31 : Prop
  identityAndMissionUnifiedInName : Prop
  recapitulatesSalvationHistory : Prop
  /-- @provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY -/
  exodusLiberationPrefiguresSinSalvation : Prop
  sinAlwaysOffendsGod : Prop
  awarenessOfSinUniversalityInvokesRedeemer : Prop
  /-- @provenance ccc_id=432 span=0..394 register=R1_ONTOLOGY -/
  divineNamePresentInIncarnateSon : Prop
  unitedHimselfToAllMenByIncarnation : Prop
  universalAccessToInvokeJesusName : Prop
  noOtherNameUnderHeavenActs4_12 : Prop
  /-- @provenance ccc_id=433 span=0..424 register=R1_ONTOLOGY -/
  yomKippurHighPriestMercySeatTypology : Prop
  christExpiatoryBloodReconcilesWorld : Prop
  /-- @provenance ccc_id=434 span=0..308 register=R1_ONTOLOGY -/
  resurrectionManifestsNameAboveEveryName : Prop
  evilSpiritsFearJesusName : Prop
  disciplesPerformMiraclesInJesusName : Prop
  fatherGrantsAllAskedInJesusName : Prop
  -- Title "Christ" / Messiah (`436..440`)
  officeFulfilledByJesus : MessianicOfficeKind → Prop
  officeWitness : MessianicOfficeKind → Nat
  /-- @provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY -/
  otConsecratoryAnointingForMission : Prop
  inauguratesDefinitiveKingdom : Prop
  /-- @provenance ccc_id=437 span=0..521 register=R1_ONTOLOGY -/
  shepherdsProclamationSaviorChristLord : Prop
  virginalSpiritConceptionInMary : Prop
  josephSpousalDavidicLineage : Prop
  polePerson : MessianicAnointingPole → trinity.DivineHypostasis
  /-- @provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY -/
  revealedToIsraelAtJordanBaptismActs10_38 : Prop
  worksAndWordsManifestHolyOneOfGod : Prop
  /-- @provenance ccc_id=439 span=0..339 register=R1_ONTOLOGY -/
  recognizedAsSonOfDavidByJewsAndGentiles : Prop
  acceptedMessiahTitleWithReserve : Prop
  isPurelyPoliticalMessianism : Bool
  /-- @provenance ccc_id=440 span=0..762 register=R1_ONTOLOGY -/
  announcesImminentPassionUponPetrineConfession : Prop
  dualDisclosureTranscendentSonOfManAndSufferingServant : Prop
  trueKingshipRevealedOnCross : Prop
  postResurrectionActs2_36Proclamation : Prop
  -- Title "Only Son of God" (`441..445`)
  otAdoptiveRecipientActive : OTAdoptiveSonshipRecipient → Prop
  /-- @provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY -/
  otMessiahTitleDidNotNecessarilyImplyDivinity : Prop
  /-- @provenance ccc_id=442 span=0..724 register=R1_ONTOLOGY -/
  peterConfessionRevealedByHeavenlyFather : Prop
  paulDamascusGraceRevelationOfSon : Prop
  apostolicFaithCenteredOnDivineSonship : Prop
  /-- @provenance ccc_id=443 span=0..662 register=R1_ONTOLOGY -/
  sanhedrinAffirmsSonOfGodLk22_70 : Prop
  uniqueFilialKnowledgeAboveServantsAndAngels : Prop
  distinguishesMyFatherFromYourFather : Prop
  /-- @provenance ccc_id=444 span=0..537 register=R1_ONTOLOGY -/
  baptismAndTransfigurationBelovedSonVoice : Prop
  callsSelfOnlySonAffirmingEternalPreExistence : Prop
  asksFaithInNameOfOnlySon : Prop
  centurionConfessionAtCross : Prop
  fullMeaningGraspedOnlyInPaschalMystery : Prop
  /-- @provenance ccc_id=445 span=0..334 register=R1_ONTOLOGY -/
  resurrectionManifestsSonshipInGlorifiedHumanity : Prop
  rom1_3DesignatedSonInPowerAndJn1_14GraceTruth : Prop
  -- Title "Lord" / Kyrios (`446..450`)
  /-- @provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY -/
  lxxRendersIneffableYHWHAsKyrios : Prop
  ntAppliesFullDivineKyriosToFatherAndJesus : Prop
  /-- @provenance ccc_id=447 span=0..312 register=R1_ONTOLOGY -/
  veiledPs110AndExplicitApostolicSelfAscription : Prop
  sovereigntyOverNatureIllnessDemonsDeathAndSin : Prop
  /-- @provenance ccc_id=448 span=0..463 register=R1_ONTOLOGY -/
  petitionersRespectAndTrustForHealing : Prop
  spiritPromptedRecognitionOfDivineMystery : Prop
  risenEncounterAdorationMyLordAndMyGod : Prop
  /-- @provenance ccc_id=449 span=0..345 register=R1_ONTOLOGY -/
  equalDivinePowerHonorGloryDueAsFormOfGod : Prop
  fatherExaltsRisenLordInGlory : Prop
  /-- @provenance ccc_id=450 span=0..440 register=R3_DEONTIC -/
  submitFreedomOnlyToGodFatherAndLordJesusChrist : Prop
  christLordIsKeyCenterAndPurposeOfHistory : Prop
  -- Unassumed cross-cluster & *In Brief* bridge targets (`IP-1300 .. IP-1305`)
  /-- @provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY -/
  jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 : Prop
  /-- @provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY -/
  johannineLogosGodJn1_1AndBosomJn1_18 : Prop
  /-- @provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY -/
  christianIdentityRequiresSonOfGodBeliefActs8_37 : Prop
  /-- @provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY -/
  confessingOrInvokingLordMeansBelievingDivinity : Prop
  /-- @provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY -/
  noOneSaysJesusIsLordExceptBySpirit1Cor12_3 : Prop
  fullHypostaticUnionCanonicalProp : Prop

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
Canonical Body doctrine scoped strictly to `CCC 422..451` (`26 R1_ONTOLOGY`,
`1 R3_DEONTIC`, `7 R4_PASTORAL` anchors) without smuggling `IP-1300 .. IP-1305`.
-/
structure CanonicalJesusChristTitlesBody (M : CanonicalJesusChristTitlesModel) : Prop where
  /-- @provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY -/
  fullnessOfTimeAndAdoption :
    M.abrahamicPromiseFulfilled ∧
    M.bornOfWomanUnderLawRedemption ∧
    M.fullnessOfTimeSentBelovedSon ∧
    M.adoptionLife.adoptedFilialStatus = true ∧
    M.adoptionLife.grace.gratuitouslyGiven = true ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.godOusia
  /-- @provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY -/
  historicalIncarnationWithoutChalcedonLeak :
    M.concreteHistoricalNativityAndCrucifixion ∧
    M.wordBecameFleshFullOfGraceUponGrace ∧
    M.union.natureOwner M.union.humanNature = M.union.trinity.son ∧
    M.union.humanSpec.trueCorporealFlesh = true
  /-- @provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY -/
  petrineConfessionAndRock :
    M.spiritAndFatherDrawPetrineConfession ∧
    M.petrineRockFoundingChurch ∧
    M.believerFreedom.isAuthenticExercise = true ∧
    M.believerFreedom.cooperatingWithGrace = true ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true ∧
    M.ecclesial.foundation.preservesApostolicDepositOfFaith = true
  /--
  @provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
  @provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
  @provenance ccc_id=432 span=0..394 register=R1_ONTOLOGY
  @provenance ccc_id=433 span=0..424 register=R1_ONTOLOGY
  @provenance ccc_id=434 span=0..308 register=R1_ONTOLOGY
  -/
  nameJesusSaviorDoctrine :
    M.jesusHebrewGodSaves ∧
    M.gabrielAnnunciationNameLk1_31 ∧
    M.identityAndMissionUnifiedInName ∧
    M.recapitulatesSalvationHistory ∧
    M.exodusLiberationPrefiguresSinSalvation ∧
    M.sinAlwaysOffendsGod ∧
    M.awarenessOfSinUniversalityInvokesRedeemer ∧
    M.isDivineAgent M.godAgent ∧
    ¬ M.isDivineAgent M.mereCreatureAgent ∧
    (∀ a : M.ForgivenessAgent, M.canForgiveSin a → M.isDivineAgent a) ∧
    M.divineNamePresentInIncarnateSon ∧
    M.unitedHimselfToAllMenByIncarnation ∧
    M.universalAccessToInvokeJesusName ∧
    M.noOtherNameUnderHeavenActs4_12 ∧
    M.yomKippurHighPriestMercySeatTypology ∧
    M.christExpiatoryBloodReconcilesWorld ∧
    M.resurrectionManifestsNameAboveEveryName ∧
    M.evilSpiritsFearJesusName ∧
    M.disciplesPerformMiraclesInJesusName ∧
    M.fatherGrantsAllAskedInJesusName
  /--
  @provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
  @provenance ccc_id=437 span=0..521 register=R1_ONTOLOGY
  @provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY
  @provenance ccc_id=439 span=0..339 register=R1_ONTOLOGY
  @provenance ccc_id=440 span=0..762 register=R1_ONTOLOGY
  -/
  christMessiahDoctrine :
    (∀ o : MessianicOfficeKind, M.officeFulfilledByJesus o) ∧
    (∀ o1 o2 : MessianicOfficeKind, o1 ≠ o2 → M.officeWitness o1 ≠ M.officeWitness o2) ∧
    M.otConsecratoryAnointingForMission ∧
    M.inauguratesDefinitiveKingdom ∧
    M.shepherdsProclamationSaviorChristLord ∧
    M.virginalSpiritConceptionInMary ∧
    M.josephSpousalDavidicLineage ∧
    M.polePerson .anointerFather = M.trinity.father ∧
    M.polePerson .anointedSon = M.trinity.son ∧
    M.polePerson .anointingSpirit = M.trinity.holySpirit ∧
    (∀ p1 p2 : MessianicAnointingPole, p1 ≠ p2 → M.polePerson p1 ≠ M.polePerson p2) ∧
    M.revealedToIsraelAtJordanBaptismActs10_38 ∧
    M.worksAndWordsManifestHolyOneOfGod ∧
    M.recognizedAsSonOfDavidByJewsAndGentiles ∧
    M.acceptedMessiahTitleWithReserve ∧
    M.isPurelyPoliticalMessianism = false ∧
    M.announcesImminentPassionUponPetrineConfession ∧
    M.dualDisclosureTranscendentSonOfManAndSufferingServant ∧
    M.trueKingshipRevealedOnCross ∧
    M.postResurrectionActs2_36Proclamation
  /--
  @provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
  @provenance ccc_id=442 span=0..724 register=R1_ONTOLOGY
  @provenance ccc_id=443 span=0..662 register=R1_ONTOLOGY
  @provenance ccc_id=444 span=0..537 register=R1_ONTOLOGY
  @provenance ccc_id=445 span=0..334 register=R1_ONTOLOGY
  -/
  onlySonOfGodDoctrine :
    M.analogy.isCreator M.fatherEntity ∧
    M.analogy.isCreature M.createdKingOrAngelEntity ∧
    (∀ r : OTAdoptiveSonshipRecipient, M.otAdoptiveRecipientActive r) ∧
    SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠ SonshipOrderKind.eternalNaturalDivineSonship ∧
    M.otMessiahTitleDidNotNecessarilyImplyDivinity ∧
    M.peterConfessionRevealedByHeavenlyFather ∧
    M.paulDamascusGraceRevelationOfSon ∧
    M.apostolicFaithCenteredOnDivineSonship ∧
    M.sanhedrinAffirmsSonOfGodLk22_70 ∧
    M.uniqueFilialKnowledgeAboveServantsAndAngels ∧
    M.distinguishesMyFatherFromYourFather ∧
    M.baptismAndTransfigurationBelovedSonVoice ∧
    M.callsSelfOnlySonAffirmingEternalPreExistence ∧
    M.asksFaithInNameOfOnlySon ∧
    M.centurionConfessionAtCross ∧
    M.fullMeaningGraspedOnlyInPaschalMystery ∧
    M.resurrectionManifestsSonshipInGlorifiedHumanity ∧
    M.rom1_3DesignatedSonInPowerAndJn1_14GraceTruth ∧
    M.trinity.personalPropriety M.trinity.son = .filiation ∧
    M.trinity.generates M.trinity.father M.trinity.son
  /--
  @provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
  @provenance ccc_id=447 span=0..312 register=R1_ONTOLOGY
  @provenance ccc_id=448 span=0..463 register=R1_ONTOLOGY
  @provenance ccc_id=449 span=0..345 register=R1_ONTOLOGY
  @provenance ccc_id=450 span=0..440 register=R3_DEONTIC
  -/
  lordKyriosAndDeonticDoctrine :
    M.lxxRendersIneffableYHWHAsKyrios ∧
    M.ntAppliesFullDivineKyriosToFatherAndJesus ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.godOusia ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.godOusia ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.veiledPs110AndExplicitApostolicSelfAscription ∧
    M.sovereigntyOverNatureIllnessDemonsDeathAndSin ∧
    M.petitionersRespectAndTrustForHealing ∧
    M.spiritPromptedRecognitionOfDivineMystery ∧
    M.risenEncounterAdorationMyLordAndMyGod ∧
    M.equalDivinePowerHonorGloryDueAsFormOfGod ∧
    M.fatherExaltsRisenLordInGlory ∧
    M.submitFreedomOnlyToGodFatherAndLordJesusChrist ∧
    M.christLordIsKeyCenterAndPurposeOfHistory ∧
    M.orderedCivicObedienceAct.isDeliberate = true ∧
    M.orderedCivicObedienceAct.isIntegralGood = true ∧
    M.absolutizedEarthlySubmissionAct.isDeliberate = true ∧
    M.absolutizedEarthlySubmissionAct.object.isIntrinsicallyDisordered = true ∧
    M.absolutizedEarthlySubmissionAct.intention.voluntary.primaryEnd.orderedToUltimateEnd = false ∧
    M.baptismalConfessionAct.isIntegralGood = true
  /--
  @provenance ccc_id=425 span=0..906 register=R4_PASTORAL
  @provenance ccc_id=426 span=0..618 register=R4_PASTORAL
  @provenance ccc_id=427 span=0..397 register=R4_PASTORAL
  @provenance ccc_id=428 span=0..370 register=R4_PASTORAL
  @provenance ccc_id=429 span=0..533 register=R4_PASTORAL
  @provenance ccc_id=435 span=0..438 register=R4_PASTORAL
  @provenance ccc_id=451 span=0..289 register=R4_PASTORAL
  -/
  pastoralAnchorsIntact :
    M.lpa425.anchor.node.cccId = 425 ∧
    M.lpa425.anchor.node.primaryRegister = .R4_PASTORAL ∧
    M.lpa425.disposesToOpenReception = true ∧
    M.proclaimsChristForCommunionWithFatherAndSon ∧
    M.pa426.node.cccId = 426 ∧
    M.pa426.node.primaryRegister = .R4_PASTORAL ∧
    M.heartOfCatechesisIsPersonOfJesus ∧
    M.catechesisRevealsEternalDesignAndTrinity ∧
    M.pa427.node.cccId = 427 ∧
    M.pa427.node.primaryRegister = .R4_PASTORAL ∧
    M.catechistActsAsChristSpokesman ∧
    M.catechistTeachesNothingOfSelfJn7_16 ∧
    M.lpa428.anchor.node.cccId = 428 ∧
    M.lpa428.anchor.node.primaryRegister = .R4_PASTORAL ∧
    M.lpa428.disposesToOpenReception = true ∧
    M.catechistSuffersLossToKnowAndShareCrossAndResurrection ∧
    M.pa429.node.cccId = 429 ∧
    M.pa429.node.primaryRegister = .R4_PASTORAL ∧
    M.lovingKnowledgeSparksEvangelization ∧
    M.evangelizationFollowsCreedArticlesTwoToSeven ∧
    M.pa435.node.cccId = 435 ∧
    M.pa435.node.primaryRegister = .R4_PASTORAL ∧
    (∀ m : HolyNamePrayerMode, M.holyNamePrayerActive m) ∧
    M.lpa451.anchor.node.cccId = 451 ∧
    M.lpa451.anchor.node.primaryRegister = .R4_PASTORAL ∧
    M.lpa451.disposesToOpenReception = true ∧
    M.prayerKyriosGreetingConclusionAndMaranatha

/-! ### Locked *In Brief* Target Predicates (`CCC 452..455`) -/

/-- @provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY -/
def InBrief452 (M : CanonicalJesusChristTitlesModel) : Prop :=
  M.jesusHebrewGodSaves ∧
  M.virginalSpiritConceptionInMary ∧
  M.gabrielAnnunciationNameLk1_31 ∧
  M.identityAndMissionUnifiedInName ∧
  M.noOtherNameUnderHeavenActs4_12

/-- @provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY -/
def InBrief453 (M : CanonicalJesusChristTitlesModel) : Prop :=
  (∀ o : MessianicOfficeKind, M.officeFulfilledByJesus o) ∧
  M.revealedToIsraelAtJordanBaptismActs10_38 ∧
  M.jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20

/-- @provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY -/
def InBrief454 (M : CanonicalJesusChristTitlesModel) : Prop :=
  M.baptismAndTransfigurationBelovedSonVoice ∧
  M.callsSelfOnlySonAffirmingEternalPreExistence ∧
  M.trinity.ousiaOf M.trinity.son = M.trinity.godOusia ∧
  M.apostolicFaithCenteredOnDivineSonship ∧
  M.johannineLogosGodJn1_1AndBosomJn1_18 ∧
  M.christianIdentityRequiresSonOfGodBeliefActs8_37

/-- @provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY -/
def InBrief455 (M : CanonicalJesusChristTitlesModel) : Prop :=
  M.sovereigntyOverNatureIllnessDemonsDeathAndSin ∧
  M.equalDivinePowerHonorGloryDueAsFormOfGod ∧
  M.spiritPromptedRecognitionOfDivineMystery ∧
  M.confessingOrInvokingLordMeansBelievingDivinity ∧
  M.noOneSaysJesusIsLordExceptBySpirit1Cor12_3

/--
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Locked *In Brief* summary bundle (`inBriefBlock_13` / `B13`: `CCC 452..455`).
-/
structure JesusChristTitlesInBriefPredicates (M : CanonicalJesusChristTitlesModel) : Prop where
  ib452 : InBrief452 M
  ib453 : InBrief453 M
  ib454 : InBrief454 M
  ib455 : InBrief455 M

/-! ## Section 3: Coherence, Non-Collapse, & Deontic Lordship Theorems -/

/--
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=439 span=0..339 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
Master doctrinal and deontic coherence theorem for `P1_15_JesusChristTitles`:
1. Mere creatures cannot forgive sins (`431`);
2. Full pairwise distinctness across all 3 `MessianicOfficeKind` munera (`436`,
   including `king ≠ prophet`) and all 3 `MessianicAnointingPole` persons (`438`);
3. Political reduction of messiahship is rejected (`439`) and OT adoptive sonship
   stays analogically separated from eternal divine Sonship (`441`);
4. Father and Son share one `DivineOusia` under *Kyrios* without modalist collapse (`446`);
5. Ordered civic obedience is `.morallyGood` while absolutizing earthly power is
   irredeemably `.morallyEvil` (`450`, `good_end_and_consequences_cannot_redeem_intrinsic_evil`).
-/
theorem adjudicated_titles_doctrinal_and_deontic_coherence
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    ¬ M.canForgiveSin M.mereCreatureAgent ∧
    (M.officeWitness .king ≠ M.officeWitness .priest ∧
     M.officeWitness .priest ≠ M.officeWitness .prophet ∧
     M.officeWitness .king ≠ M.officeWitness .prophet) ∧
    (M.polePerson .anointerFather ≠ M.polePerson .anointedSon ∧
     M.polePerson .anointedSon ≠ M.polePerson .anointingSpirit ∧
     M.polePerson .anointerFather ≠ M.polePerson .anointingSpirit) ∧
    M.trinity.ousiaOf (M.polePerson .anointerFather) =
      M.trinity.ousiaOf (M.polePerson .anointedSon) ∧
    M.isPurelyPoliticalMessianism = false ∧
    M.fatherEntity ≠ M.createdKingOrAngelEntity ∧
    M.orderedCivicObedienceAct.evaluateObjective = .morallyGood ∧
    M.absolutizedEarthlySubmissionAct.evaluateObjective = .morallyEvil ∧
    M.absolutizedEarthlySubmissionAct.isIntegralGood = false := by
  have hn := hBody.nameJesusSaviorDoctrine
  have hc := hBody.christMessiahDoctrine
  have ho := hBody.onlySonOfGodDoctrine
  have hl := hBody.lordKyriosAndDeonticDoctrine
  have hsep := analogical_separates_creator_and_creature M.analogy ho.1 ho.2.1
  have hgood : M.orderedCivicObedienceAct.evaluateObjective = .morallyGood := by
    simp [MoralAct.evaluateObjective, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hcaesar := intrinsic_evil_object_never_good M.absolutizedEarthlySubmissionAct
    hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hred := good_end_and_consequences_cannot_redeem_intrinsic_evil
    M.absolutizedEarthlySubmissionAct
    hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hoff := hc.2.1
  have hpol := hc.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ⟨hoff .king .priest (by intro h; cases h),
    hoff .priest .prophet (by intro h; cases h),
    hoff .king .prophet (by intro h; cases h)⟩,
    ⟨hpol .anointerFather .anointedSon (by intro h; cases h),
     hpol .anointedSon .anointingSpirit (by intro h; cases h),
     hpol .anointerFather .anointingSpirit (by intro h; cases h)⟩,
    ?_, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsep, hgood, hcaesar, hred.1⟩
  · intro hcan
    exact hn.2.2.2.2.2.2.2.2.1 (hn.2.2.2.2.2.2.2.2.2.1 M.mereCreatureAgent hcan)
  · rw [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, M.trinity.fatherIsGod, M.trinity.sonIsGod]

/-! ## Section 4: Direct Entailment (`452`), Direct Cores, & Audited Bridge Entailments -/

/--
@provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=432 span=0..394 register=R1_ONTOLOGY
@provenance ccc_id=437 span=0..521 register=R1_ONTOLOGY
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief452` from `CCC 430, 432, 437`.
-/
theorem body_directly_entails_inBrief452
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    InBrief452 M :=
  ⟨hBody.nameJesusSaviorDoctrine.1,
   hBody.christMessiahDoctrine.2.2.2.2.2.1,
   hBody.nameJesusSaviorDoctrine.2.1,
   hBody.nameJesusSaviorDoctrine.2.2.1,
   hBody.nameJesusSaviorDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 453`: threefold messianic offices and Spirit anointing.
-/
theorem body_directly_entails_inBrief453_core
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    (∀ o : MessianicOfficeKind, M.officeFulfilledByJesus o) ∧
    M.revealedToIsraelAtJordanBaptismActs10_38 :=
  ⟨hBody.christMessiahDoctrine.1,
   hBody.christMessiahDoctrine.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
Entailment of `InBrief453` isolating `IP-1300` (`IP1300_MessianicComingOneHopeOfIsraelBridge`).
-/
theorem body_entails_inBrief453
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hip1300 : IP1300_MessianicComingOneHopeOfIsraelBridge
      (∀ o : MessianicOfficeKind, M.officeFulfilledByJesus o)
      M.revealedToIsraelAtJordanBaptismActs10_38
      M.jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20) :
    InBrief453 M :=
  have hc := body_directly_entails_inBrief453_core M hBody
  ⟨hc.1, hc.2, hip1300.messianicFulfillmentToLk7_19AndActs28_20 hc.1 hc.2⟩

/--
@provenance ccc_id=442 span=0..724 register=R1_ONTOLOGY
@provenance ccc_id=444 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 454`: eternal pre-existent Sonship, divine essence of
the Son, and apostolic confession center.
-/
theorem body_directly_entails_inBrief454_core
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    M.baptismAndTransfigurationBelovedSonVoice ∧
    M.callsSelfOnlySonAffirmingEternalPreExistence ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.godOusia ∧
    M.apostolicFaithCenteredOnDivineSonship :=
  ⟨hBody.onlySonOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.1,
   hBody.onlySonOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.1,
   M.trinity.sonIsGod,
   hBody.onlySonOfGodDoctrine.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=442 span=0..724 register=R1_ONTOLOGY
@provenance ccc_id=444 span=0..537 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
Entailment of `InBrief454` isolating `IP-1301` (`IP1301_JohannineLogosAndOnlySonBosomBridge`)
and `IP-1302` (`IP1302_ChristianConfessionalRequirementBridge`).
-/
theorem body_entails_inBrief454
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hip1301 : IP1301_JohannineLogosAndOnlySonBosomBridge M.trinity
      (M.baptismAndTransfigurationBelovedSonVoice ∧
       M.callsSelfOnlySonAffirmingEternalPreExistence)
      M.apostolicFaithCenteredOnDivineSonship
      M.johannineLogosGodJn1_1AndBosomJn1_18)
    (hip1302 : IP1302_ChristianConfessionalRequirementBridge M.baptismalConfessionAct
      M.apostolicFaithCenteredOnDivineSonship
      M.asksFaithInNameOfOnlySon
      M.christianIdentityRequiresSonOfGodBeliefActs8_37) :
    InBrief454 M :=
  have hc := body_directly_entails_inBrief454_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1301.sonshipAndKyriosToJohannineLogos ⟨hc.1, hc.2.1⟩ hc.2.2.2 hc.2.2.1,
   hip1302.faithCenterToBaptismalConfessionalNorm
     hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
     hc.2.2.2
     hBody.onlySonOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=447 span=0..312 register=R1_ONTOLOGY
@provenance ccc_id=448 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=449 span=0..345 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 455`: divine sovereignty, shared divine honor,
and Spirit-prompted adoration.
-/
theorem body_directly_entails_inBrief455_core
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    M.sovereigntyOverNatureIllnessDemonsDeathAndSin ∧
    M.equalDivinePowerHonorGloryDueAsFormOfGod ∧
    M.spiritPromptedRecognitionOfDivineMystery :=
  ⟨hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.1,
   hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.1,
   hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=448 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=449 span=0..345 register=R1_ONTOLOGY
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Entailment of `InBrief455` isolating `IP-1303` (`IP1303_KyriosInvocationDivinityEquivalenceBridge`)
and `IP-1304` (`IP1304_PneumatologicalExclusivity1Cor12_3Bridge`).
-/
theorem body_entails_inBrief455
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hip1303 : IP1303_KyriosInvocationDivinityEquivalenceBridge
      M.ntAppliesFullDivineKyriosToFatherAndJesus
      M.equalDivinePowerHonorGloryDueAsFormOfGod
      M.prayerKyriosGreetingConclusionAndMaranatha
      M.confessingOrInvokingLordMeansBelievingDivinity)
    (hip1304 : IP1304_PneumatologicalExclusivity1Cor12_3Bridge
      M.spiritPromptedRecognitionOfDivineMystery
      M.equalDivinePowerHonorGloryDueAsFormOfGod
      M.noOneSaysJesusIsLordExceptBySpirit1Cor12_3) :
    InBrief455 M :=
  have hc := body_directly_entails_inBrief455_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2,
   hip1303.kyriosWorshipToDivinityBeliefNorm
     hBody.lordKyriosAndDeonticDoctrine.2.1
     hc.2.1
     hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hip1304.spiritPromptingToUniversalNegative1Cor12_3 hc.2.2 hc.2.1⟩

/--
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Master *In Brief* entailment theorem deriving `JesusChristTitlesInBriefPredicates M`
(`B13: CCC 452..455`) from `CanonicalJesusChristTitlesBody M` plus `IP-1300 .. IP-1304`.
-/
theorem body_entails_titles_inBrief
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hip1300 : IP1300_MessianicComingOneHopeOfIsraelBridge
      (∀ o : MessianicOfficeKind, M.officeFulfilledByJesus o)
      M.revealedToIsraelAtJordanBaptismActs10_38
      M.jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20)
    (hip1301 : IP1301_JohannineLogosAndOnlySonBosomBridge M.trinity
      (M.baptismAndTransfigurationBelovedSonVoice ∧
       M.callsSelfOnlySonAffirmingEternalPreExistence)
      M.apostolicFaithCenteredOnDivineSonship
      M.johannineLogosGodJn1_1AndBosomJn1_18)
    (hip1302 : IP1302_ChristianConfessionalRequirementBridge M.baptismalConfessionAct
      M.apostolicFaithCenteredOnDivineSonship
      M.asksFaithInNameOfOnlySon
      M.christianIdentityRequiresSonOfGodBeliefActs8_37)
    (hip1303 : IP1303_KyriosInvocationDivinityEquivalenceBridge
      M.ntAppliesFullDivineKyriosToFatherAndJesus
      M.equalDivinePowerHonorGloryDueAsFormOfGod
      M.prayerKyriosGreetingConclusionAndMaranatha
      M.confessingOrInvokingLordMeansBelievingDivinity)
    (hip1304 : IP1304_PneumatologicalExclusivity1Cor12_3Bridge
      M.spiritPromptedRecognitionOfDivineMystery
      M.equalDivinePowerHonorGloryDueAsFormOfGod
      M.noOneSaysJesusIsLordExceptBySpirit1Cor12_3) :
    JesusChristTitlesInBriefPredicates M :=
  { ib452 := body_directly_entails_inBrief452 M hBody
    ib453 := body_entails_inBrief453 M hBody hip1300
    ib454 := body_entails_inBrief454 M hBody hip1301 hip1302
    ib455 := body_entails_inBrief455 M hBody hip1303 hip1304 }

/--
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
Explicit cross-cluster bridge application consuming `IP-1305` to link `CCC 423`'s
historical confession to full `HypostaticUnion.isCanonical` (`CCC 467, 475`).
-/
theorem body_entails_intro_canonical_union
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hip1305 : IP1305_IntroIncarnationToChalcedonianUnionBridge M.union
      M.concreteHistoricalNativityAndCrucifixion
      M.fullHypostaticUnionCanonicalProp) :
    M.fullHypostaticUnionCanonicalProp :=
  hip1305.historicalWordMadeFleshToCanonicalUnion
    hBody.historicalIncarnationWithoutChalcedonLeak.1
    hBody.historicalIncarnationWithoutChalcedonLeak.2.2.1
    hBody.historicalIncarnationWithoutChalcedonLeak.2.2.2

/-! ## Section 5: Correspondence with Blind Track A (`BlindA ↔ Canonical`) -/

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
Project `(M, hBody)` paired with explicit `hUnionCan` (`IP-1305` witness) into
`FormalCCC.BlindA.Pillar1.JesusChristTitles.JesusChristTitlesBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hUnionCan : M.union.isCanonical = true) :
    JesusChristTitlesBodyDoctrine where
  trinity := M.trinity
  analogy := M.analogy
  intro :=
    { union := M.union
      ecclesial := M.ecclesial
      adoptionLife := M.adoptionLife
      believerFreedom := M.believerFreedom
      fullnessOfTimeAbrahamicFulfillmentAndAdoption :=
        ⟨hBody.fullnessOfTimeAndAdoption.2.2.2.1,
         hBody.fullnessOfTimeAndAdoption.2.2.2.2.1,
         hBody.fullnessOfTimeAndAdoption.2.2.2.2.2⟩
      historicalBethlehemCrucifixionOfEternalWord :=
        ⟨hUnionCan,
         hBody.historicalIncarnationWithoutChalcedonLeak.2.2.1,
         hBody.historicalIncarnationWithoutChalcedonLeak.2.2.2⟩
      graceDrawnPetrineConfessionFoundsChurch :=
        ⟨hBody.petrineConfessionAndRock.2.2.1,
         hBody.petrineConfessionAndRock.2.2.2.1,
         hBody.petrineConfessionAndRock.2.2.2.2.1,
         hBody.petrineConfessionAndRock.2.2.2.2.2⟩ }
  nameJesus :=
    { ForgivenessAgent := M.ForgivenessAgent
      isDivineAgent := M.isDivineAgent
      canForgiveSin := M.canForgiveSin
      godAgent := M.godAgent
      mereCreatureAgent := M.mereCreatureAgent
      jesusMeansGodSavesIdentityAndMission := true
      gabrielGaveNameToSaveFromSinMt1_21 := true
      recapitulatesSalvationHistory := true
      sinAlwaysOffendsGodOnlyGodForgives :=
        ⟨hBody.nameJesusSaviorDoctrine.2.2.2.2.2.2.2.1,
         hBody.nameJesusSaviorDoctrine.2.2.2.2.2.2.2.2.1,
         hBody.nameJesusSaviorDoctrine.2.2.2.2.2.2.2.2.2.1⟩
      divineNamePresentInIncarnateSonExclusiveSalvation :=
        ⟨hBody.fullnessOfTimeAndAdoption.2.2.2.2.2, rfl⟩
      noOtherNameUnderHeavenActs4_12 := true
      mercySeatExpiationReconcilingWorldInChrist := true
      resurrectionGlorifiesNameOverDemonsAndGrantsPrayer := true }
  christ :=
    { officeFulfilledByJesus := M.officeFulfilledByJesus
      polePerson := M.polePerson
      isPurelyPoliticalMessianism := M.isPurelyPoliticalMessianism
      christMeansAnointedMessiahFulfillingTriad :=
        ⟨hBody.christMessiahDoctrine.1,
         (by intro h; cases h),
         (by intro h; cases h)⟩
      virginalSpiritConceptionInMaryAndDavidicLineage := true
      irenaeanTriadAnointingAndJordanManifestation :=
        ⟨hBody.christMessiahDoctrine.2.2.2.2.2.2.2.1,
         hBody.christMessiahDoctrine.2.2.2.2.2.2.2.2.1,
         hBody.christMessiahDoctrine.2.2.2.2.2.2.2.2.2.1⟩
      godAnointedJesusWithSpiritAndPowerActs10_38 := true
      acceptedMessiahshipRejectingPoliticalReduction :=
        hBody.christMessiahDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      transcendentSonOfManRansomRevealedOnCrossAndResurrection := true }
  onlySon :=
    { fatherEntity := M.fatherEntity
      createdKingOrAngelEntity := M.createdKingOrAngelEntity
      otAdoptiveSonshipCreaturelyNotDivinity :=
        ⟨hBody.onlySonOfGodDoctrine.1,
         hBody.onlySonOfGodDoctrine.2.1,
         hBody.onlySonOfGodDoctrine.2.2.2.1⟩
      petrineAndPaulineConfessionCenterOfApostolicFaith := true
      uniqueFilialKnowledgeSeparatedFromDisciplesAdoption := true
      baptismTransfigurationOnlySonPreExistenceAndCenturion := true
      resurrectionDesignatesSonInPowerFullOfGraceAndTruth :=
        ⟨hBody.onlySonOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.onlySonOfGodDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  lord :=
    { orderedCivicObedienceAct := M.orderedCivicObedienceAct
      absolutizedEarthlySubmissionAct := M.absolutizedEarthlySubmissionAct
      kyriosRendersYHWHForFatherAndJesusAsGod :=
        ⟨hBody.lordKyriosAndDeonticDoctrine.2.2.1,
         hBody.lordKyriosAndDeonticDoctrine.2.2.2.1,
         hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.1⟩
      sovereigntyOverNatureIllnessDemonsDeathAndSin := true
      spiritPromptedAdorationMyLordAndMyGod := true
      divinePowerHonorGloryAndExaltationDueToJesus := true
      rightfulCivicLoyaltyOrderedToGod :=
        ⟨hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         by simp [MoralAct.evaluateObjective,
              hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
      absoluteSubmissionToCaesarIntrinsicallyDisordered :=
        ⟨hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      christLordIsKeyCenterAndPurposeOfHistory := true }
  pastoral :=
    { lpa425 := M.lpa425
      pa426 := M.pa426
      pa427 := M.pa427
      lpa428 := M.lpa428
      pa429 := M.pa429
      pa435 := M.pa435
      lpa451 := M.lpa451
      christocentricCatechesisLeadsToTrinity := true
      catechistActsAsChristSpokesman := true
      evangelizationFollowsCreedArticlesTwoToSeven := true
      holyNamePrayerActive := M.holyNamePrayerActive
      allHolyNameModesActive :=
        hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      idsExact :=
        ⟨hBody.pastoralAnchorsIntact.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
  jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 :=
    M.jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20
  johannineLogosGodJn1_1AndChristianRequirementActs8_37 :=
    M.johannineLogosGodJn1_1AndBosomJn1_18 ∧ M.christianIdentityRequiresSonOfGodBeliefActs8_37
  noOneSaysJesusIsLordExceptBySpirit1Cor12_3 :=
    M.noOneSaysJesusIsLordExceptBySpirit1Cor12_3
  bodyCoreFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def canonicalBaptismConfessionAct : MoralAct where
  isDeliberate := true
  followedConscienceJudgment := true
  conscience :=
    { attunedToObjectiveOrder := true
      invincibleIgnorance := false
      culpableNegligence := false
      followsJudgmentInGoodFaith := true }
  object :=
    { objectLabel := "confessJesusSonOfGod"
      conformsToTrueGood := true
      intrinsicallyEvil := false
      intrinsicallyDisordered := false }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "baptismalConfessionOfChrist"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true } }
  circumstances := []

/-- Lift `BlindA.Pillar1.JesusChristTitles.JesusChristTitlesBodyDoctrine` into `CanonicalJesusChristTitlesModel`. -/
def blindAToCanonical (B : JesusChristTitlesBodyDoctrine) : CanonicalJesusChristTitlesModel where
  ForgivenessAgent := B.nameJesus.ForgivenessAgent
  isDivineAgent := B.nameJesus.isDivineAgent
  canForgiveSin := B.nameJesus.canForgiveSin
  godAgent := B.nameJesus.godAgent
  mereCreatureAgent := B.nameJesus.mereCreatureAgent
  trinity := B.trinity
  analogy := B.analogy
  fatherEntity := B.onlySon.fatherEntity
  createdKingOrAngelEntity := B.onlySon.createdKingOrAngelEntity
  union := B.intro.union
  ecclesial := B.intro.ecclesial
  adoptionLife := B.intro.adoptionLife
  believerFreedom := B.intro.believerFreedom
  orderedCivicObedienceAct := B.lord.orderedCivicObedienceAct
  absolutizedEarthlySubmissionAct := B.lord.absolutizedEarthlySubmissionAct
  baptismalConfessionAct := canonicalBaptismConfessionAct
  lpa425 := B.pastoral.lpa425
  pa426 := B.pastoral.pa426
  pa427 := B.pastoral.pa427
  lpa428 := B.pastoral.lpa428
  pa429 := B.pastoral.pa429
  pa435 := B.pastoral.pa435
  lpa451 := B.pastoral.lpa451
  proclaimsChristForCommunionWithFatherAndSon := B.pastoral.lpa425.anchor.node.cccId = 425
  heartOfCatechesisIsPersonOfJesus := B.pastoral.christocentricCatechesisLeadsToTrinity = true
  catechesisRevealsEternalDesignAndTrinity := B.pastoral.christocentricCatechesisLeadsToTrinity = true
  catechistActsAsChristSpokesman := B.pastoral.catechistActsAsChristSpokesman = true
  catechistTeachesNothingOfSelfJn7_16 := B.pastoral.catechistActsAsChristSpokesman = true
  catechistSuffersLossToKnowAndShareCrossAndResurrection := B.pastoral.lpa428.anchor.node.cccId = 428
  lovingKnowledgeSparksEvangelization := B.pastoral.evangelizationFollowsCreedArticlesTwoToSeven = true
  evangelizationFollowsCreedArticlesTwoToSeven := B.pastoral.evangelizationFollowsCreedArticlesTwoToSeven = true
  holyNamePrayerActive := B.pastoral.holyNamePrayerActive
  prayerKyriosGreetingConclusionAndMaranatha := B.pastoral.lpa451.anchor.node.cccId = 451
  abrahamicPromiseFulfilled := B.intro.adoptionLife.adoptedFilialStatus = true
  bornOfWomanUnderLawRedemption := B.intro.adoptionLife.grace.gratuitouslyGiven = true
  fullnessOfTimeSentBelovedSon := B.trinity.ousiaOf B.trinity.son = B.trinity.godOusia
  concreteHistoricalNativityAndCrucifixion := B.intro.union.humanSpec.trueCorporealFlesh = true
  wordBecameFleshFullOfGraceUponGrace := B.intro.union.humanSpec.trueCorporealFlesh = true
  spiritAndFatherDrawPetrineConfession := B.intro.believerFreedom.cooperatingWithGrace = true
  petrineRockFoundingChurch := B.intro.ecclesial.foundation.petrinePrimacyAndSuccession = true
  jesusHebrewGodSaves := B.nameJesus.jesusMeansGodSavesIdentityAndMission = true
  gabrielAnnunciationNameLk1_31 := B.nameJesus.gabrielGaveNameToSaveFromSinMt1_21 = true
  identityAndMissionUnifiedInName := B.nameJesus.jesusMeansGodSavesIdentityAndMission = true
  recapitulatesSalvationHistory := B.nameJesus.recapitulatesSalvationHistory = true
  exodusLiberationPrefiguresSinSalvation := B.nameJesus.recapitulatesSalvationHistory = true
  sinAlwaysOffendsGod := ∀ a : B.nameJesus.ForgivenessAgent, B.nameJesus.canForgiveSin a → B.nameJesus.isDivineAgent a
  awarenessOfSinUniversalityInvokesRedeemer := B.nameJesus.isDivineAgent B.nameJesus.godAgent
  divineNamePresentInIncarnateSon := B.trinity.ousiaOf B.trinity.son = B.trinity.godOusia
  unitedHimselfToAllMenByIncarnation := B.nameJesus.noOtherNameUnderHeavenActs4_12 = true
  universalAccessToInvokeJesusName := B.nameJesus.noOtherNameUnderHeavenActs4_12 = true
  noOtherNameUnderHeavenActs4_12 := B.nameJesus.noOtherNameUnderHeavenActs4_12 = true
  yomKippurHighPriestMercySeatTypology := B.nameJesus.mercySeatExpiationReconcilingWorldInChrist = true
  christExpiatoryBloodReconcilesWorld := B.nameJesus.mercySeatExpiationReconcilingWorldInChrist = true
  resurrectionManifestsNameAboveEveryName := B.nameJesus.resurrectionGlorifiesNameOverDemonsAndGrantsPrayer = true
  evilSpiritsFearJesusName := B.nameJesus.resurrectionGlorifiesNameOverDemonsAndGrantsPrayer = true
  disciplesPerformMiraclesInJesusName := B.nameJesus.resurrectionGlorifiesNameOverDemonsAndGrantsPrayer = true
  fatherGrantsAllAskedInJesusName := B.nameJesus.resurrectionGlorifiesNameOverDemonsAndGrantsPrayer = true
  officeFulfilledByJesus := B.christ.officeFulfilledByJesus
  officeWitness := fun
    | .king => 0
    | .priest => 1
    | .prophet => 2
  otConsecratoryAnointingForMission := ∀ o : MessianicOfficeKind, B.christ.officeFulfilledByJesus o
  inauguratesDefinitiveKingdom := ∀ o : MessianicOfficeKind, B.christ.officeFulfilledByJesus o
  shepherdsProclamationSaviorChristLord := B.christ.virginalSpiritConceptionInMaryAndDavidicLineage = true
  virginalSpiritConceptionInMary := B.christ.virginalSpiritConceptionInMaryAndDavidicLineage = true
  josephSpousalDavidicLineage := B.christ.virginalSpiritConceptionInMaryAndDavidicLineage = true
  polePerson := B.christ.polePerson
  revealedToIsraelAtJordanBaptismActs10_38 := B.christ.godAnointedJesusWithSpiritAndPowerActs10_38 = true
  worksAndWordsManifestHolyOneOfGod := B.christ.godAnointedJesusWithSpiritAndPowerActs10_38 = true
  recognizedAsSonOfDavidByJewsAndGentiles := B.christ.isPurelyPoliticalMessianism = false
  acceptedMessiahTitleWithReserve := B.christ.isPurelyPoliticalMessianism = false
  isPurelyPoliticalMessianism := B.christ.isPurelyPoliticalMessianism
  announcesImminentPassionUponPetrineConfession := B.christ.transcendentSonOfManRansomRevealedOnCrossAndResurrection = true
  dualDisclosureTranscendentSonOfManAndSufferingServant := B.christ.transcendentSonOfManRansomRevealedOnCrossAndResurrection = true
  trueKingshipRevealedOnCross := B.christ.transcendentSonOfManRansomRevealedOnCrossAndResurrection = true
  postResurrectionActs2_36Proclamation := B.christ.transcendentSonOfManRansomRevealedOnCrossAndResurrection = true
  otAdoptiveRecipientActive := fun _ =>
    SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠ SonshipOrderKind.eternalNaturalDivineSonship
  otMessiahTitleDidNotNecessarilyImplyDivinity :=
    SonshipOrderKind.otAdoptiveCreaturelyIntimacy ≠ SonshipOrderKind.eternalNaturalDivineSonship
  peterConfessionRevealedByHeavenlyFather := B.onlySon.petrineAndPaulineConfessionCenterOfApostolicFaith = true
  paulDamascusGraceRevelationOfSon := B.onlySon.petrineAndPaulineConfessionCenterOfApostolicFaith = true
  apostolicFaithCenteredOnDivineSonship := B.onlySon.petrineAndPaulineConfessionCenterOfApostolicFaith = true
  sanhedrinAffirmsSonOfGodLk22_70 := B.onlySon.uniqueFilialKnowledgeSeparatedFromDisciplesAdoption = true
  uniqueFilialKnowledgeAboveServantsAndAngels := B.onlySon.uniqueFilialKnowledgeSeparatedFromDisciplesAdoption = true
  distinguishesMyFatherFromYourFather := B.onlySon.uniqueFilialKnowledgeSeparatedFromDisciplesAdoption = true
  baptismAndTransfigurationBelovedSonVoice := B.onlySon.baptismTransfigurationOnlySonPreExistenceAndCenturion = true
  callsSelfOnlySonAffirmingEternalPreExistence := B.onlySon.baptismTransfigurationOnlySonPreExistenceAndCenturion = true
  asksFaithInNameOfOnlySon := B.onlySon.baptismTransfigurationOnlySonPreExistenceAndCenturion = true
  centurionConfessionAtCross := B.onlySon.baptismTransfigurationOnlySonPreExistenceAndCenturion = true
  fullMeaningGraspedOnlyInPaschalMystery := B.onlySon.baptismTransfigurationOnlySonPreExistenceAndCenturion = true
  resurrectionManifestsSonshipInGlorifiedHumanity := B.trinity.personalPropriety B.trinity.son = .filiation
  rom1_3DesignatedSonInPowerAndJn1_14GraceTruth := B.trinity.generates B.trinity.father B.trinity.son
  lxxRendersIneffableYHWHAsKyrios := B.trinity.ousiaOf B.trinity.father = B.trinity.godOusia
  ntAppliesFullDivineKyriosToFatherAndJesus := B.trinity.ousiaOf B.trinity.son = B.trinity.godOusia
  veiledPs110AndExplicitApostolicSelfAscription := B.lord.sovereigntyOverNatureIllnessDemonsDeathAndSin = true
  sovereigntyOverNatureIllnessDemonsDeathAndSin := B.lord.sovereigntyOverNatureIllnessDemonsDeathAndSin = true
  petitionersRespectAndTrustForHealing := B.lord.spiritPromptedAdorationMyLordAndMyGod = true
  spiritPromptedRecognitionOfDivineMystery := B.lord.spiritPromptedAdorationMyLordAndMyGod = true
  risenEncounterAdorationMyLordAndMyGod := B.lord.spiritPromptedAdorationMyLordAndMyGod = true
  equalDivinePowerHonorGloryDueAsFormOfGod := B.lord.divinePowerHonorGloryAndExaltationDueToJesus = true
  fatherExaltsRisenLordInGlory := B.lord.divinePowerHonorGloryAndExaltationDueToJesus = true
  submitFreedomOnlyToGodFatherAndLordJesusChrist :=
    B.lord.orderedCivicObedienceAct.evaluateObjective = .morallyGood
  christLordIsKeyCenterAndPurposeOfHistory := B.lord.christLordIsKeyCenterAndPurposeOfHistory = true
  jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20 := B.jesusIsComingOneLk7_19AndHopeOfIsraelActs28_20
  johannineLogosGodJn1_1AndBosomJn1_18 := B.johannineLogosGodJn1_1AndChristianRequirementActs8_37
  christianIdentityRequiresSonOfGodBeliefActs8_37 := B.johannineLogosGodJn1_1AndChristianRequirementActs8_37
  confessingOrInvokingLordMeansBelievingDivinity := B.noOneSaysJesusIsLordExceptBySpirit1Cor12_3
  noOneSaysJesusIsLordExceptBySpirit1Cor12_3 := B.noOneSaysJesusIsLordExceptBySpirit1Cor12_3
  fullHypostaticUnionCanonicalProp := B.intro.union.isCanonical = true

/--
@provenance ccc_id=422 span=0..404 register=R1_ONTOLOGY
@provenance ccc_id=425 span=0..906 register=R4_PASTORAL
@provenance ccc_id=428 span=0..370 register=R4_PASTORAL
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
Every `BlindA.Pillar1.JesusChristTitles.JesusChristTitlesBodyDoctrine` satisfying
open-reception readiness on its three `LiturgicalPrayerAnchor`s (`425, 428, 451`)
lifts into `CanonicalJesusChristTitlesBody`, while exporting an explicit witness
for `IP-1305` (`fullHypostaticUnionCanonicalProp`).
-/
theorem blindA_implies_canonicalBody_and_ip1305
    (B : JesusChristTitlesBodyDoctrine)
    (hOpen425 : B.pastoral.lpa425.disposesToOpenReception = true)
    (hOpen428 : B.pastoral.lpa428.disposesToOpenReception = true)
    (hOpen451 : B.pastoral.lpa451.disposesToOpenReception = true)
    (hPastBools :
      B.pastoral.christocentricCatechesisLeadsToTrinity = true ∧
      B.pastoral.catechistActsAsChristSpokesman = true ∧
      B.pastoral.evangelizationFollowsCreedArticlesTwoToSeven = true) :
    let M := blindAToCanonical B
    CanonicalJesusChristTitlesBody M ∧
    IP1305_IntroIncarnationToChalcedonianUnionBridge M.union
      M.concreteHistoricalNativityAndCrucifixion
      M.fullHypostaticUnionCanonicalProp := by
  intro M
  have hfl := B.bodyCoreFlagsHold
  have hfull := B.intro.fullnessOfTimeAbrahamicFulfillmentAndAdoption
  have hhist := B.intro.historicalBethlehemCrucifixionOfEternalWord
  have hpet := B.intro.graceDrawnPetrineConfessionFoundsChurch
  have hsin := B.nameJesus.sinAlwaysOffendsGodOnlyGodForgives
  have hchr := B.christ.christMeansAnointedMessiahFulfillingTriad
  have hir := B.christ.irenaeanTriadAnointingAndJordanManifestation
  have hot := B.onlySon.otAdoptiveSonshipCreaturelyNotDivinity
  have hres := B.onlySon.resurrectionDesignatesSonInPowerFullOfGraceAndTruth
  have hkyr := B.lord.kyriosRendersYHWHForFatherAndJesusAsGod
  have hciv := B.lord.rightfulCivicLoyaltyOrderedToGod
  have hcae := B.lord.absoluteSubmissionToCaesarIntrinsicallyDisordered
  have hpids := B.pastoral.idsExact
  have hpolInj : ∀ p1 p2 : MessianicAnointingPole,
      p1 ≠ p2 → B.christ.polePerson p1 ≠ B.christ.polePerson p2 := by
    intro p1 p2 hne
    have ht := B.trinity.threeDistinctHypostases
    cases p1 <;> cases p2
    · exact absurd rfl hne
    · rw [hir.1, hir.2.1]; exact ht.1
    · rw [hir.1, hir.2.2]; exact ht.2.2
    · rw [hir.2.1, hir.1]; exact ht.1.symm
    · exact absurd rfl hne
    · rw [hir.2.1, hir.2.2]; exact ht.2.1
    · rw [hir.2.2, hir.1]; exact ht.2.2.symm
    · rw [hir.2.2, hir.2.1]; exact ht.2.1.symm
    · exact absurd rfl hne
  have hoffInj : ∀ o1 o2 : MessianicOfficeKind,
      o1 ≠ o2 → M.officeWitness o1 ≠ M.officeWitness o2 := by
    intro o1 o2 hne
    dsimp [M, blindAToCanonical]
    cases o1 <;> cases o2 <;> simp at hne ⊢
  have hBody : CanonicalJesusChristTitlesBody M :=
    { fullnessOfTimeAndAdoption :=
        ⟨hfull.1, hfull.2.1, hfull.2.2, hfull.1, hfull.2.1, hfull.2.2⟩
      historicalIncarnationWithoutChalcedonLeak :=
        ⟨hhist.2.2, hhist.2.2, hhist.2.1, hhist.2.2⟩
      petrineConfessionAndRock :=
        ⟨hpet.2.1, hpet.2.2.1, hpet.1, hpet.2.1, hpet.2.2.1, hpet.2.2.2⟩
      nameJesusSaviorDoctrine :=
        ⟨hfl.1, hfl.2.1, hfl.1, hfl.2.2.1, hfl.2.2.1, hsin.2.2, hsin.1,
         hsin.1, hsin.2.1, hsin.2.2, B.trinity.sonIsGod,
         hfl.2.2.2.1, hfl.2.2.2.1, hfl.2.2.2.1,
         hfl.2.2.2.2.1, hfl.2.2.2.2.1,
         hfl.2.2.2.2.2.1, hfl.2.2.2.2.2.1, hfl.2.2.2.2.2.1, hfl.2.2.2.2.2.1⟩
      christMessiahDoctrine :=
        ⟨hchr.1, hoffInj, hchr.1, hchr.1,
         hfl.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.1,
         hir.1, hir.2.1, hir.2.2, hpolInj,
         hfl.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.1,
         B.christ.acceptedMessiahshipRejectingPoliticalReduction,
         B.christ.acceptedMessiahshipRejectingPoliticalReduction,
         B.christ.acceptedMessiahshipRejectingPoliticalReduction,
         hfl.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.1⟩
      onlySonOfGodDoctrine :=
        ⟨hot.1, hot.2.1, fun _ => hot.2.2, hot.2.2, hot.2.2,
         hfl.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.1,
         hres.1, hres.2, hres.1, hres.2⟩
      lordKyriosAndDeonticDoctrine :=
        ⟨hkyr.1, hkyr.2.1, hkyr.1, hkyr.2.1, hkyr.2.2,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hciv.2.2, hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hciv.1, hciv.2.1, hcae.1, hcae.2.1, hcae.2.2, rfl⟩
      pastoralAnchorsIntact :=
        ⟨hpids.1, B.pastoral.lpa425.anchor.isPastoral, hOpen425, hpids.1,
         hpids.2.1, B.pastoral.pa426.isPastoral,
         hPastBools.1, hPastBools.1,
         hpids.2.2.1, B.pastoral.pa427.isPastoral,
         hPastBools.2.1, hPastBools.2.1,
         hpids.2.2.2.1, B.pastoral.lpa428.anchor.isPastoral, hOpen428, hpids.2.2.2.1,
         hpids.2.2.2.2.1, B.pastoral.pa429.isPastoral,
         hPastBools.2.2, hPastBools.2.2,
         hpids.2.2.2.2.2.1, B.pastoral.pa435.isPastoral,
         B.pastoral.allHolyNameModesActive,
         hpids.2.2.2.2.2.2, B.pastoral.lpa451.anchor.isPastoral, hOpen451,
         hpids.2.2.2.2.2.2⟩ }
  have hip1305 : IP1305_IntroIncarnationToChalcedonianUnionBridge M.union
      M.concreteHistoricalNativityAndCrucifixion
      M.fullHypostaticUnionCanonicalProp :=
    { historicalWordMadeFleshToCanonicalUnion := fun _ _ _ => hhist.1 }
  exact ⟨hBody, hip1305⟩

/--
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Exact unconditional equivalence for `InBrief452..454` and modulo-`IP-1303` equivalence
for `InBrief455` between `CanonicalJesusChristTitlesModel` and `BlindA` under `toBlindADoctrine`.
-/
theorem canonical_inBrief_iff_blindA_core
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hUnionCan : M.union.isCanonical = true) :
    let A := toBlindADoctrine M hBody hUnionCan
    (InBrief452 M ↔ FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief452 A) ∧
    (InBrief453 M ↔ FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief453 A) ∧
    (InBrief454 M ↔ FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief454 A) ∧
    (InBrief455 M ↔
      (FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief455 A ∧
       M.confessingOrInvokingLordMeansBelievingDivinity)) := by
  intro A
  have h52 := body_directly_entails_inBrief452 M hBody
  have hc53 := body_directly_entails_inBrief453_core M hBody
  have hc54 := body_directly_entails_inBrief454_core M hBody
  have hc55 := body_directly_entails_inBrief455_core M hBody
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.JesusChristTitles.body_directly_entails_inBrief452 A
    · intro _; exact h52
  · constructor
    · intro h; exact ⟨⟨hc53.1, rfl, h.2.2⟩⟩
    · intro h; exact ⟨hc53.1, hc53.2, h.1.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, hc54.2.2.1, rfl, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
    · intro h; exact ⟨hc54.1, hc54.2.1, hc54.2.2.1, hc54.2.2.2, h.1.2.2.2.1, h.1.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨⟨rfl, rfl, rfl, h.2.2.2.2⟩⟩, h.2.2.2.1⟩
    · intro h; exact ⟨hc55.1, hc55.2.1, hc55.2.2, h.2, h.1.1.2.2.2⟩

/--
@provenance ccc_id=452 span=0..234 register=R1_ONTOLOGY
@provenance ccc_id=453 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=454 span=0..297 register=R1_ONTOLOGY
@provenance ccc_id=455 span=0..186 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all four *In Brief* propositions (`CCC 452..455`)
between `CanonicalJesusChristTitlesModel` and `BlindA`, parameterized by `IP-1303`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M)
    (hUnionCan : M.union.isCanonical = true)
    (hip1303 : IP1303_KyriosInvocationDivinityEquivalenceBridge
      M.ntAppliesFullDivineKyriosToFatherAndJesus
      M.equalDivinePowerHonorGloryDueAsFormOfGod
      M.prayerKyriosGreetingConclusionAndMaranatha
      M.confessingOrInvokingLordMeansBelievingDivinity) :
    let A := toBlindADoctrine M hBody hUnionCan
    (InBrief452 M ↔ FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief452 A) ∧
    (InBrief453 M ↔ FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief453 A) ∧
    (InBrief454 M ↔ FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief454 A) ∧
    (InBrief455 M ↔ FormalCCC.BlindA.Pillar1.JesusChristTitles.InBrief455 A) := by
  have hcore := canonical_inBrief_iff_blindA_core M hBody hUnionCan
  have hdiv := hip1303.kyriosWorshipToDivinityBeliefNorm
    hBody.lordKyriosAndDeonticDoctrine.2.1
    hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.2.2.2.2.2.2.1
    hBody.pastoralAnchorsIntact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, ?_⟩
  constructor
  · intro h; exact (hcore.2.2.2.mp h).1
  · intro h; exact hcore.2.2.2.mpr ⟨h, hdiv⟩

end FormalCCC.Adjudicated.Pillar1.JesusChristTitles
