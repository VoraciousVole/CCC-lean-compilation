import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection
import FormalCCC.BlindA.Pillar1.DescentAndResurrection
import FormalCCC.BlindB.Pillar1.DescentAndResurrection

/-!
Adjudicated canonical formalization of Cluster `P1_21_DescentAndResurrection`
(`CCC 631..658`, Tier 1, Article 5 intro `631`, `inBriefBlock_20` / `B20` `636..637`,
and `inBriefBlock_21` / `B21` `656..658`):
- Locks `CanonicalDescentAndResurrectionModel`, `CanonicalDescentAndResurrectionBody`
  (`CCC 631..635, 638..655`), and `DescentAndResurrectionInBriefPredicates`
  (`CCC 636..637, 656..658`).
- Unifies Track A (`WitnessPerson` five-role eyewitness structure with `w ≠ p`,
  `RaisingModeKind`, `resurrectionOp : OperationAdExtra` with personal proprieties,
  `TypologicalPrefiguration` `[632,633,634,636,637]`, strict `InBrief636` & `InBrief657`
  anti-smoothing boundaries) and Track B (`AbodeStateCarrier`, 3-way `AbodeOfDeadKind`
  separating `sheolUnjust`, `sheolAbrahamBosomJust`, and `gehennaDamnation`,
  `BodyModeCarrier`, `EcclesialCommunion`, `AnalogicalPredicationSystem`,
  `easterFaithGrace`, `GraceFreeWillCooperation`, `PaschalBenefitPhase`, and split
  `637` bridges).
- Anchors `CCC 635` (`R4_PASTORAL`) non-vacuously via `Kernel.Pastoral` (`PastoralAnchor`,
  `LiturgicalPrayerAnchor`, `TypologicalPrefiguration`), verifies all `5` secondary
  register annotations (`631, 635, 638, 647, 654`), and confirms exact register counts
  (`27 R1_ONTOLOGY`, `1 R4_PASTORAL`, `0 R2`, `0 R3`).
- Proves direct zero-bridge entailment for `InBrief656` alongside direct Body cores
  for `636, 637, 657, 658`, isolating `IP-1420 .. IP-1425` explicitly.
- Proves full bidirectional equivalence `BlindA ↔ Canonical ↔ BlindB` (`636` & `657`
  modulo `IP-1420` & `IP-1424` on Track B).
-/

namespace FormalCCC.Adjudicated.Pillar1.DescentAndResurrection

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection
open FormalCCC.BlindA.Pillar1.DescentAndResurrection
  (SheolOccupantGroup ResurrectionWitnessRole RaisingModeKind
   DescentPastoralRegistry DescentIntoHellDoctrine HistoricalAndGloriousResurrection
   TrinitarianResurrectionAndPaschalEfficacy DescentAndResurrectionBodyDoctrine)
open FormalCCC.BlindB.Pillar1.DescentAndResurrection
  (AbodeOfDeadKind RisenBodyContrast ResurrectionWitnessTier PaschalBenefitPhase
   DescentResurrectionSystem DescentResurrectionBody)

/-! ## Section 1: Blocks `B20` & `B21` Alignment, `R4_PASTORAL` Anchor (`635`), & Enum Bijections -/

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Cluster descriptor for `P1_21_DescentAndResurrection` (`CCC 631..658`, Tier 1).
-/
def adjClusterRef_P1_21 : ClusterRef :=
  { clusterId := "P1_21_DescentAndResurrection"
    pillar := 1
    startId := 631
    endId := 658
    dominantRegister := .R1_ONTOLOGY }

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Ordered slice of all `28` structural nodes (`CCC 631..658`) from `p1Chunk12[30..49]` and `p1Chunk13[0..7]`.
-/
def adjDescentAndResurrectionNodes : List ParagraphNode :=
  p1Chunk12.drop 30 ++ p1Chunk13.take 8

/-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
def adjNode635 : ParagraphNode := p1Chunk12[34]'(by decide)

/-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
def adjPastoralAnchor_635 : PastoralAnchor :=
  { node := adjNode635
    span := { cccId := 635, spanStart := 0, spanEnd := 1215, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := List.all_eq_true.mp p1Chunk12_valid _ (List.getElem_mem _)
    validSpan := rfl }

/-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
def adjLiturgicalAnchor_635 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_635
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
def adjTypoAnchor_635 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_635
    figureKind := .liturgicalDoxology
    fulfillmentCccIds := [632, 633, 634, 636, 637]
    fulfillmentIdsValid := rfl }

/-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
def adjDescentPastoralAnchors : List PastoralAnchor :=
  [adjPastoralAnchor_635]

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=638 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=647 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Structural verification confirming `adjClusterRef_P1_21`, `inBriefBlock_20` (`B20`),
`inBriefBlock_21` (`B21`), Article 5 intro `631`, exact register counts (`27 R1_ONTOLOGY`,
`0 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `1 R4_PASTORAL`), all `5` secondary register
annotations (`631, 635, 638, 647, 654`), and universal node validity.
-/
theorem adjudicated_inBriefBlock_B20_B21_aligned :
    adjClusterRef_P1_21.isValid = true ∧
    inBriefBlock_20.blockId = "B20" ∧
    inBriefBlock_20.pillar = 1 ∧
    blockValid inBriefBlock_20 = true ∧
    inBriefBlock_20.isCrossArticle = false ∧
    inBriefBlock_20.bodyIds = [632, 633, 634, 635] ∧
    inBriefBlock_20.inBriefIds = [636, 637] ∧
    inBriefBlock_21.blockId = "B21" ∧
    inBriefBlock_21.pillar = 1 ∧
    blockValid inBriefBlock_21 = true ∧
    inBriefBlock_21.isCrossArticle = false ∧
    inBriefBlock_21.bodyIds = List.range' 638 18 ∧
    inBriefBlock_21.inBriefIds = [656, 657, 658] ∧
    adjDescentAndResurrectionNodes.length = 28 ∧
    adjDescentAndResurrectionNodes.map (·.cccId) =
      [631] ++ inBriefBlock_20.bodyIds ++ inBriefBlock_20.inBriefIds ++
      inBriefBlock_21.bodyIds ++ inBriefBlock_21.inBriefIds ∧
    adjDescentAndResurrectionNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 27 ∧
    adjDescentAndResurrectionNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjDescentAndResurrectionNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjDescentAndResurrectionNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 1 ∧
    (p1Chunk12[30]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk12[34]'(by decide)).secondaryRegisters = [.R1_ONTOLOGY] ∧
    (p1Chunk12[37]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk12[46]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p1Chunk13[3]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    adjDescentAndResurrectionNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Enum Taxonomies & Track A / Track B Isomorphisms -/

/--
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
Canonical three-way distinction between the ungodly in *Sheol*, the righteous in
Abraham's bosom awaiting redemption, and the hell of eternal exclusion (`CCC 633`).
-/
inductive CanonicalAbodeKind where
  | sheolUnjust
  | sheolAbrahamBosomJust
  | gehennaDamnation
  deriving DecidableEq, Repr, BEq

def abodeToB : CanonicalAbodeKind → AbodeOfDeadKind
  | .sheolUnjust => .sheolUnjust
  | .sheolAbrahamBosomJust => .sheolAbrahamBosomJust
  | .gehennaDamnation => .gehennaDamnation

def abodeFromB : AbodeOfDeadKind → CanonicalAbodeKind
  | .sheolUnjust => .sheolUnjust
  | .sheolAbrahamBosomJust => .sheolAbrahamBosomJust
  | .gehennaDamnation => .gehennaDamnation

theorem abode_iso_left (k : CanonicalAbodeKind) : abodeFromB (abodeToB k) = k := by
  cases k <;> rfl

theorem abode_iso_right (k : AbodeOfDeadKind) : abodeToB (abodeFromB k) = k := by
  cases k <;> rfl

def abodeToA : CanonicalAbodeKind → SheolOccupantGroup
  | .sheolUnjust => .damnedInEternalExclusion
  | .sheolAbrahamBosomJust => .righteousInAbrahamsBosom
  | .gehennaDamnation => .damnedInEternalExclusion

def witnessRoleToTier : ResurrectionWitnessRole → ResurrectionWitnessTier
  | .maryMagdaleneAndHolyWomen => .maryMagdaleneAndWomen
  | .simonPeter => .simonPeterAndTwelve
  | .theTwelveApostles => .simonPeterAndTwelve
  | .overFiveHundredBrethren => .fiveHundredAndJames
  | .jamesAndAllApostles => .fiveHundredAndJames

def raisingAToB : RaisingModeKind → RisenBodyContrast
  | .preEasterMortalResuscitation => .resuscitatedMortalEarthly
  | .christGlorifiedResurrectionBeyondSpaceTime => .glorifiedRisenBeyondSpaceTime

def raisingBToA : RisenBodyContrast → RaisingModeKind
  | .resuscitatedMortalEarthly => .preEasterMortalResuscitation
  | .glorifiedRisenBeyondSpaceTime => .christGlorifiedResurrectionBeyondSpaceTime

theorem raising_iso_left (r : RaisingModeKind) : raisingBToA (raisingAToB r) = r := by
  cases r <;> rfl

theorem raising_iso_right (r : RisenBodyContrast) : raisingAToB (raisingBToA r) = r := by
  cases r <;> rfl

/--
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=641 span=0..602 register=R1_ONTOLOGY
@provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY
Non-vacuous verification of the cluster's sole `R4_PASTORAL` anchor (`CCC 635`):
valid node/span bounds, `B20` summary linkage, `LiturgicalPrayerAnchor` disposition,
`TypologicalPrefiguration` targets `[632, 633, 634, 636, 637]`, and distinctness
of canonical eschatological, eyewitness, and raising-mode classifiers.
-/
theorem adjudicated_descent_pastoral_anchor_verified :
    adjDescentPastoralAnchors.length = 1 ∧
    adjDescentPastoralAnchors.map (fun pa => pa.node.cccId) = [635] ∧
    (∀ pa ∈ adjDescentPastoralAnchors,
      1 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 2865 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength ∧
      pa.node.primaryRegister = .R4_PASTORAL ∧
      !pa.node.isInBrief = true ∧
      pa.node.summarizedByInBriefIds = inBriefBlock_20.inBriefIds) ∧
    adjLiturgicalAnchor_635.anchor = adjPastoralAnchor_635 ∧
    adjLiturgicalAnchor_635.disposesToOpenReception = true ∧
    adjTypoAnchor_635.anchor = adjPastoralAnchor_635 ∧
    adjTypoAnchor_635.fulfillmentCccIds = [632, 633, 634, 636, 637] ∧
    CanonicalAbodeKind.sheolAbrahamBosomJust ≠ CanonicalAbodeKind.gehennaDamnation ∧
    ResurrectionWitnessRole.maryMagdaleneAndHolyWomen ≠ ResurrectionWitnessRole.simonPeter ∧
    RaisingModeKind.preEasterMortalResuscitation ≠
      RaisingModeKind.christGlorifiedResurrectionBeyondSpaceTime := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro pa hmem
    simp only [adjDescentPastoralAnchors, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ## Section 2: Frozen Canonical Structures (`CanonicalDescentAndResurrectionModel`, `CanonicalDescentAndResurrectionBody`, `DescentAndResurrectionInBriefPredicates`) -/

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=634 span=0..393 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=638 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=639 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=640 span=0..890 register=R1_ONTOLOGY
@provenance ccc_id=641 span=0..602 register=R1_ONTOLOGY
@provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY
@provenance ccc_id=643 span=0..927 register=R1_ONTOLOGY
@provenance ccc_id=644 span=0..637 register=R1_ONTOLOGY
@provenance ccc_id=645 span=0..829 register=R1_ONTOLOGY
@provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY
@provenance ccc_id=647 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=649 span=0..352 register=R1_ONTOLOGY
@provenance ccc_id=650 span=0..429 register=R1_ONTOLOGY
@provenance ccc_id=651 span=0..374 register=R1_ONTOLOGY
@provenance ccc_id=652 span=0..241 register=R1_ONTOLOGY
@provenance ccc_id=653 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
Canonical adjudicated semantic model for `P1_21_DescentAndResurrection` (`CCC 631..658`),
unifying Track A and Track B carriers, `HypostaticUnion`, `TrinitarianOntology`,
`AnalogicalPredicationSystem`, `EcclesialCommunion`, `EschatologicalJudgment`,
`SupernaturalLife`, `GraceFreeWillCooperation`, and `Kernel.Pastoral` (`635`), while
isolating unassumed *In Brief* bridge targets (`IP-1420 .. IP-1425`) outside
`CanonicalDescentAndResurrectionBody`.
-/
structure CanonicalDescentAndResurrectionModel where
  -- Kernel carriers
  christology : HypostaticUnion
  analogical : AnalogicalPredicationSystem
  creatorProfile : CreatorDomain
  creatureProfile : CreatureDomain
  divineSubject : analogical.Entity
  creatureSubject : analogical.Entity
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  easterFaithGrace : GraceGift
  paschalNewLife : SupernaturalLife
  believerCooperation : GraceFreeWillCooperation
  resurrectionOp : christology.trinity.OperationAdExtra
  -- Typed non-singleton carriers
  WitnessPerson : Type
  witnessRoleOf : WitnessPerson → ResurrectionWitnessRole
  initiallyDoubted : WitnessPerson → Prop
  cameToFaithByEncounterAndGrace : WitnessPerson → Prop
  AbodeStateCarrier : Type
  justLimboFathersState : AbodeStateCarrier
  damnationHellState : AbodeStateCarrier
  abodeKindOf : AbodeStateCarrier → CanonicalAbodeKind
  BodyModeCarrier : Type
  mortalResuscitationMode : BodyModeCarrier
  gloriousRisenMode : BodyModeCarrier
  bodyModeKindOf : BodyModeCarrier → RaisingModeKind
  -- Pastoral anchor (`635`)
  pastoral635 : PastoralAnchor
  liturgical635 : LiturgicalPrayerAnchor
  typo635 : TypologicalPrefiguration
  /-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
  deadHearSonVoiceAndLive : Prop
  /-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
  deathAndDevilConqueredHeb2_14 : Prop
  /-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
  holySaturdayHomilyAwakensAdamAndEve : Prop
  -- I. Descent into *Sheol* / *Hades* (`631..634`)
  /-- @provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY -/
  paschalUnityOfDescentAndThirdDayRising : Prop
  /-- @provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY -/
  lifeSprangFromDepthsOfDeath : Prop
  /-- @provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY -/
  realDeathAndSoulSojournAmongDead : Prop
  /-- @provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY -/
  soulJoinedDeadYetDescendedAsSavior : Prop
  /-- @provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY -/
  proclaimedGoodNewsToImprisonedSpirits : Prop
  /-- @provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY -/
  sheolDeprivedOfVisionBeforeRedeemer : Prop
  /-- @provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY -/
  abodeKindsDifferentiated : CanonicalAbodeKind → Prop
  /-- @provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY -/
  deliveredByChristDescent : CanonicalAbodeKind → Prop
  /-- @provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY -/
  didNotDeliverDamnedNorDestroyHell : Prop
  /-- @provenance ccc_id=634 span=0..393 register=R1_ONTOLOGY -/
  gospelToDeadFulfillsMessianicRedemption : Prop
  /-- @provenance ccc_id=634 span=0..393 register=R1_ONTOLOGY -/
  redemptionExtendedAcrossAllTimesAndPlaces : Prop
  -- II. Historical Reality & Transcendence of the Resurrection (`638..647`)
  /-- @provenance ccc_id=638 span=0..545 register=R1_ONTOLOGY -/
  crowningTruthPreachedWithCross : Prop
  /-- @provenance ccc_id=639 span=0..624 register=R1_ONTOLOGY -/
  historicalEventWithVerifiedManifestations : Prop
  /-- @provenance ccc_id=639 span=0..624 register=R1_ONTOLOGY -/
  earlyCorinthianTraditionReceivedAndDelivered : Prop
  /-- @provenance ccc_id=640 span=0..890 register=R1_ONTOLOGY -/
  emptyTombEssentialSignNotSoleDirectProof : Prop
  /-- @provenance ccc_id=640 span=0..890 register=R1_ONTOLOGY -/
  linenClothsDisclosedNonHumanAbsence : Prop
  /-- @provenance ccc_id=641 span=0..602 register=R1_ONTOLOGY -/
  womenFirstMessengersAndPeterConfirmsBrethren : Prop
  /-- @provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY -/
  apostlesFoundationStonesAndConcreteWitnesses : Prop
  /-- @provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY -/
  overFiveHundredJamesAndAllApostlesWitnessed : Prop
  /-- @provenance ccc_id=643 span=0..927 register=R1_ONTOLOGY -/
  disciplesDemoralizedAndInitiallyDisbelieved : Prop
  /-- @provenance ccc_id=643 span=0..927 register=R1_ONTOLOGY -/
  elevenRebukedForUnbeliefHardnessOfHeart : Prop
  /-- @provenance ccc_id=644 span=0..637 register=R1_ONTOLOGY -/
  ghostFearAndDoubtRefuteCredulityProjection : Prop
  /-- @provenance ccc_id=644 span=0..637 register=R1_ONTOLOGY -/
  faithProducedByGraceFromDirectEncounter : Prop
  /-- @provenance ccc_id=645 span=0..829 register=R1_ONTOLOGY -/
  touchAndMealsVerifySameCrucifiedWoundedBody : Prop
  /-- @provenance ccc_id=645 span=0..829 register=R1_ONTOLOGY -/
  gloriousBodyUnboundBySpaceAndTime : Prop
  /-- @provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY -/
  distinctFromLazarusMortalResuscitation : Prop
  /-- @provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY -/
  bodyEnteredSpiritFilledHeavenlyLife : Prop
  /-- @provenance ccc_id=647 span=0..860 register=R1_ONTOLOGY -/
  unobservedTransitionTranscendsHistory : Prop
  /-- @provenance ccc_id=647 span=0..860 register=R1_ONTOLOGY -/
  manifestedOnlyToChosenWitnessesNotWorld : Prop
  -- III. Trinitarian Operation, Hypostatic Reunion, & Paschal Efficacy (`648..655`)
  /-- @provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY -/
  trinitarianActionFatherRaisesSonBySpirit : Prop
  /-- @provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY -/
  sonHumanityIntroducedIntoTrinity : Prop
  /-- @provenance ccc_id=649 span=0..352 register=R1_ONTOLOGY -/
  sonEffectsOwnResurrectionByDivinePower : Prop
  /-- @provenance ccc_id=650 span=0..429 register=R1_ONTOLOGY -/
  divinePersonReunitesSeparatedSoulAndBody : Prop
  /-- @provenance ccc_id=651 span=0..374 register=R1_ONTOLOGY -/
  confirmsAllWorksTeachingsAndTranscendingTruths : Prop
  /-- @provenance ccc_id=652 span=0..241 register=R1_ONTOLOGY -/
  fulfillsOldTestamentAndJesusPredictions : Prop
  /-- @provenance ccc_id=653 span=0..611 register=R1_ONTOLOGY -/
  confirmsDivinityIAmAndCompletesIncarnation : Prop
  /-- @provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY -/
  paschalTwofoldSinLiberationAndNewLife : Prop
  /-- @provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY -/
  justificationReinstatesGraceAndFilialAdoption : Prop
  /-- @provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY -/
  brethrenByGraceSharingOnlySonsLife : Prop
  /-- @provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY -/
  benefitPhasesOrdered : PaschalBenefitPhase → Prop
  /-- @provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY -/
  firstfruitsPrincipleOfFutureResurrection : Prop
  /-- @provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY -/
  dwellsInHeartsMovingBelieversToLiveForHim : Prop
  -- Unassumed *In Brief* bridge targets (`636, 637, 657, 658`)
  /-- @provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY -/
  apostlesCreedDescentConfessesRealDeathAndConquestForUs : Prop
  /-- @provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY -/
  humanSoulUnitedToDivinePersonInDescent : Prop
  /-- @provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY -/
  openedHeavensGatesForPriorJust : Prop
  /-- @provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY -/
  emptyTombSignifiesInItselfCorruptionEscape : Prop
  /-- @provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY -/
  emptyTombPreparedDisciplesEncounter : Prop
  /-- @provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY -/
  col118Rom811SoulNowBodyLaterPartition : Prop

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY
@provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
Canonical Body constraints scoped strictly to `CCC 631..635` and `CCC 638..655`,
leaving uncovered *In Brief* bridge targets (`IP-1420 .. IP-1425`) unassumed.
-/
structure CanonicalDescentAndResurrectionBody
    (M : CanonicalDescentAndResurrectionModel) : Prop where
  /-- @provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY -/
  descentArticleAndPaschalUnity :
    M.paschalUnityOfDescentAndThirdDayRising ∧
    M.lifeSprangFromDepthsOfDeath
  /-- @provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY -/
  realDeathAndSoulSojourn :
    M.realDeathAndSoulSojournAmongDead ∧
    M.soulJoinedDeadYetDescendedAsSavior ∧
    M.proclaimedGoodNewsToImprisonedSpirits ∧
    M.christology.humanSpec.composition.isCanonical = true ∧
    M.christology.humanSpec.composition.hasMaterialBody = true ∧
    M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    M.christology.humanSpec.composition.soulIsImmortal = true
  /-- @provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY -/
  sheolLiberationAndHellNonAbolition :
    M.sheolDeprivedOfVisionBeforeRedeemer ∧
    (∀ k : CanonicalAbodeKind, M.abodeKindsDifferentiated k) ∧
    M.deliveredByChristDescent .sheolAbrahamBosomJust ∧
    ¬ M.deliveredByChristDescent .sheolUnjust ∧
    ¬ M.deliveredByChristDescent .gehennaDamnation ∧
    M.didNotDeliverDamnedNorDestroyHell ∧
    M.justLimboFathersState ≠ M.damnationHellState ∧
    M.abodeKindOf M.justLimboFathersState = .sheolAbrahamBosomJust ∧
    M.abodeKindOf M.damnationHellState = .gehennaDamnation ∧
    M.eschatology.isCanonical = true ∧
    M.eschatology.hellIsRealPossibleState = true ∧
    M.eschatology.mechanicalUniversalismRejected = true
  /-- @provenance ccc_id=634 span=0..393 register=R1_ONTOLOGY -/
  universalGospelFulfillment :
    M.gospelToDeadFulfillsMessianicRedemption ∧
    M.redemptionExtendedAcrossAllTimesAndPlaces
  /-- @provenance ccc_id=635 span=0..1215 register=R4_PASTORAL -/
  pastoralAnchor635Intact :
    M.pastoral635.node.cccId = 635 ∧
    M.pastoral635.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral635.span.cccId = 635 ∧
    M.pastoral635.span.spanEnd ≤ M.pastoral635.node.charLength ∧
    M.liturgical635.anchor = M.pastoral635 ∧
    M.liturgical635.disposesToOpenReception = true ∧
    M.typo635.anchor = M.pastoral635 ∧
    M.typo635.fulfillmentCccIds = [632, 633, 634, 636, 637] ∧
    M.deadHearSonVoiceAndLive ∧
    M.deathAndDevilConqueredHeb2_14 ∧
    M.holySaturdayHomilyAwakensAdamAndEve
  /--
  @provenance ccc_id=638 span=0..545 register=R1_ONTOLOGY
  @provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY
  -/
  apostolicKerygmaAndEyewitnesses :
    M.crowningTruthPreachedWithCross ∧
    M.historicalEventWithVerifiedManifestations ∧
    M.earlyCorinthianTraditionReceivedAndDelivered ∧
    M.emptyTombEssentialSignNotSoleDirectProof ∧
    M.linenClothsDisclosedNonHumanAbsence ∧
    M.womenFirstMessengersAndPeterConfirmsBrethren ∧
    (∃ w p : M.WitnessPerson,
      M.witnessRoleOf w = .maryMagdaleneAndHolyWomen ∧
      M.witnessRoleOf p = .simonPeter ∧
      w ≠ p) ∧
    (∀ r : ResurrectionWitnessRole, ∃ x : M.WitnessPerson, M.witnessRoleOf x = r) ∧
    M.apostlesFoundationStonesAndConcreteWitnesses ∧
    M.overFiveHundredJamesAndAllApostlesWitnessed ∧
    M.ecclesial.isCanonical = true ∧
    M.ecclesial.foundation.builtOnTwelveApostles = true ∧
    M.ecclesial.foundation.petrinePrimacyAndSuccession = true
  /--
  @provenance ccc_id=643 span=0..927 register=R1_ONTOLOGY
  @provenance ccc_id=647 span=0..860 register=R1_ONTOLOGY
  -/
  antiSubjectivismAndGlorifiedState :
    M.disciplesDemoralizedAndInitiallyDisbelieved ∧
    M.elevenRebukedForUnbeliefHardnessOfHeart ∧
    (∃ d : M.WitnessPerson,
      M.initiallyDoubted d ∧ M.cameToFaithByEncounterAndGrace d) ∧
    M.ghostFearAndDoubtRefuteCredulityProjection ∧
    M.faithProducedByGraceFromDirectEncounter ∧
    M.easterFaithGrace.actualGrace = true ∧
    M.easterFaithGrace.gratuitouslyGiven = true ∧
    M.touchAndMealsVerifySameCrucifiedWoundedBody ∧
    M.gloriousBodyUnboundBySpaceAndTime ∧
    M.christology.humanSpec.trueCorporealFlesh = true ∧
    M.distinctFromLazarusMortalResuscitation ∧
    M.bodyEnteredSpiritFilledHeavenlyLife ∧
    M.mortalResuscitationMode ≠ M.gloriousRisenMode ∧
    M.bodyModeKindOf M.mortalResuscitationMode = .preEasterMortalResuscitation ∧
    M.bodyModeKindOf M.gloriousRisenMode = .christGlorifiedResurrectionBeyondSpaceTime ∧
    M.analogical.isCreator M.divineSubject ∧
    M.analogical.isCreature M.creatureSubject ∧
    M.analogical.analogicallyGood M.divineSubject ∧
    M.unobservedTransitionTranscendsHistory ∧
    M.manifestedOnlyToChosenWitnessesNotWorld
  /--
  @provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
  @provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
  -/
  trinitarianReunionAndPaschalEfficacy :
    M.christology.isCanonical = true ∧
    M.trinitarianActionFatherRaisesSonBySpirit ∧
    M.sonHumanityIntroducedIntoTrinity ∧
    M.christology.trinity.actsAdExtra M.christology.trinity.father M.resurrectionOp ∧
    M.christology.trinity.actsAdExtra M.christology.trinity.son M.resurrectionOp ∧
    M.christology.trinity.actsAdExtra M.christology.trinity.holySpirit M.resurrectionOp ∧
    M.christology.trinity.personalPropriety M.christology.trinity.father = .paternity ∧
    M.christology.trinity.personalPropriety M.christology.trinity.son = .filiation ∧
    M.christology.trinity.personalPropriety M.christology.trinity.holySpirit = .passiveSpiration ∧
    M.sonEffectsOwnResurrectionByDivinePower ∧
    M.christology.divineSpec.isCanonical = true ∧
    M.christology.trinity.ousiaOf M.christology.trinity.son = M.christology.trinity.godOusia ∧
    M.divinePersonReunitesSeparatedSoulAndBody ∧
    M.christology.natureOwner M.christology.divineNature = M.christology.trinity.son ∧
    M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
    M.christology.humanSpec.composition.bodyReunitedAtResurrection = true ∧
    M.confirmsAllWorksTeachingsAndTranscendingTruths ∧
    M.fulfillsOldTestamentAndJesusPredictions ∧
    M.confirmsDivinityIAmAndCompletesIncarnation ∧
    M.paschalTwofoldSinLiberationAndNewLife ∧
    M.justificationReinstatesGraceAndFilialAdoption ∧
    M.brethrenByGraceSharingOnlySonsLife ∧
    M.paschalNewLife.isActive = true ∧
    M.paschalNewLife.adoptedFilialStatus = true ∧
    M.paschalNewLife.grace.sanctifyingGrace = true ∧
    M.paschalNewLife.grace.gratuitouslyGiven = true ∧
    M.believerCooperation.isAuthenticMerit = true ∧
    (∀ p : PaschalBenefitPhase, M.benefitPhasesOrdered p) ∧
    M.firstfruitsPrincipleOfFutureResurrection ∧
    M.dwellsInHeartsMovingBelieversToLiveForHim ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.soulReunitedWithOwnBody = true

/-! ### Locked *In Brief* Target Predicates (`B20: 636..637` & `B21: 656..658`) -/

/-- @provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY -/
def InBrief636 (M : CanonicalDescentAndResurrectionModel) : Prop :=
  M.christology.humanSpec.composition.hasMaterialBody = true ∧
  M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
  M.realDeathAndSoulSojournAmongDead ∧
  M.deathAndDevilConqueredHeb2_14 ∧
  M.apostlesCreedDescentConfessesRealDeathAndConquestForUs

/-- @provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY -/
def InBrief637 (M : CanonicalDescentAndResurrectionModel) : Prop :=
  M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
  M.soulJoinedDeadYetDescendedAsSavior ∧
  M.deliveredByChristDescent .sheolAbrahamBosomJust ∧
  M.humanSoulUnitedToDivinePersonInDescent ∧
  M.openedHeavensGatesForPriorJust

/-- @provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY -/
def InBrief656 (M : CanonicalDescentAndResurrectionModel) : Prop :=
  M.historicalEventWithVerifiedManifestations ∧
  M.earlyCorinthianTraditionReceivedAndDelivered ∧
  (∀ r : ResurrectionWitnessRole, ∃ x : M.WitnessPerson, M.witnessRoleOf x = r) ∧
  M.faithProducedByGraceFromDirectEncounter ∧
  M.unobservedTransitionTranscendsHistory ∧
  M.sonHumanityIntroducedIntoTrinity ∧
  M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
  M.christology.trinity.actsAdExtra M.christology.trinity.father M.resurrectionOp

/-- @provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY -/
def InBrief657 (M : CanonicalDescentAndResurrectionModel) : Prop :=
  M.emptyTombEssentialSignNotSoleDirectProof ∧
  M.linenClothsDisclosedNonHumanAbsence ∧
  M.emptyTombSignifiesInItselfCorruptionEscape ∧
  M.emptyTombPreparedDisciplesEncounter

/-- @provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY -/
def InBrief658 (M : CanonicalDescentAndResurrectionModel) : Prop :=
  M.justificationReinstatesGraceAndFilialAdoption ∧
  M.paschalNewLife.isActive = true ∧
  M.firstfruitsPrincipleOfFutureResurrection ∧
  M.eschatology.bodilyResurrectionAllDead = true ∧
  M.eschatology.soulReunitedWithOwnBody = true ∧
  M.col118Rom811SoulNowBodyLaterPartition

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Locked *In Brief* summary bundle across `inBriefBlock_20` (`636..637`) and `inBriefBlock_21` (`656..658`).
-/
structure DescentAndResurrectionInBriefPredicates
    (M : CanonicalDescentAndResurrectionModel) : Prop where
  ib636 : InBrief636 M
  ib637 : InBrief637 M
  ib656 : InBrief656 M
  ib657 : InBrief657 M
  ib658 : InBrief658 M

/-! ## Section 3: Guardrail Theorems (Hypostatic Continuity, Trinitarian Operation, Anti-Subjectivism, Anti-Universalism) -/

/--
@provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=650 span=0..429 register=R1_ONTOLOGY
Descent, Sheol-vs-Gehenna distinction, and pastoral soundness theorem (`CCC 632..633, 635, 650`):
1. The Son's single divine Person retains both human body and immortal rational soul
   across death and reunites them in resurrection;
2. *Sheol*'s Abraham's bosom differs essentially from both *Sheol* of the wicked and
   eternal *Gehenna*, blocking mechanical universalism;
3. `CCC 635` `R4_PASTORAL` anchor verifies ID, register, span bounds, and open disposition.
-/
theorem adjudicated_descent_hypostatic_and_sheol_distinction
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    (M.christology.divineNature ≠ M.christology.humanNature ∧
     M.christology.natureOwner M.christology.humanNature = M.christology.trinity.son ∧
     M.christology.humanSpec.composition.bodyReunitedAtResurrection = true ∧
     M.christology.humanSpec.composition.soulIsImmortal = true) ∧
    (M.deliveredByChristDescent .sheolAbrahamBosomJust ∧
     ¬ M.deliveredByChristDescent .sheolUnjust ∧
     ¬ M.deliveredByChristDescent .gehennaDamnation ∧
     M.justLimboFathersState ≠ M.damnationHellState ∧
     M.abodeKindOf M.justLimboFathersState ≠ M.abodeKindOf M.damnationHellState ∧
     M.eschatology.hellIsRealPossibleState = true ∧
     M.eschatology.mechanicalUniversalismRejected = true) ∧
    (M.pastoral635.node.cccId = 635 ∧
     M.pastoral635.span.spanEnd ≤ M.pastoral635.node.charLength ∧
     M.liturgical635.disposesToOpenReception = true) := by
  have hhyp := hypostaticUnion_distinct_natures_one_person M.christology
  have hsh := hBody.sheolLiberationAndHellNonAbolition
  have hpa := hBody.pastoralAnchor635Intact
  have hkind : M.abodeKindOf M.justLimboFathersState ≠ M.abodeKindOf M.damnationHellState := by
    rw [hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1]
    intro h; cases h
  exact
    ⟨⟨hhyp.1, hhyp.2.2, hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hBody.realDeathAndSoulSojourn.2.2.2.2.2.2⟩,
     ⟨hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2.2.1, hkind,
      hsh.2.2.2.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.2.2.2⟩,
     ⟨hpa.1, hpa.2.2.2.1, hpa.2.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=641 span=0..602 register=R1_ONTOLOGY
@provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY
@provenance ccc_id=643 span=0..927 register=R1_ONTOLOGY
@provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
Trinitarian inseparability, apostolic eyewitness verification, analogical glorification,
and ecclesial *subsistit in* theorem (`CCC 641..648`): blocks modalistic collapse, blocks
univocal finitude transfer, blocks subjective-exaltation hypotheses via initial disbelief
and distinct eyewitnesses, and preserves apostolic Petrine Church unity.
-/
theorem adjudicated_resurrection_trinitarian_and_anti_subjectivism
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    (M.christology.trinity.father ≠ M.christology.trinity.son ∧
     M.christology.trinity.son ≠ M.christology.trinity.holySpirit ∧
     M.christology.trinity.father ≠ M.christology.trinity.holySpirit ∧
     M.christology.trinity.ousiaOf M.christology.trinity.father =
       M.christology.trinity.ousiaOf M.christology.trinity.son ∧
     M.christology.trinity.actsAdExtra M.christology.trinity.father M.resurrectionOp ∧
     M.christology.trinity.actsAdExtra M.christology.trinity.son M.resurrectionOp ∧
     M.christology.trinity.actsAdExtra M.christology.trinity.holySpirit M.resurrectionOp) ∧
    ((∃ w1 w2 : M.WitnessPerson, w1 ≠ w2) ∧
     (∃ d : M.WitnessPerson, M.initiallyDoubted d ∧ M.cameToFaithByEncounterAndGrace d) ∧
     M.divineSubject ≠ M.creatureSubject ∧
     ¬ (∀ x : M.analogical.Entity,
         M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∧
     M.mortalResuscitationMode ≠ M.gloriousRisenMode ∧
     M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity ∧
     M.ecclesial.foundation.builtOnTwelveApostles = true ∧
     M.ecclesial.foundation.petrinePrimacyAndSuccession = true) := by
  have htr := ousia_identity_does_not_collapse_hypostases M.christology.trinity
  have htri := hBody.trinitarianReunionAndPaschalEfficacy
  have hap := hBody.apostolicKerygmaAndEyewitnesses
  have han := hBody.antiSubjectivismAndGlorifiedState
  have hsep := analogical_separates_creator_and_creature M.analogical
    han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hblk := analogical_blocks_univocal_leak M.analogical
    han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hecc := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  rcases hap.2.2.2.2.2.2.1 with ⟨w, p, _, _, hwp⟩
  exact
    ⟨⟨htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2, htr.1,
      htri.2.2.2.1, htri.2.2.2.2.1, htri.2.2.2.2.2.1⟩,
     ⟨⟨w, p, hwp⟩, han.2.2.1, hsep, hblk,
      han.2.2.2.2.2.2.2.2.2.2.2.2.1, hecc.2.2.2,
      hap.2.2.2.2.2.2.2.2.2.2.2.1, hap.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/--
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
Paschal grace adoption, authentic merit cooperation, and eschatological bodily
resurrection theorem (`CCC 654..655`).
-/
theorem adjudicated_paschal_grace_and_general_resurrection
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    M.paschalNewLife.isActive = true ∧
    M.paschalNewLife.adoptedFilialStatus = true ∧
    M.believerCooperation.grace.gratuitouslyGiven = true ∧
    M.believerCooperation.freedom.freeConsent = true ∧
    M.eschatology.particularTiming ≠ M.eschatology.generalTiming ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.soulReunitedWithOwnBody = true ∧
    M.eschatology.godPredestinesNoneToHell = true ∧
    ¬ (∀ diesInGrace fullyPurified : Bool,
        (particularOutcomeOf diesInGrace fullyPurified).eventualFinalState =
          .eternalBeatitudeHeaven) := by
  have hesch := eschatology_blocks_resurrection_denial_and_mechanical_universalism
    M.eschatology hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.2.2.2.1
  have hpart := particular_vs_final_judgment_distinct
    M.eschatology hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.2.2.2.1
  have htr := hBody.trinitarianReunionAndPaschalEfficacy
  have hmer := authentic_merit_requires_grace_and_freedom M.believerCooperation
    htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmer.1, hmer.2, hpart.1, hesch.2.1, hesch.2.2.1, hesch.2.2.2.2, hesch.2.2.2.1⟩

/-! ## Section 4: Direct Entailment (`656`), Direct Cores, & Audited *In Brief* Proofs (`IP-1420 .. IP-1425`) -/

/--
@provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 636`: real human death (`632`) and conquest over death
and the devil (`635`).
-/
theorem body_directly_entails_inBrief636_core
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    M.christology.humanSpec.composition.hasMaterialBody = true ∧
    M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    M.realDeathAndSoulSojournAmongDead ∧
    M.deathAndDevilConqueredHeb2_14 :=
  ⟨hBody.realDeathAndSoulSojourn.2.2.2.2.1,
   hBody.realDeathAndSoulSojourn.2.2.2.2.2.1,
   hBody.realDeathAndSoulSojourn.1,
   hBody.pastoralAnchor635Intact.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
Entailment of `InBrief636` explicitly isolating `IP-1420` (`IP1420_ApostlesCreedDescentVictoryFormulaBridge`).
-/
theorem body_entails_inBrief636
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1420 : IP1420_ApostlesCreedDescentVictoryFormulaBridge
      M.christology M.pastoral635
      M.paschalUnityOfDescentAndThirdDayRising
      M.realDeathAndSoulSojournAmongDead
      M.deathAndDevilConqueredHeb2_14
      M.apostlesCreedDescentConfessesRealDeathAndConquestForUs) :
    InBrief636 M :=
  have hc := body_directly_entails_inBrief636_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
   hip1420.creedAndPastoralVictoryToInBrief636
     hc.1 hc.2.1 hBody.pastoralAnchor635Intact.1
     hBody.descentArticleAndPaschalUnity.1 hc.2.2.1 hc.2.2.2⟩

/--
@provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 637`: Christ's human soul descended among the dead (`632`)
and delivered the righteous in Abraham's bosom (`633`).
-/
theorem body_directly_entails_inBrief637_core
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    M.christology.humanSpec.composition.hasSpiritualSoul = true ∧
    M.soulJoinedDeadYetDescendedAsSavior ∧
    M.deliveredByChristDescent .sheolAbrahamBosomJust :=
  ⟨hBody.realDeathAndSoulSojourn.2.2.2.2.2.1,
   hBody.realDeathAndSoulSojourn.2.1,
   hBody.sheolLiberationAndHellNonAbolition.2.2.1⟩

/--
@provenance ccc_id=632 span=0..461 register=R1_ONTOLOGY
@provenance ccc_id=633 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=650 span=0..429 register=R1_ONTOLOGY
Entailment of `InBrief637` explicitly isolating `IP-1421` (`IP1421_SoulUnitedToDivinePersonInDescentBridge`)
and `IP-1422` (`IP1422_SheolDeliveranceToHeavenGatesBridge`).
-/
theorem body_entails_inBrief637
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1421 : IP1421_SoulUnitedToDivinePersonInDescentBridge
      M.christology M.soulJoinedDeadYetDescendedAsSavior
      M.divinePersonReunitesSeparatedSoulAndBody
      M.humanSoulUnitedToDivinePersonInDescent)
    (hip1422 : IP1422_SheolDeliveranceToHeavenGatesBridge
      M.eschatology M.sheolDeprivedOfVisionBeforeRedeemer
      (M.deliveredByChristDescent .sheolAbrahamBosomJust)
      M.openedHeavensGatesForPriorJust) :
    InBrief637 M := by
  have hc := body_directly_entails_inBrief637_core M hBody
  have htri := hBody.trinitarianReunionAndPaschalEfficacy
  have hcan := htri.1
  simp only [HypostaticUnion.isCanonical, Bool.and_eq_true] at hcan
  exact
    ⟨hc.1, hc.2.1, hc.2.2,
     hip1421.tombHypostaticContinuityToDescent
       htri.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
       hcan.1.1.1.1.2
       hcan.1.1.1.2
       hc.2.1
       htri.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hip1422.abrahamsBosomReleaseToHeavenGates
       hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.2.2.2.1
       hBody.sheolLiberationAndHellNonAbolition.1
       hc.2.2⟩

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
Master *In Brief* entailment for `inBriefBlock_20` (`B20`: `CCC 636..637`).
-/
theorem body_entails_descent_B20
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1420 : IP1420_ApostlesCreedDescentVictoryFormulaBridge
      M.christology M.pastoral635
      M.paschalUnityOfDescentAndThirdDayRising
      M.realDeathAndSoulSojournAmongDead
      M.deathAndDevilConqueredHeb2_14
      M.apostlesCreedDescentConfessesRealDeathAndConquestForUs)
    (hip1421 : IP1421_SoulUnitedToDivinePersonInDescentBridge
      M.christology M.soulJoinedDeadYetDescendedAsSavior
      M.divinePersonReunitesSeparatedSoulAndBody
      M.humanSoulUnitedToDivinePersonInDescent)
    (hip1422 : IP1422_SheolDeliveranceToHeavenGatesBridge
      M.eschatology M.sheolDeprivedOfVisionBeforeRedeemer
      (M.deliveredByChristDescent .sheolAbrahamBosomJust)
      M.openedHeavensGatesForPriorJust) :
    InBrief636 M ∧ InBrief637 M :=
  ⟨body_entails_inBrief636 M hBody hip1420,
   body_entails_inBrief637 M hBody hip1421 hip1422⟩

/--
@provenance ccc_id=639 span=0..624 register=R1_ONTOLOGY
@provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY
@provenance ccc_id=644 span=0..637 register=R1_ONTOLOGY
@provenance ccc_id=647 span=0..860 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
Pure zero-bridge deductive entailment of `InBrief656` directly from `CCC 639, 642, 644, 647..648`
(`100%` aligned across Track A and Track B).
-/
theorem body_directly_entails_inBrief656
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    InBrief656 M :=
  have hap := hBody.apostolicKerygmaAndEyewitnesses
  have han := hBody.antiSubjectivismAndGlorifiedState
  have htr := hBody.trinitarianReunionAndPaschalEfficacy
  ⟨hap.2.1, hap.2.2.1, hap.2.2.2.2.2.2.2.1,
   han.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   htr.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htr.2.2.2.1⟩

/--
@provenance ccc_id=640 span=0..890 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 657`: the empty tomb and linen cloths as essential
sign of non-human absence (`640`).
-/
theorem body_directly_entails_inBrief657_core
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    M.emptyTombEssentialSignNotSoleDirectProof ∧ M.linenClothsDisclosedNonHumanAbsence :=
  ⟨hBody.apostolicKerygmaAndEyewitnesses.2.2.2.1,
   hBody.apostolicKerygmaAndEyewitnesses.2.2.2.2.1⟩

/--
@provenance ccc_id=640 span=0..890 register=R1_ONTOLOGY
@provenance ccc_id=641 span=0..602 register=R1_ONTOLOGY
@provenance ccc_id=644 span=0..637 register=R1_ONTOLOGY
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
Entailment of `InBrief657` explicitly isolating `IP-1423` (`IP1423_EmptyTombIncorruptionSignBridge`)
and `IP-1424` (`IP1424_EmptyTombPreparesEncounterBridge`).
-/
theorem body_entails_inBrief657
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1423 : IP1423_EmptyTombIncorruptionSignBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.linenClothsDisclosedNonHumanAbsence
      M.trinitarianActionFatherRaisesSonBySpirit
      M.emptyTombSignifiesInItselfCorruptionEscape)
    (hip1424 : IP1424_EmptyTombPreparesEncounterBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.womenFirstMessengersAndPeterConfirmsBrethren
      M.faithProducedByGraceFromDirectEncounter
      M.emptyTombPreparedDisciplesEncounter) :
    InBrief657 M :=
  have hc := body_directly_entails_inBrief657_core M hBody
  ⟨hc.1, hc.2,
   hip1423.essentialSignToIncorruptionEscape hc.1 hc.2
     hBody.trinitarianReunionAndPaschalEfficacy.2.1,
   hip1424.tombDiscoveryToEncounterPreparation hc.1
     hBody.apostolicKerygmaAndEyewitnesses.2.2.2.2.2.1
     hBody.antiSubjectivismAndGlorifiedState.2.2.2.2.1⟩

/--
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Direct zero-bridge core of `CCC 658`: present justification/filial grace (`654`) and
Christ as firstfruits of general bodily resurrection (`655`).
-/
theorem body_directly_entails_inBrief658_core
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    M.justificationReinstatesGraceAndFilialAdoption ∧
    M.paschalNewLife.isActive = true ∧
    M.firstfruitsPrincipleOfFutureResurrection ∧
    M.eschatology.bodilyResurrectionAllDead = true ∧
    M.eschatology.soulReunitedWithOwnBody = true :=
  have htr := hBody.trinitarianReunionAndPaschalEfficacy
  ⟨htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Entailment of `InBrief658` explicitly isolating `IP-1425` (`IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge`).
-/
theorem body_entails_inBrief658
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1425 : IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge
      M.paschalNewLife M.eschatology
      M.justificationReinstatesGraceAndFilialAdoption
      M.firstfruitsPrincipleOfFutureResurrection
      M.col118Rom811SoulNowBodyLaterPartition) :
    InBrief658 M :=
  have hc := body_directly_entails_inBrief658_core M hBody
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
   hip1425.graceAndFirstfruitsToSoulBodyPartition
     hc.2.1 hc.2.2.2.1 hc.2.2.2.2 hc.1 hc.2.2.1⟩

/--
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Master *In Brief* entailment for `inBriefBlock_21` (`B21`: `CCC 656..658`).
-/
theorem body_entails_resurrection_B21
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1423 : IP1423_EmptyTombIncorruptionSignBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.linenClothsDisclosedNonHumanAbsence
      M.trinitarianActionFatherRaisesSonBySpirit
      M.emptyTombSignifiesInItselfCorruptionEscape)
    (hip1424 : IP1424_EmptyTombPreparesEncounterBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.womenFirstMessengersAndPeterConfirmsBrethren
      M.faithProducedByGraceFromDirectEncounter
      M.emptyTombPreparedDisciplesEncounter)
    (hip1425 : IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge
      M.paschalNewLife M.eschatology
      M.justificationReinstatesGraceAndFilialAdoption
      M.firstfruitsPrincipleOfFutureResurrection
      M.col118Rom811SoulNowBodyLaterPartition) :
    InBrief656 M ∧ InBrief657 M ∧ InBrief658 M :=
  ⟨body_directly_entails_inBrief656 M hBody,
   body_entails_inBrief657 M hBody hip1423 hip1424,
   body_entails_inBrief658 M hBody hip1425⟩

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Master *In Brief* entailment deriving `DescentAndResurrectionInBriefPredicates M` (`B20` & `B21`)
from `CanonicalDescentAndResurrectionBody M` plus `IP-1420 .. IP-1425`.
-/
theorem body_entails_descentAndResurrection_inBrief
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1420 : IP1420_ApostlesCreedDescentVictoryFormulaBridge
      M.christology M.pastoral635
      M.paschalUnityOfDescentAndThirdDayRising
      M.realDeathAndSoulSojournAmongDead
      M.deathAndDevilConqueredHeb2_14
      M.apostlesCreedDescentConfessesRealDeathAndConquestForUs)
    (hip1421 : IP1421_SoulUnitedToDivinePersonInDescentBridge
      M.christology M.soulJoinedDeadYetDescendedAsSavior
      M.divinePersonReunitesSeparatedSoulAndBody
      M.humanSoulUnitedToDivinePersonInDescent)
    (hip1422 : IP1422_SheolDeliveranceToHeavenGatesBridge
      M.eschatology M.sheolDeprivedOfVisionBeforeRedeemer
      (M.deliveredByChristDescent .sheolAbrahamBosomJust)
      M.openedHeavensGatesForPriorJust)
    (hip1423 : IP1423_EmptyTombIncorruptionSignBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.linenClothsDisclosedNonHumanAbsence
      M.trinitarianActionFatherRaisesSonBySpirit
      M.emptyTombSignifiesInItselfCorruptionEscape)
    (hip1424 : IP1424_EmptyTombPreparesEncounterBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.womenFirstMessengersAndPeterConfirmsBrethren
      M.faithProducedByGraceFromDirectEncounter
      M.emptyTombPreparedDisciplesEncounter)
    (hip1425 : IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge
      M.paschalNewLife M.eschatology
      M.justificationReinstatesGraceAndFilialAdoption
      M.firstfruitsPrincipleOfFutureResurrection
      M.col118Rom811SoulNowBodyLaterPartition) :
    DescentAndResurrectionInBriefPredicates M :=
  { ib636 := body_entails_inBrief636 M hBody hip1420
    ib637 := body_entails_inBrief637 M hBody hip1421 hip1422
    ib656 := body_directly_entails_inBrief656 M hBody
    ib657 := body_entails_inBrief657 M hBody hip1423 hip1424
    ib658 := body_entails_inBrief658 M hBody hip1425 }

/-! ## Section 5: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
Project `(M, hBody)` into `BlindA.Pillar1.DescentAndResurrection.DescentAndResurrectionBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    DescentAndResurrectionBodyDoctrine where
  christology := M.christology
  eschatology := M.eschatology
  pastoral :=
    { lpa635 := M.liturgical635
      typo635 := M.typo635
      deathAndDevilPowerConqueredHeb2_14 := true
      holySaturdayHomilyAwakensCaptiveAdamAndEve := true
      anchorIdsMatch :=
        ⟨by rw [hBody.pastoralAnchor635Intact.2.2.2.2.1]; exact hBody.pastoralAnchor635Intact.1,
         by rw [hBody.pastoralAnchor635Intact.2.2.2.2.2.2.1]; exact hBody.pastoralAnchor635Intact.1⟩
      dispositionOpen := hBody.pastoralAnchor635Intact.2.2.2.2.2.1 }
  descent :=
    { deliveredByChristDescent := fun g =>
        match g with
        | .righteousInAbrahamsBosom => M.deliveredByChristDescent .sheolAbrahamBosomJust
        | .damnedInEternalExclusion => M.deliveredByChristDescent .gehennaDamnation
      canonicalEschatology := hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.2.2.2.1
      paschalUnityOfDescentAndThirdDayRising := true
      realDeathAndSoulSojournPreachingToDead :=
        ⟨hBody.realDeathAndSoulSojourn.2.2.2.2.1,
         hBody.realDeathAndSoulSojourn.2.2.2.2.2.1,
         hBody.realDeathAndSoulSojourn.2.2.2.2.2.2⟩
      sheolDeprivedOfVisionFreesJustNotDamned :=
        ⟨hBody.sheolLiberationAndHellNonAbolition.2.2.1,
         hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.1,
         hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.2.2.2.2.1,
         hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.2.2.2.2.2⟩
      gospelToDeadFulfillsUniversalMessianicRedemption := true }
  historical :=
    { WitnessPerson := M.WitnessPerson
      witnessRoleOf := M.witnessRoleOf
      initiallyDoubted := M.initiallyDoubted
      cameToFaithByEncounterAndGrace := M.cameToFaithByEncounterAndGrace
      crowningTruthPreachedWithCross := true
      earlyCorinthianTraditionHistoricallyVerified := true
      emptyTombAndClothsEssentialSignNotSoleProof := true
      womenFirstMessengersAndPeterConfirmsBrethren :=
        hBody.apostolicKerygmaAndEyewitnesses.2.2.2.2.2.2.1
      concreteApostolicAndFiveHundredEyewitnesses :=
        hBody.apostolicKerygmaAndEyewitnesses.2.2.2.2.2.2.2.1
      disciplesDemoralizedAndInitiallyDisbelieved :=
        hBody.antiSubjectivismAndGlorifiedState.2.2.1
      faithProducedByGraceEncounterNotApostolicCredulity := true
      sameCrucifiedWoundedBodyWithGloriousFreedom :=
        ⟨hBody.antiSubjectivismAndGlorifiedState.2.2.2.2.2.2.2.2.2.1,
         hBody.realDeathAndSoulSojourn.2.2.2.2.1⟩
      distinctFromLazarusMortalResuscitation := by intro h; cases h
      unobservedTransitionTranscendsHistory := true }
  trinitarianPaschal :=
    { resurrectionOp := M.resurrectionOp
      newLifeInGrace := M.paschalNewLife
      canonicalUnion := hBody.trinitarianReunionAndPaschalEfficacy.1
      triuneInseparableActionWithPersonalProprieties :=
        ⟨hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.1⟩
      sonEffectsOwnResurrectionByDivinePower :=
        ⟨hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.1⟩
      divinePersonReunitesSeparatedSoulAndBody :=
        ⟨hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      confirmsAllChristWorksTeachingsAndReasonTranscendingTruths := true
      fulfillsOldTestamentAndJesusPredictions := true
      confirmsDivinityAndCompletesIncarnation := true
      twofoldPaschalGraceJustificationAndFilialAdoption :=
        ⟨hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      firstfruitsPrincipleOfBelieversFutureResurrection :=
        ⟨hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hBody.trinitarianReunionAndPaschalEfficacy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  apostlesCreedExpressionDescentConqueredDeathFormula :=
    M.apostlesCreedDescentConfessesRealDeathAndConquestForUs
  soulUnitedToDivinePersonOpenedHeavenGates :=
    M.humanSoulUnitedToDivinePersonInDescent ∧ M.openedHeavensGatesForPriorJust
  emptyTombSignifiesInItselfEscapeFromCorruptionAndPreparesEncounter :=
    M.emptyTombSignifiesInItselfCorruptionEscape ∧ M.emptyTombPreparedDisciplesEncounter
  col118FirstbornAndRom811SoulBodyResurrectionPartition :=
    M.col118Rom811SoulNowBodyLaterPartition
  bodyCoreFlagsHold :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
Lift `BlindA.Pillar1.DescentAndResurrection.DescentAndResurrectionBodyDoctrine` into
`CanonicalDescentAndResurrectionModel` paired with Track B's Kernel enrichment carriers
(`AnalogicalPredicationSystem`, `EcclesialCommunion`, `GraceGift`, `GraceFreeWillCooperation`).
-/
def blindAToCanonical
    (A : DescentAndResurrectionBodyDoctrine)
    (analogical : AnalogicalPredicationSystem)
    (creatorProfile : CreatorDomain)
    (creatureProfile : CreatureDomain)
    (divineSubject creatureSubject : analogical.Entity)
    (ecclesial : EcclesialCommunion)
    (easterFaithGrace : GraceGift)
    (believerCooperation : GraceFreeWillCooperation) :
    CanonicalDescentAndResurrectionModel where
  christology := A.christology
  analogical := analogical
  creatorProfile := creatorProfile
  creatureProfile := creatureProfile
  divineSubject := divineSubject
  creatureSubject := creatureSubject
  ecclesial := ecclesial
  eschatology := A.eschatology
  easterFaithGrace := easterFaithGrace
  paschalNewLife := A.trinitarianPaschal.newLifeInGrace
  believerCooperation := believerCooperation
  resurrectionOp := A.trinitarianPaschal.resurrectionOp
  WitnessPerson := A.historical.WitnessPerson
  witnessRoleOf := A.historical.witnessRoleOf
  initiallyDoubted := A.historical.initiallyDoubted
  cameToFaithByEncounterAndGrace := A.historical.cameToFaithByEncounterAndGrace
  AbodeStateCarrier := CanonicalAbodeKind
  justLimboFathersState := .sheolAbrahamBosomJust
  damnationHellState := .gehennaDamnation
  abodeKindOf := id
  BodyModeCarrier := RaisingModeKind
  mortalResuscitationMode := .preEasterMortalResuscitation
  gloriousRisenMode := .christGlorifiedResurrectionBeyondSpaceTime
  bodyModeKindOf := id
  pastoral635 := A.pastoral.lpa635.anchor
  liturgical635 := A.pastoral.lpa635
  typo635 := A.pastoral.typo635
  deadHearSonVoiceAndLive := A.pastoral.holySaturdayHomilyAwakensCaptiveAdamAndEve = true
  deathAndDevilConqueredHeb2_14 := A.pastoral.deathAndDevilPowerConqueredHeb2_14 = true
  holySaturdayHomilyAwakensAdamAndEve := A.pastoral.holySaturdayHomilyAwakensCaptiveAdamAndEve = true
  paschalUnityOfDescentAndThirdDayRising := A.descent.paschalUnityOfDescentAndThirdDayRising = true
  lifeSprangFromDepthsOfDeath := A.descent.paschalUnityOfDescentAndThirdDayRising = true
  realDeathAndSoulSojournAmongDead := A.christology.humanSpec.composition.hasMaterialBody = true
  soulJoinedDeadYetDescendedAsSavior := A.christology.humanSpec.composition.hasSpiritualSoul = true
  proclaimedGoodNewsToImprisonedSpirits := A.christology.humanSpec.composition.hasSpiritualSoul = true
  sheolDeprivedOfVisionBeforeRedeemer := A.descent.deliveredByChristDescent .righteousInAbrahamsBosom
  abodeKindsDifferentiated := fun _ => A.descent.deliveredByChristDescent .righteousInAbrahamsBosom
  deliveredByChristDescent := fun k =>
    match k with
    | .sheolAbrahamBosomJust => A.descent.deliveredByChristDescent .righteousInAbrahamsBosom
    | .sheolUnjust => A.descent.deliveredByChristDescent .damnedInEternalExclusion
    | .gehennaDamnation => A.descent.deliveredByChristDescent .damnedInEternalExclusion
  didNotDeliverDamnedNorDestroyHell := ¬ A.descent.deliveredByChristDescent .damnedInEternalExclusion
  gospelToDeadFulfillsMessianicRedemption := A.descent.gospelToDeadFulfillsUniversalMessianicRedemption = true
  redemptionExtendedAcrossAllTimesAndPlaces := A.descent.gospelToDeadFulfillsUniversalMessianicRedemption = true
  crowningTruthPreachedWithCross := A.historical.crowningTruthPreachedWithCross = true
  historicalEventWithVerifiedManifestations := A.historical.earlyCorinthianTraditionHistoricallyVerified = true
  earlyCorinthianTraditionReceivedAndDelivered := A.historical.earlyCorinthianTraditionHistoricallyVerified = true
  emptyTombEssentialSignNotSoleDirectProof := A.historical.emptyTombAndClothsEssentialSignNotSoleProof = true
  linenClothsDisclosedNonHumanAbsence := A.historical.emptyTombAndClothsEssentialSignNotSoleProof = true
  womenFirstMessengersAndPeterConfirmsBrethren :=
    ∃ w p : A.historical.WitnessPerson,
      A.historical.witnessRoleOf w = .maryMagdaleneAndHolyWomen ∧
      A.historical.witnessRoleOf p = .simonPeter ∧
      w ≠ p
  apostlesFoundationStonesAndConcreteWitnesses :=
    ∀ r : ResurrectionWitnessRole, ∃ x : A.historical.WitnessPerson, A.historical.witnessRoleOf x = r
  overFiveHundredJamesAndAllApostlesWitnessed :=
    ∀ r : ResurrectionWitnessRole, ∃ x : A.historical.WitnessPerson, A.historical.witnessRoleOf x = r
  disciplesDemoralizedAndInitiallyDisbelieved :=
    ∃ d : A.historical.WitnessPerson,
      A.historical.initiallyDoubted d ∧ A.historical.cameToFaithByEncounterAndGrace d
  elevenRebukedForUnbeliefHardnessOfHeart :=
    ∃ d : A.historical.WitnessPerson,
      A.historical.initiallyDoubted d ∧ A.historical.cameToFaithByEncounterAndGrace d
  ghostFearAndDoubtRefuteCredulityProjection :=
    A.historical.faithProducedByGraceEncounterNotApostolicCredulity = true
  faithProducedByGraceFromDirectEncounter :=
    A.historical.faithProducedByGraceEncounterNotApostolicCredulity = true
  touchAndMealsVerifySameCrucifiedWoundedBody := A.christology.humanSpec.trueCorporealFlesh = true
  gloriousBodyUnboundBySpaceAndTime := A.historical.unobservedTransitionTranscendsHistory = true
  distinctFromLazarusMortalResuscitation :=
    RaisingModeKind.preEasterMortalResuscitation ≠
      RaisingModeKind.christGlorifiedResurrectionBeyondSpaceTime
  bodyEnteredSpiritFilledHeavenlyLife := A.historical.unobservedTransitionTranscendsHistory = true
  unobservedTransitionTranscendsHistory := A.historical.unobservedTransitionTranscendsHistory = true
  manifestedOnlyToChosenWitnessesNotWorld := A.historical.unobservedTransitionTranscendsHistory = true
  trinitarianActionFatherRaisesSonBySpirit :=
    A.christology.trinity.actsAdExtra A.christology.trinity.father A.trinitarianPaschal.resurrectionOp
  sonHumanityIntroducedIntoTrinity :=
    A.christology.natureOwner A.christology.humanNature = A.christology.trinity.son
  sonEffectsOwnResurrectionByDivinePower := A.christology.divineSpec.isCanonical = true
  divinePersonReunitesSeparatedSoulAndBody := A.christology.humanSpec.composition.bodyReunitedAtResurrection = true
  confirmsAllWorksTeachingsAndTranscendingTruths :=
    A.trinitarianPaschal.confirmsAllChristWorksTeachingsAndReasonTranscendingTruths = true
  fulfillsOldTestamentAndJesusPredictions :=
    A.trinitarianPaschal.fulfillsOldTestamentAndJesusPredictions = true
  confirmsDivinityIAmAndCompletesIncarnation :=
    A.trinitarianPaschal.confirmsDivinityAndCompletesIncarnation = true
  paschalTwofoldSinLiberationAndNewLife := A.trinitarianPaschal.newLifeInGrace.isActive = true
  justificationReinstatesGraceAndFilialAdoption := A.trinitarianPaschal.newLifeInGrace.isActive = true
  brethrenByGraceSharingOnlySonsLife := A.trinitarianPaschal.newLifeInGrace.adoptedFilialStatus = true
  benefitPhasesOrdered := fun _ => A.trinitarianPaschal.newLifeInGrace.isActive = true
  firstfruitsPrincipleOfFutureResurrection := A.eschatology.bodilyResurrectionAllDead = true
  dwellsInHeartsMovingBelieversToLiveForHim := A.eschatology.soulReunitedWithOwnBody = true
  apostlesCreedDescentConfessesRealDeathAndConquestForUs :=
    A.apostlesCreedExpressionDescentConqueredDeathFormula
  humanSoulUnitedToDivinePersonInDescent := A.soulUnitedToDivinePersonOpenedHeavenGates
  openedHeavensGatesForPriorJust := A.soulUnitedToDivinePersonOpenedHeavenGates
  emptyTombSignifiesInItselfCorruptionEscape :=
    A.emptyTombSignifiesInItselfEscapeFromCorruptionAndPreparesEncounter
  emptyTombPreparedDisciplesEncounter :=
    A.emptyTombSignifiesInItselfEscapeFromCorruptionAndPreparesEncounter
  col118Rom811SoulNowBodyLaterPartition :=
    A.col118FirstbornAndRom811SoulBodyResurrectionPartition

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=642 span=0..645 register=R1_ONTOLOGY
@provenance ccc_id=646 span=0..689 register=R1_ONTOLOGY
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
Blind Track A (`DescentAndResurrectionBodyDoctrine`) lifts cleanly into
`CanonicalDescentAndResurrectionBody` when paired with Track B's Kernel enrichments
and audited `635` `TypologicalPrefiguration` / `CompositeHumanNature` coherence.
-/
theorem blindA_withKernelEnrichment_implies_canonicalBody
    (A : DescentAndResurrectionBodyDoctrine)
    (analogical : AnalogicalPredicationSystem)
    (creatorProfile : CreatorDomain)
    (creatureProfile : CreatureDomain)
    (divineSubject creatureSubject : analogical.Entity)
    (ecclesial : EcclesialCommunion)
    (easterFaithGrace : GraceGift)
    (believerCooperation : GraceFreeWillCooperation)
    (hComp : A.christology.humanSpec.composition.isCanonical = true)
    (hPast :
      A.pastoral.typo635.anchor = A.pastoral.lpa635.anchor ∧
      A.pastoral.typo635.fulfillmentCccIds = [632, 633, 634, 636, 637])
    (hAna :
      analogical.isCreator divineSubject ∧
      analogical.isCreature creatureSubject ∧
      analogical.analogicallyGood divineSubject)
    (hEcc :
      ecclesial.isCanonical = true ∧
      ecclesial.foundation.builtOnTwelveApostles = true ∧
      ecclesial.foundation.petrinePrimacyAndSuccession = true)
    (hGrace :
      easterFaithGrace.actualGrace = true ∧
      easterFaithGrace.gratuitouslyGiven = true ∧
      A.trinitarianPaschal.newLifeInGrace.grace.gratuitouslyGiven = true ∧
      believerCooperation.isAuthenticMerit = true) :
    CanonicalDescentAndResurrectionBody
      (blindAToCanonical A analogical creatorProfile creatureProfile
        divineSubject creatureSubject ecclesial easterFaithGrace believerCooperation) := by
  have hf := A.bodyCoreFlagsHold
  have hd := A.descent.realDeathAndSoulSojournPreachingToDead
  have hsh := A.descent.sheolDeprivedOfVisionFreesJustNotDamned
  have htr := A.trinitarianPaschal.triuneInseparableActionWithPersonalProprieties
  have hsr := A.trinitarianPaschal.sonEffectsOwnResurrectionByDivinePower
  have hre := A.trinitarianPaschal.divinePersonReunitesSeparatedSoulAndBody
  have hpg := A.trinitarianPaschal.twofoldPaschalGraceJustificationAndFilialAdoption
  have hfr := A.trinitarianPaschal.firstfruitsPrincipleOfBelieversFutureResurrection
  exact
    { descentArticleAndPaschalUnity := ⟨hf.2.2.1, hf.2.2.1⟩
      realDeathAndSoulSojourn :=
        ⟨hd.1, hd.2.1, hd.2.1, hComp, hd.1, hd.2.1, hd.2.2⟩
      sheolLiberationAndHellNonAbolition :=
        ⟨hsh.1, fun _ => hsh.1, hsh.1, hsh.2.1, hsh.2.1, hsh.2.1,
         (by intro h; cases h), rfl, rfl,
         A.descent.canonicalEschatology, hsh.2.2.1, hsh.2.2.2⟩
      universalGospelFulfillment := ⟨hf.2.2.2.1, hf.2.2.2.1⟩
      pastoralAnchor635Intact :=
        ⟨A.pastoral.anchorIdsMatch.1, A.pastoral.lpa635.anchor.isPastoral,
         A.pastoral.lpa635.anchor.matches_node_id.trans A.pastoral.anchorIdsMatch.1,
         A.pastoral.lpa635.anchor.span_bounded.2,
         rfl, A.pastoral.dispositionOpen,
         hPast.1, hPast.2,
         hf.2.1, hf.1, hf.2.1⟩
      apostolicKerygmaAndEyewitnesses :=
        ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
         A.historical.womenFirstMessengersAndPeterConfirmsBrethren,
         A.historical.womenFirstMessengersAndPeterConfirmsBrethren,
         A.historical.concreteApostolicAndFiveHundredEyewitnesses,
         A.historical.concreteApostolicAndFiveHundredEyewitnesses,
         A.historical.concreteApostolicAndFiveHundredEyewitnesses,
         hEcc.1, hEcc.2.1, hEcc.2.2⟩
      antiSubjectivismAndGlorifiedState :=
        ⟨A.historical.disciplesDemoralizedAndInitiallyDisbelieved,
         A.historical.disciplesDemoralizedAndInitiallyDisbelieved,
         A.historical.disciplesDemoralizedAndInitiallyDisbelieved,
         hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
         hGrace.1, hGrace.2.1,
         A.historical.sameCrucifiedWoundedBodyWithGloriousFreedom.1,
         hf.2.2.2.2.2.2.2.2.1,
         A.historical.sameCrucifiedWoundedBodyWithGloriousFreedom.1,
         A.historical.distinctFromLazarusMortalResuscitation,
         hf.2.2.2.2.2.2.2.2.1,
         (by intro h; cases h), rfl, rfl,
         hAna.1, hAna.2.1, hAna.2.2,
         hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1⟩
      trinitarianReunionAndPaschalEfficacy :=
        ⟨A.trinitarianPaschal.canonicalUnion,
         htr.1, hre.2.1, htr.1, htr.2.1, htr.2.2.1,
         htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2,
         hsr.1, hsr.1, hsr.2,
         hre.2.2, hre.1, hre.2.1, hre.2.2,
         hf.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.1,
         hf.2.2.2.2.2.2.2.2.2.2.2,
         hpg.1, hpg.1, hpg.2.1,
         hpg.1, hpg.2.1, hpg.2.2,
         hGrace.2.2.1, hGrace.2.2.2,
         fun _ => hpg.1, hfr.1, hfr.2, hfr.1, hfr.2⟩ }

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
Project `(M, hBody)` into `BlindB.Pillar1.DescentAndResurrection.DescentResurrectionSystem`.
-/
def toBlindBSystem
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    DescentResurrectionSystem where
  trinity := M.christology.trinity
  analogical := M.analogical
  creatorProfile := M.creatorProfile
  creatureProfile := M.creatureProfile
  divineSubject := M.divineSubject
  creatureSubject := M.creatureSubject
  humanComposition := M.christology.humanSpec.composition
  hypostatic := M.christology
  ecclesial := M.ecclesial
  eschatological := M.eschatology
  easterFaithGrace := M.easterFaithGrace
  justificationGrace := M.paschalNewLife.grace
  adoptedNewLife := M.paschalNewLife
  believerCooperation := M.believerCooperation
  pastoralAnchor635 := M.pastoral635
  liturgicalAnchor635 := M.liturgical635
  AbodeStateCarrier := M.AbodeStateCarrier
  justLimboFathersState := M.justLimboFathersState
  damnationHellState := M.damnationHellState
  abodesDistinct := hBody.sheolLiberationAndHellNonAbolition.2.2.2.2.2.2.1
  abodeKindOf := fun a => abodeToB (M.abodeKindOf a)
  BodyModeCarrier := M.BodyModeCarrier
  mortalResuscitationMode := M.mortalResuscitationMode
  gloriousRisenMode := M.gloriousRisenMode
  bodyModesDistinct := hBody.antiSubjectivismAndGlorifiedState.2.2.2.2.2.2.2.2.2.2.2.2.1
  bodyModeKindOf := fun b => raisingAToB (M.bodyModeKindOf b)
  creedUnitesDescentAndResurrectionInPassover := M.paschalUnityOfDescentAndThirdDayRising
  lifeSprangFromDepthsOfDeath := M.lifeSprangFromDepthsOfDeath
  realDeathAndSojournAmongDeadBeforeRising := M.realDeathAndSoulSojournAmongDead
  soulJoinedDeadYetDescendedAsSavior := M.soulJoinedDeadYetDescendedAsSavior
  proclaimedGoodNewsToImprisonedSpirits := M.proclaimedGoodNewsToImprisonedSpirits
  sheolDeprivedOfVisionBeforeRedeemer := M.sheolDeprivedOfVisionBeforeRedeemer
  abodeKindsDifferentiated := fun k => M.abodeKindsDifferentiated (abodeFromB k)
  deliveredOnlyJustInAbrahamsBosom := M.deliveredByChristDescent .sheolAbrahamBosomJust
  didNotDeliverDamnedNorAbolishHell := M.didNotDeliverDamnedNorDestroyHell
  gospelPreachedToDeadUniversalFulfillment := M.gospelToDeadFulfillsMessianicRedemption
  redemptionExtendedAcrossAllTimesAndPlaces := M.redemptionExtendedAcrossAllTimesAndPlaces
  deadHearSonVoiceAndLive := M.deadHearSonVoiceAndLive
  conqueredDevilHoldingPowerOfDeath := M.deathAndDevilConqueredHeb2_14
  holySaturdayHomilyAwakensAdamAndEve := M.holySaturdayHomilyAwakensAdamAndEve
  crowningTruthOfFaithHandedDownWithCross := M.crowningTruthPreachedWithCross
  historicalEventWithVerifiedManifestations := M.historicalEventWithVerifiedManifestations
  paulineTraditionReceivedAndDelivered := M.earlyCorinthianTraditionReceivedAndDelivered
  emptyTombEssentialSignNotAloneDirectProof := M.emptyTombEssentialSignNotSoleDirectProof
  linenClothsDisclosedNonHumanAbsence := M.linenClothsDisclosedNonHumanAbsence
  womenFirstEncounteredAndAnnouncedToApostles := M.womenFirstMessengersAndPeterConfirmsBrethren
  peterSawRisenToStrengthenBrethren := M.womenFirstMessengersAndPeterConfirmsBrethren
  witnessTiersActive := fun t =>
    match t with
    | .maryMagdaleneAndWomen =>
        ∃ x : M.WitnessPerson, M.witnessRoleOf x = .maryMagdaleneAndHolyWomen
    | .simonPeterAndTwelve =>
        ∃ x : M.WitnessPerson, M.witnessRoleOf x = .simonPeter
    | .fiveHundredAndJames =>
        ∃ x : M.WitnessPerson, M.witnessRoleOf x = .overFiveHundredBrethren
  apostlesAsFoundationStonesOnLivingWitness := M.apostlesFoundationStonesAndConcreteWitnesses
  overFiveHundredJamesAndAllApostlesWitnessed := M.overFiveHundredJamesAndAllApostlesWitnessed
  disciplesDemoralizedAndDisbelievedWomen := M.disciplesDemoralizedAndInitiallyDisbelieved
  elevenRebukedForUnbeliefHardnessOfHeart := M.elevenRebukedForUnbeliefHardnessOfHeart
  ghostFearAndDoubtRefuteCredulityProjection := M.ghostFearAndDoubtRefuteCredulityProjection
  faithBornUnderGraceFromDirectEncounter := M.faithProducedByGraceFromDirectEncounter
  touchAndMealsProveSameCrucifiedBody := M.touchAndMealsVerifySameCrucifiedWoundedBody
  gloriousBodyUnboundBySpaceAndTime := M.gloriousBodyUnboundBySpaceAndTime
  distinctFromMortalResuscitationOfLazarus := M.distinctFromLazarusMortalResuscitation
  bodyEnteredSpiritFilledHeavenlyLife := M.bodyEnteredSpiritFilledHeavenlyLife
  unwitnessedInnerPassageTranscendsHistory := M.unobservedTransitionTranscendsHistory
  manifestedOnlyToChosenWitnessesNotWorld := M.manifestedOnlyToChosenWitnessesNotWorld
  trinitarianActionFatherRaisesSonBySpirit := M.trinitarianActionFatherRaisesSonBySpirit
  sonHumanityIntroducedIntoTrinity := M.sonHumanityIntroducedIntoTrinity
  sonCoEffectsResurrectionByDivinePower := M.sonEffectsOwnResurrectionByDivinePower
  divineUnionWithSeparatedPartsReunitesThem := M.divinePersonReunitesSeparatedSoulAndBody
  confirmsAllWorksTeachingsAndInaccessibleTruths := M.confirmsAllWorksTeachingsAndTranscendingTruths
  fulfillsOldTestamentAndEarthlyPredictions := M.fulfillsOldTestamentAndJesusPredictions
  definitivelyVindicatesChristDivinityIAm := M.confirmsDivinityIAmAndCompletesIncarnation
  paschalTwofoldSinLiberationAndNewLife := M.paschalTwofoldSinLiberationAndNewLife
  justificationReinstatesGraceAndFilialAdoption := M.justificationReinstatesGraceAndFilialAdoption
  brethrenByGraceSharingOnlySonsLife := M.brethrenByGraceSharingOnlySonsLife
  benefitPhasesOrdered := M.benefitPhasesOrdered
  firstFruitsPrincipleOfFutureResurrection := M.firstfruitsPrincipleOfFutureResurrection
  dwellsInHeartsMovingBelieversToLiveForHim := M.dwellsInHeartsMovingBelieversToLiveForHim
  humanSoulUnitedToDivinePersonDescended := M.humanSoulUnitedToDivinePersonInDescent
  openedHeavensGatesForPrecedingJust := M.openedHeavensGatesForPriorJust
  emptyTombAndClothsSignifyEscapeFromCorruption := M.emptyTombSignifiesInItselfCorruptionEscape
  principleOfSoulJustificationNowAndBodyLater := M.col118Rom811SoulNowBodyLaterPartition

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=655 span=0..605 register=R1_ONTOLOGY
Every `(M, hBody)` directly satisfies Blind Track B's `DescentResurrectionBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    DescentResurrectionBody (toBlindBSystem M hBody) :=
  have hd1 := hBody.descentArticleAndPaschalUnity
  have hd2 := hBody.realDeathAndSoulSojourn
  have hd3 := hBody.sheolLiberationAndHellNonAbolition
  have hd4 := hBody.universalGospelFulfillment
  have hpa := hBody.pastoralAnchor635Intact
  have hap := hBody.apostolicKerygmaAndEyewitnesses
  have han := hBody.antiSubjectivismAndGlorifiedState
  have htr := hBody.trinitarianReunionAndPaschalEfficacy
  have htri := ousia_identity_does_not_collapse_hypostases M.christology.trinity
  { descentLaws :=
      { paschalArticleUnity := hd1
        realSojournAndSaviorProclamation := ⟨hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2.1⟩
        sheolLiberationWithoutHellAbolition :=
          ⟨hd3.1, fun k => hd3.2.1 (abodeFromB k), hd3.2.2.1, hd3.2.2.2.2.2.1,
           by dsimp [toBlindBSystem]; rw [hd3.2.2.2.2.2.2.2.1]; rfl,
           by dsimp [toBlindBSystem]; rw [hd3.2.2.2.2.2.2.2.2.1]; rfl,
           hd3.2.2.2.2.2.2.2.2.2.1,
           hd3.2.2.2.2.2.2.2.2.2.2.1,
           hd3.2.2.2.2.2.2.2.2.2.2.2⟩
        universalGospelCompletionAcrossAges := hd4
        pastoralDescentAnchorAndHomily :=
          ⟨hpa.1, hpa.2.1, M.pastoral635.validNode, M.pastoral635.validSpan,
           by dsimp [toBlindBSystem]; rw [hpa.2.2.2.2.1]; exact hpa.1,
           hpa.2.2.2.2.2.1,
           hpa.2.2.2.2.2.2.2.2.1,
           hpa.2.2.2.2.2.2.2.2.2.1,
           hpa.2.2.2.2.2.2.2.2.2.2⟩ }
    historicalResurrection :=
      { crowningPaschalTruth := hap.1
        apostolicLivingTraditionAndEvent := ⟨hap.2.1, hap.2.2.1⟩
        emptyTombSignAndLinenCloths := ⟨hap.2.2.2.1, hap.2.2.2.2.1⟩
        womenAndPetrinePriority :=
          ⟨hap.2.2.2.2.2.1, hap.2.2.2.2.2.1,
           hap.2.2.2.2.2.2.2.1 .maryMagdaleneAndHolyWomen,
           hap.2.2.2.2.2.2.2.1 .simonPeter⟩
        ecclesialApostolicFoundation :=
          ⟨hap.2.2.2.2.2.2.2.2.1,
           hap.2.2.2.2.2.2.2.2.2.1,
           hap.2.2.2.2.2.2.2.1 .overFiveHundredBrethren,
           hap.2.2.2.2.2.2.2.2.2.2.1,
           hap.2.2.2.2.2.2.2.2.2.2.2.1,
           hap.2.2.2.2.2.2.2.2.2.2.2.2⟩
        initialDisbeliefAgainstExaltationTheory := ⟨han.1, han.2.1⟩
        graceGeneratedFaithNotCredulity :=
          ⟨han.2.2.2.1, han.2.2.2.2.1, han.2.2.2.2.2.1, han.2.2.2.2.2.2.1⟩
        woundedCorporealIdentityAndGloriousFreedom :=
          ⟨han.2.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.1⟩
        essentialContrastWithMortalResuscitation :=
          ⟨han.2.2.2.2.2.2.2.2.2.2.1, han.2.2.2.2.2.2.2.2.2.2.2.1,
           by dsimp [toBlindBSystem]; rw [han.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl,
           by dsimp [toBlindBSystem]; rw [han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl,
           han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        historyTranscendingMysteryAndWitnesses :=
          ⟨han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           han.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
    trinitarianSignificance :=
      { trinitarianInterventionAndPropriety :=
          ⟨htr.2.1, htr.2.2.1, htri.2.2.1, htri.2.2.2.1, htri.2.2.2.2⟩
        sonDivinePowerSelfResurrection := ⟨htr.2.2.2.2.2.2.2.2.2.1, htr.1⟩
        patristicHypostaticBodySoulReunion :=
          ⟨htr.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           by dsimp [toBlindBSystem]
              rw [htr.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
        confirmationOfTeachingAndMysteries := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        fulfillmentOfScripturalPredictions := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        definitiveVindicationOfDivinity :=
          ⟨htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        paschalJustificationAndFilialAdoption :=
          ⟨htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .sinLiberationByDeath,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .presentSoulJustification⟩
        sourceOfFutureBodilyResurrection :=
          ⟨htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .futureBodilyResurrection,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ } }

/--
Lift `BlindB.Pillar1.DescentAndResurrection.DescentResurrectionSystem` into
`CanonicalDescentAndResurrectionModel` paired with Track A's five-role eyewitness carrier
and `OperationAdExtra`.
-/
def blindBToCanonical
    (S : DescentResurrectionSystem)
    (resurrectionOp : S.hypostatic.trinity.OperationAdExtra) :
    CanonicalDescentAndResurrectionModel where
  christology := S.hypostatic
  analogical := S.analogical
  creatorProfile := S.creatorProfile
  creatureProfile := S.creatureProfile
  divineSubject := S.divineSubject
  creatureSubject := S.creatureSubject
  ecclesial := S.ecclesial
  eschatology := S.eschatological
  easterFaithGrace := S.easterFaithGrace
  paschalNewLife := S.adoptedNewLife
  believerCooperation := S.believerCooperation
  resurrectionOp := resurrectionOp
  WitnessPerson := ResurrectionWitnessRole
  witnessRoleOf := id
  initiallyDoubted := fun r =>
    r = .simonPeter ∧ S.disciplesDemoralizedAndDisbelievedWomen
  cameToFaithByEncounterAndGrace := fun _ => S.faithBornUnderGraceFromDirectEncounter
  AbodeStateCarrier := S.AbodeStateCarrier
  justLimboFathersState := S.justLimboFathersState
  damnationHellState := S.damnationHellState
  abodeKindOf := fun a => abodeFromB (S.abodeKindOf a)
  BodyModeCarrier := S.BodyModeCarrier
  mortalResuscitationMode := S.mortalResuscitationMode
  gloriousRisenMode := S.gloriousRisenMode
  bodyModeKindOf := fun b => raisingBToA (S.bodyModeKindOf b)
  pastoral635 := S.pastoralAnchor635
  liturgical635 := S.liturgicalAnchor635
  typo635 :=
    { anchor := S.pastoralAnchor635
      figureKind := .liturgicalDoxology
      fulfillmentCccIds := [632, 633, 634, 636, 637]
      fulfillmentIdsValid := rfl }
  deadHearSonVoiceAndLive := S.deadHearSonVoiceAndLive
  deathAndDevilConqueredHeb2_14 := S.conqueredDevilHoldingPowerOfDeath
  holySaturdayHomilyAwakensAdamAndEve := S.holySaturdayHomilyAwakensAdamAndEve
  paschalUnityOfDescentAndThirdDayRising := S.creedUnitesDescentAndResurrectionInPassover
  lifeSprangFromDepthsOfDeath := S.lifeSprangFromDepthsOfDeath
  realDeathAndSoulSojournAmongDead := S.realDeathAndSojournAmongDeadBeforeRising
  soulJoinedDeadYetDescendedAsSavior := S.soulJoinedDeadYetDescendedAsSavior
  proclaimedGoodNewsToImprisonedSpirits := S.proclaimedGoodNewsToImprisonedSpirits
  sheolDeprivedOfVisionBeforeRedeemer := S.sheolDeprivedOfVisionBeforeRedeemer
  abodeKindsDifferentiated := fun k => S.abodeKindsDifferentiated (abodeToB k)
  deliveredByChristDescent := fun k =>
    match k with
    | .sheolAbrahamBosomJust => S.deliveredOnlyJustInAbrahamsBosom
    | .sheolUnjust => ¬ S.didNotDeliverDamnedNorAbolishHell
    | .gehennaDamnation => ¬ S.didNotDeliverDamnedNorAbolishHell
  didNotDeliverDamnedNorDestroyHell := S.didNotDeliverDamnedNorAbolishHell
  gospelToDeadFulfillsMessianicRedemption := S.gospelPreachedToDeadUniversalFulfillment
  redemptionExtendedAcrossAllTimesAndPlaces := S.redemptionExtendedAcrossAllTimesAndPlaces
  crowningTruthPreachedWithCross := S.crowningTruthOfFaithHandedDownWithCross
  historicalEventWithVerifiedManifestations := S.historicalEventWithVerifiedManifestations
  earlyCorinthianTraditionReceivedAndDelivered := S.paulineTraditionReceivedAndDelivered
  emptyTombEssentialSignNotSoleDirectProof := S.emptyTombEssentialSignNotAloneDirectProof
  linenClothsDisclosedNonHumanAbsence := S.linenClothsDisclosedNonHumanAbsence
  womenFirstMessengersAndPeterConfirmsBrethren :=
    S.womenFirstEncounteredAndAnnouncedToApostles ∧ S.peterSawRisenToStrengthenBrethren
  apostlesFoundationStonesAndConcreteWitnesses := S.apostlesAsFoundationStonesOnLivingWitness
  overFiveHundredJamesAndAllApostlesWitnessed := S.overFiveHundredJamesAndAllApostlesWitnessed
  disciplesDemoralizedAndInitiallyDisbelieved := S.disciplesDemoralizedAndDisbelievedWomen
  elevenRebukedForUnbeliefHardnessOfHeart := S.elevenRebukedForUnbeliefHardnessOfHeart
  ghostFearAndDoubtRefuteCredulityProjection := S.ghostFearAndDoubtRefuteCredulityProjection
  faithProducedByGraceFromDirectEncounter := S.faithBornUnderGraceFromDirectEncounter
  touchAndMealsVerifySameCrucifiedWoundedBody := S.touchAndMealsProveSameCrucifiedBody
  gloriousBodyUnboundBySpaceAndTime := S.gloriousBodyUnboundBySpaceAndTime
  distinctFromLazarusMortalResuscitation := S.distinctFromMortalResuscitationOfLazarus
  bodyEnteredSpiritFilledHeavenlyLife := S.bodyEnteredSpiritFilledHeavenlyLife
  unobservedTransitionTranscendsHistory := S.unwitnessedInnerPassageTranscendsHistory
  manifestedOnlyToChosenWitnessesNotWorld := S.manifestedOnlyToChosenWitnessesNotWorld
  trinitarianActionFatherRaisesSonBySpirit := S.trinitarianActionFatherRaisesSonBySpirit
  sonHumanityIntroducedIntoTrinity := S.sonHumanityIntroducedIntoTrinity
  sonEffectsOwnResurrectionByDivinePower := S.sonCoEffectsResurrectionByDivinePower
  divinePersonReunitesSeparatedSoulAndBody := S.divineUnionWithSeparatedPartsReunitesThem
  confirmsAllWorksTeachingsAndTranscendingTruths :=
    S.confirmsAllWorksTeachingsAndInaccessibleTruths
  fulfillsOldTestamentAndJesusPredictions := S.fulfillsOldTestamentAndEarthlyPredictions
  confirmsDivinityIAmAndCompletesIncarnation := S.definitivelyVindicatesChristDivinityIAm
  paschalTwofoldSinLiberationAndNewLife := S.paschalTwofoldSinLiberationAndNewLife
  justificationReinstatesGraceAndFilialAdoption := S.justificationReinstatesGraceAndFilialAdoption
  brethrenByGraceSharingOnlySonsLife := S.brethrenByGraceSharingOnlySonsLife
  benefitPhasesOrdered := S.benefitPhasesOrdered
  firstfruitsPrincipleOfFutureResurrection := S.firstFruitsPrincipleOfFutureResurrection
  dwellsInHeartsMovingBelieversToLiveForHim := S.dwellsInHeartsMovingBelieversToLiveForHim
  apostlesCreedDescentConfessesRealDeathAndConquestForUs :=
    S.creedUnitesDescentAndResurrectionInPassover ∧ S.conqueredDevilHoldingPowerOfDeath
  humanSoulUnitedToDivinePersonInDescent := S.humanSoulUnitedToDivinePersonDescended
  openedHeavensGatesForPriorJust := S.openedHeavensGatesForPrecedingJust
  emptyTombSignifiesInItselfCorruptionEscape :=
    S.emptyTombAndClothsSignifyEscapeFromCorruption
  emptyTombPreparedDisciplesEncounter := S.emptyTombEssentialSignNotAloneDirectProof
  col118Rom811SoulNowBodyLaterPartition := S.principleOfSoulJustificationNowAndBodyLater

/--
@provenance ccc_id=631 span=0..505 register=R1_ONTOLOGY
@provenance ccc_id=635 span=0..1215 register=R4_PASTORAL
@provenance ccc_id=648 span=0..666 register=R1_ONTOLOGY
@provenance ccc_id=654 span=0..774 register=R1_ONTOLOGY
Blind Track B (`DescentResurrectionBody S`) lifts cleanly into
`CanonicalDescentAndResurrectionBody` once `S.hypostatic.trinity` and `resurrectionOp`
align with `S.trinity` and `S.adoptedNewLife.grace.gratuitouslyGiven = true`.
-/
theorem blindB_withTrinityAlign_implies_canonicalBody
    (S : DescentResurrectionSystem)
    (hB : DescentResurrectionBody S)
    (resurrectionOp : S.hypostatic.trinity.OperationAdExtra)
    (hOpFather : S.hypostatic.trinity.actsAdExtra S.hypostatic.trinity.father resurrectionOp)
    (hDivCan : S.hypostatic.divineSpec.isCanonical = true)
    (hSoulImm : S.hypostatic.humanSpec.composition.soulIsImmortal = true)
    (hCompCan : S.hypostatic.humanSpec.composition.isCanonical = true)
    (hGraceGrat : S.adoptedNewLife.grace.gratuitouslyGiven = true)
    (hSanct : S.adoptedNewLife.grace.sanctifyingGrace = true)
    (hLitAnchor : S.liturgicalAnchor635.anchor = S.pastoralAnchor635) :
    CanonicalDescentAndResurrectionBody (blindBToCanonical S resurrectionOp) := by
  have hd := hB.descentLaws
  have hh := hB.historicalResurrection
  have ht := hB.trinitarianSignificance
  have hcomp : S.hypostatic.humanSpec.composition.hasMaterialBody = true ∧
      S.hypostatic.humanSpec.composition.hasSpiritualSoul = true := by
    have hc := hCompCan
    simp only [CompositeHumanNature.isCanonical, Bool.and_eq_true] at hc
    exact ⟨hc.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.1.2⟩
  have hreun : S.hypostatic.humanSpec.composition.bodyReunitedAtResurrection = true := by
    have hc := hCompCan
    simp only [CompositeHumanNature.isCanonical, Bool.and_eq_true] at hc
    exact hc.1.1.1.2
  have hopSon : S.hypostatic.trinity.actsAdExtra S.hypostatic.trinity.son resurrectionOp :=
    (S.hypostatic.trinity.inseparableOperationAdExtra
      S.hypostatic.trinity.father S.hypostatic.trinity.son resurrectionOp).mp hOpFather
  have hopSp : S.hypostatic.trinity.actsAdExtra S.hypostatic.trinity.holySpirit resurrectionOp :=
    (S.hypostatic.trinity.inseparableOperationAdExtra
      S.hypostatic.trinity.father S.hypostatic.trinity.holySpirit resurrectionOp).mp hOpFather
  have hsh := hd.sheolLiberationWithoutHellAbolition
  have hpa := hd.pastoralDescentAnchorAndHomily
  have htr := ht.trinitarianInterventionAndPropriety
  have hpas := ht.paschalJustificationAndFilialAdoption
  have hfut := ht.sourceOfFutureBodilyResurrection
  exact
    { descentArticleAndPaschalUnity := hd.paschalArticleUnity
      realDeathAndSoulSojourn :=
        ⟨hd.realSojournAndSaviorProclamation.1,
         hd.realSojournAndSaviorProclamation.2.1,
         hd.realSojournAndSaviorProclamation.2.2.1,
         hCompCan, hcomp.1, hcomp.2, hSoulImm⟩
      sheolLiberationAndHellNonAbolition :=
        ⟨hsh.1, fun k => hsh.2.1 (abodeToB k),
         hsh.2.2.1, fun hn => hn hsh.2.2.2.1, fun hn => hn hsh.2.2.2.1,
         hsh.2.2.2.1, S.abodesDistinct,
         by dsimp [blindBToCanonical]; rw [hsh.2.2.2.2.1]; rfl,
         by dsimp [blindBToCanonical]; rw [hsh.2.2.2.2.2.1]; rfl,
         hsh.2.2.2.2.2.2.1,
         hsh.2.2.2.2.2.2.2.1,
         hsh.2.2.2.2.2.2.2.2⟩
      universalGospelFulfillment := hd.universalGospelCompletionAcrossAges
      pastoralAnchor635Intact :=
        ⟨hpa.1, hpa.2.1,
         S.pastoralAnchor635.matches_node_id.trans hpa.1,
         S.pastoralAnchor635.span_bounded.2,
         hLitAnchor, hpa.2.2.2.2.2.1,
         rfl, rfl,
         hpa.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2⟩
      apostolicKerygmaAndEyewitnesses :=
        ⟨hh.crowningPaschalTruth,
         hh.apostolicLivingTraditionAndEvent.1,
         hh.apostolicLivingTraditionAndEvent.2,
         hh.emptyTombSignAndLinenCloths.1,
         hh.emptyTombSignAndLinenCloths.2,
         ⟨hh.womenAndPetrinePriority.1, hh.womenAndPetrinePriority.2.1⟩,
         ⟨.maryMagdaleneAndHolyWomen, .simonPeter, rfl, rfl, by intro h; cases h⟩,
         fun r => ⟨r, rfl⟩,
         hh.ecclesialApostolicFoundation.1,
         hh.ecclesialApostolicFoundation.2.1,
         hh.ecclesialApostolicFoundation.2.2.2.1,
         hh.ecclesialApostolicFoundation.2.2.2.2.1,
         hh.ecclesialApostolicFoundation.2.2.2.2.2⟩
      antiSubjectivismAndGlorifiedState :=
        ⟨hh.initialDisbeliefAgainstExaltationTheory.1,
         hh.initialDisbeliefAgainstExaltationTheory.2,
         ⟨.simonPeter, ⟨rfl, hh.initialDisbeliefAgainstExaltationTheory.1⟩,
          hh.graceGeneratedFaithNotCredulity.2.1⟩,
         hh.graceGeneratedFaithNotCredulity.1,
         hh.graceGeneratedFaithNotCredulity.2.1,
         hh.graceGeneratedFaithNotCredulity.2.2.1,
         hh.graceGeneratedFaithNotCredulity.2.2.2,
         hh.woundedCorporealIdentityAndGloriousFreedom.1,
         hh.woundedCorporealIdentityAndGloriousFreedom.2.1,
         hh.woundedCorporealIdentityAndGloriousFreedom.2.2,
         hh.essentialContrastWithMortalResuscitation.1,
         hh.essentialContrastWithMortalResuscitation.2.1,
         S.bodyModesDistinct,
         by dsimp [blindBToCanonical]; rw [hh.essentialContrastWithMortalResuscitation.2.2.1]; rfl,
         by dsimp [blindBToCanonical]; rw [hh.essentialContrastWithMortalResuscitation.2.2.2.1]; rfl,
         hh.essentialContrastWithMortalResuscitation.2.2.2.2.1,
         hh.essentialContrastWithMortalResuscitation.2.2.2.2.2.1,
         hh.essentialContrastWithMortalResuscitation.2.2.2.2.2.2,
         hh.historyTranscendingMysteryAndWitnesses.1,
         hh.historyTranscendingMysteryAndWitnesses.2⟩
      trinitarianReunionAndPaschalEfficacy :=
        ⟨ht.sonDivinePowerSelfResurrection.2,
         htr.1, htr.2.1, hOpFather, hopSon, hopSp,
         S.hypostatic.trinity.proprietiesMatch.1,
         S.hypostatic.trinity.proprietiesMatch.2.1,
         S.hypostatic.trinity.proprietiesMatch.2.2,
         ht.sonDivinePowerSelfResurrection.1,
         hDivCan,
         S.hypostatic.trinity.sonIsGod,
         ht.patristicHypostaticBodySoulReunion.1,
         S.hypostatic.divineNatureOwnedBySon,
         S.hypostatic.humanNatureAssumedBySon,
         hreun,
         ht.confirmationOfTeachingAndMysteries,
         ht.fulfillmentOfScripturalPredictions,
         ht.definitiveVindicationOfDivinity.1,
         hpas.1, hpas.2.1, hpas.2.2.1,
         hpas.2.2.2.2.1, hpas.2.2.2.2.2.1, hSanct, hGraceGrat,
         hpas.2.2.2.2.2.2.1,
         fun p => by
           cases p
           · exact hpas.2.2.2.2.2.2.2.1
           · exact hpas.2.2.2.2.2.2.2.2
           · exact hfut.2.2.1,
         hfut.1, hfut.2.1, hfut.2.2.2.1, hfut.2.2.2.2⟩ }

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Exact pairwise `↔` equivalence across all `5` *In Brief* propositions (`CCC 636..637`,
`CCC 656..658`) between `CanonicalDescentAndResurrectionModel` and Blind Track A.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief636 M ↔ FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief636 A) ∧
    (InBrief637 M ↔ FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief637 A) ∧
    (InBrief656 M ↔ FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief656 A) ∧
    (InBrief657 M ↔ FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief657 A) ∧
    (InBrief658 M ↔ FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief658 A) := by
  intro A
  have hc36 := body_directly_entails_inBrief636_core M hBody
  have hc37 := body_directly_entails_inBrief637_core M hBody
  have hc56 := body_directly_entails_inBrief656 M hBody
  have hc57 := body_directly_entails_inBrief657_core M hBody
  have hc58 := body_directly_entails_inBrief658_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.1, rfl, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc36.1, hc36.2.1, hc36.2.2.1, hc36.2.2.2,
        h.creedalDescentConfessesRealDeathAndDevilConquest.2.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc37.1, hc37.2.1, hc37.2.2,
        h.soulUnitedToDivinePersonOpenedHeavenForJust.2.2.1,
        h.soulUnitedToDivinePersonOpenedHeavenForJust.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.DescentAndResurrection.body_directly_entails_inBrief656 A
    · intro _
      exact hc56
  · constructor
    · intro h; exact ⟨⟨rfl, h.2.2.1, h.2.2.2⟩⟩
    · intro h
      exact ⟨hc57.1, hc57.2,
        h.emptyTombSignifiesCorruptionEscapeAndPreparesEncounter.2.1,
        h.emptyTombSignifiesCorruptionEscapeAndPreparesEncounter.2.2⟩
  · constructor
    · intro h; exact ⟨⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hc58.1, hc58.2.1, hc58.2.2.1, hc58.2.2.2.1, hc58.2.2.2.2,
        h.firstbornPrincipleOfSoulJustificationAndBodyLife.2.2.2⟩

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Pairwise `↔` equivalence across all `5` *In Brief* propositions (`CCC 636..637`,
`CCC 656..658`) between `CanonicalDescentAndResurrectionModel` and Blind Track B,
explicitly isolating Track B's smoothing boundaries (`IP-1420` on `636` and
`IP-1424` on `657`).
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1420 : IP1420_ApostlesCreedDescentVictoryFormulaBridge
      M.christology M.pastoral635
      M.paschalUnityOfDescentAndThirdDayRising
      M.realDeathAndSoulSojournAmongDead
      M.deathAndDevilConqueredHeb2_14
      M.apostlesCreedDescentConfessesRealDeathAndConquestForUs)
    (hip1424 : IP1424_EmptyTombPreparesEncounterBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.womenFirstMessengersAndPeterConfirmsBrethren
      M.faithProducedByGraceFromDirectEncounter
      M.emptyTombPreparedDisciplesEncounter) :
    let S := toBlindBSystem M hBody
    (InBrief636 M ↔ FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief636 S) ∧
    (InBrief637 M ↔ FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief637 S) ∧
    (InBrief656 M ↔ FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief656 S) ∧
    (InBrief657 M ↔ FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief657 S) ∧
    (InBrief658 M ↔ FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief658 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  have hc37 := body_directly_entails_inBrief637_core M hBody
  have hc56 := body_directly_entails_inBrief656 M hBody
  have hc57 := body_directly_entails_inBrief657_core M hBody
  have hc58 := body_directly_entails_inBrief658_core M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨h.2.2.1, h.2.2.2.1⟩
    · intro _; exact body_entails_inBrief636 M hBody hip1420
  · constructor
    · intro h; exact ⟨h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩
    · intro h; exact ⟨hc37.1, hc37.2.1, hc37.2.2, h.2.1, h.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.DescentAndResurrection.body_entails_inBrief_656 S hBB
    · intro _
      exact hc56
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro h
      exact ⟨hc57.1, hc57.2, h.2.2,
        hip1424.tombDiscoveryToEncounterPreparation hc57.1
          hBody.apostolicKerygmaAndEyewitnesses.2.2.2.2.2.1
          hBody.antiSubjectivismAndGlorifiedState.2.2.2.2.1⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.2.1, h.2.2.2.2.2⟩
    · intro h; exact ⟨hc58.1, hc58.2.1, hc58.2.2.1, hc58.2.2.2.1, hc58.2.2.2.2, h.2.2⟩

/--
@provenance ccc_id=636 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=637 span=0..161 register=R1_ONTOLOGY
@provenance ccc_id=656 span=0..271 register=R1_ONTOLOGY
@provenance ccc_id=657 span=0..207 register=R1_ONTOLOGY
@provenance ccc_id=658 span=0..224 register=R1_ONTOLOGY
Transitive `BlindA ↔ BlindB` equivalence across all `5` *In Brief* propositions
(`CCC 636..637`, `CCC 656..658`) mediated by `CanonicalDescentAndResurrectionModel`,
explicitly parameterized by `IP-1420` and `IP-1424`.
-/
theorem blinda_inBrief_iff_blindb_via_canonical
    (M : CanonicalDescentAndResurrectionModel)
    (hBody : CanonicalDescentAndResurrectionBody M)
    (hip1420 : IP1420_ApostlesCreedDescentVictoryFormulaBridge
      M.christology M.pastoral635
      M.paschalUnityOfDescentAndThirdDayRising
      M.realDeathAndSoulSojournAmongDead
      M.deathAndDevilConqueredHeb2_14
      M.apostlesCreedDescentConfessesRealDeathAndConquestForUs)
    (hip1424 : IP1424_EmptyTombPreparesEncounterBridge
      M.emptyTombEssentialSignNotSoleDirectProof
      M.womenFirstMessengersAndPeterConfirmsBrethren
      M.faithProducedByGraceFromDirectEncounter
      M.emptyTombPreparedDisciplesEncounter) :
    let A := toBlindADoctrine M hBody
    let S := toBlindBSystem M hBody
    (FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief636 A ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief636 S) ∧
    (FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief637 A ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief637 S) ∧
    (FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief656 A ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief656 S) ∧
    (FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief657 A ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief657 S) ∧
    (FormalCCC.BlindA.Pillar1.DescentAndResurrection.InBrief658 A ↔
      FormalCCC.BlindB.Pillar1.DescentAndResurrection.InBrief658 S) := by
  have hA := canonical_inBrief_iff_blindA M hBody
  have hB := canonical_inBrief_iff_blindB M hBody hip1420 hip1424
  exact
    ⟨hA.1.symm.trans hB.1,
     hA.2.1.symm.trans hB.2.1,
     hA.2.2.1.symm.trans hB.2.2.1,
     hA.2.2.2.1.symm.trans hB.2.2.2.1,
     hA.2.2.2.2.symm.trans hB.2.2.2.2⟩

end FormalCCC.Adjudicated.Pillar1.DescentAndResurrection
