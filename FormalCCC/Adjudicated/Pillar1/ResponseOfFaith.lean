import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar1.ResponseOfFaith
import FormalCCC.BlindB.Pillar1.ResponseOfFaith
import FormalCCC.ImplicitPremises.Pillar1.ResponseOfFaith

/-!
Adjudicated canonical formalization of Cluster `P1_06_ResponseOfFaith`
(`CCC 142..184`, Tier 1, `inBriefBlock_05` / `B05*`):
- Locks `CanonicalResponseOfFaithModel`, `CanonicalResponseOfFaithBody` (`CCC 142..175`),
  and `ResponseOfFaithInBriefPredicates` (`CCC 176..184`).
- Synthesizes Track A (`Kernel.CreedExt.EcclesialCommunion`, `TrinitarianOntology`,
  `ConscienceJudgment`, anti-idolatry universal quantification, and `TruthClaim`
  non-contradiction) with Track B (`VoluntaryIntention`, `DomainSubject`,
  `SacramentalForm`, `MotiveOfCredibilityKind`, `FaithEpistemicDegree`, and full
  34-paragraph body constraint enforcement).
- Anchors all `3` `R4_PASTORAL` paragraphs (`147, 164, 165`) non-vacuously via
  `Kernel.Pastoral.LiturgicalPrayerAnchor` over `p1Chunk02[46]` and `p1Chunk03[13..14]`.
- Proves `BlindA ↔ Canonical ↔ BlindB` correspondence and derives
  `body_entails_response_inBrief` isolating `IP-1120 .. IP-1127` explicitly.
-/

namespace FormalCCC.Adjudicated.Pillar1.ResponseOfFaith

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar1.ResponseOfFaith
open FormalCCC.BlindA.Pillar1.ResponseOfFaith
  (FaithExemplar CredalSubjectMode ResponseOfFaithPastoralRegistry)
open FormalCCC.BlindB.Pillar1.ResponseOfFaith
  (FaithWitnessExemplar FaithObjectCategory CreedConfessionForm
   MotiveOfCredibilityKind FaithEpistemicDegree)

/-! ## Section 1: Block Alignment & `R4_PASTORAL` Anchors (`147, 164, 165`) -/

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Structural alignment of adjudicated `P1_06_ResponseOfFaith` with `inBriefBlock_05` (`B05*`).
-/
theorem adjudicated_inBriefBlock_B05_aligned :
    inBriefBlock_05.blockId = "B05" ∧
    inBriefBlock_05.pillar = 1 ∧
    inBriefBlock_05.bodyIds.length = 34 ∧
    inBriefBlock_05.inBriefIds = [176, 177, 178, 179, 180, 181, 182, 183, 184] ∧
    inBriefBlock_05.isCrossArticle = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=147 span=0..303 register=R4_PASTORAL
Verified `LiturgicalPrayerAnchor` for `CCC 147` from `FormalCCC.Structure.p1Chunk02`.
-/
def adjLiturgicalAnchor_147 : LiturgicalPrayerAnchor where
  anchor :=
    { node := p1Chunk02[46]'(by decide)
      span := { cccId := 147, spanStart := 0, spanEnd := 303, register := .R4_PASTORAL }
      isPastoral := rfl
      validNode := List.all_eq_true.mp p1Chunk02_valid _ (List.getElem_mem _)
      validSpan := rfl }
  hasLiturgicalOrScripturalSource := rfl
  disposesToOpenReception := true

/--
@provenance ccc_id=164 span=0..452 register=R4_PASTORAL
Verified `LiturgicalPrayerAnchor` for `CCC 164` from `FormalCCC.Structure.p1Chunk03`.
-/
def adjLiturgicalAnchor_164 : LiturgicalPrayerAnchor where
  anchor :=
    { node := p1Chunk03[13]'(by decide)
      span := { cccId := 164, spanStart := 0, spanEnd := 452, register := .R4_PASTORAL }
      isPastoral := rfl
      validNode := List.all_eq_true.mp p1Chunk03_valid _ (List.getElem_mem _)
      validSpan := rfl }
  hasLiturgicalOrScripturalSource := rfl
  disposesToOpenReception := true

/--
@provenance ccc_id=165 span=0..533 register=R4_PASTORAL
Verified `LiturgicalPrayerAnchor` for `CCC 165` from `FormalCCC.Structure.p1Chunk03`.
-/
def adjLiturgicalAnchor_165 : LiturgicalPrayerAnchor where
  anchor :=
    { node := p1Chunk03[14]'(by decide)
      span := { cccId := 165, spanStart := 0, spanEnd := 533, register := .R4_PASTORAL }
      isPastoral := rfl
      validNode := List.all_eq_true.mp p1Chunk03_valid _ (List.getElem_mem _)
      validSpan := rfl }
  hasLiturgicalOrScripturalSource := rfl
  disposesToOpenReception := true

/--
@provenance ccc_id=147 span=0..303 register=R4_PASTORAL
@provenance ccc_id=164 span=0..452 register=R4_PASTORAL
@provenance ccc_id=165 span=0..533 register=R4_PASTORAL
Non-vacuous verification of all three `R4_PASTORAL` anchors in `P1_06_ResponseOfFaith`.
-/
theorem adjudicated_response_pastoral_anchors_verified :
    adjLiturgicalAnchor_147.anchor.node.cccId = 147 ∧
    adjLiturgicalAnchor_164.anchor.node.cccId = 164 ∧
    adjLiturgicalAnchor_165.anchor.node.cccId = 165 ∧
    adjLiturgicalAnchor_147.anchor.node.cccId ≠ adjLiturgicalAnchor_164.anchor.node.cccId ∧
    adjLiturgicalAnchor_164.anchor.node.cccId ≠ adjLiturgicalAnchor_165.anchor.node.cccId ∧
    adjLiturgicalAnchor_147.anchor.span.spanEnd ≤ adjLiturgicalAnchor_147.anchor.node.charLength ∧
    adjLiturgicalAnchor_164.anchor.span.spanEnd ≤ adjLiturgicalAnchor_164.anchor.node.charLength ∧
    adjLiturgicalAnchor_165.anchor.span.spanEnd ≤ adjLiturgicalAnchor_165.anchor.node.charLength ∧
    adjLiturgicalAnchor_147.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_164.disposesToOpenReception = true ∧
    adjLiturgicalAnchor_165.disposesToOpenReception = true :=
  ⟨rfl, rfl, rfl, by decide, by decide,
   adjLiturgicalAnchor_147.anchor.span_bounded.2,
   adjLiturgicalAnchor_164.anchor.span_bounded.2,
   adjLiturgicalAnchor_165.anchor.span_bounded.2,
   rfl, rfl, rfl⟩

/-! ## Section 2: Frozen Canonical Structures (`CanonicalResponseOfFaithModel`, `CanonicalResponseOfFaithBody`, `ResponseOfFaithInBriefPredicates`) -/

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=143 span=0..233 register=R3_DEONTIC
@provenance ccc_id=144 span=0..300 register=R3_DEONTIC
@provenance ccc_id=145 span=0..468 register=R3_DEONTIC
@provenance ccc_id=146 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=148 span=0..502 register=R3_DEONTIC
@provenance ccc_id=149 span=0..242 register=R3_DEONTIC
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=151 span=0..530 register=R1_ONTOLOGY
@provenance ccc_id=152 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=154 span=0..706 register=R3_DEONTIC
@provenance ccc_id=155 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=156 span=0..790 register=R1_ONTOLOGY
@provenance ccc_id=157 span=0..361 register=R1_ONTOLOGY
@provenance ccc_id=158 span=0..778 register=R1_ONTOLOGY
@provenance ccc_id=159 span=0..766 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=161 span=0..349 register=R1_ONTOLOGY
@provenance ccc_id=162 span=0..499 register=R3_DEONTIC
@provenance ccc_id=163 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=166 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=167 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
@provenance ccc_id=169 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=170 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=171 span=0..465 register=R1_ONTOLOGY
@provenance ccc_id=172 span=0..318 register=R1_ONTOLOGY
@provenance ccc_id=173 span=0..416 register=R1_ONTOLOGY
@provenance ccc_id=174 span=0..441 register=R1_ONTOLOGY
@provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY
Canonical adjudicated semantic model for `P1_06_ResponseOfFaith` (`CCC 142..184`)
uniting Track A and Track B carriers, Kernel foundations, and `R4_PASTORAL` anchors,
while keeping uncovered *In Brief* bridge targets (`IP-1120 .. IP-1127`) unassumed.
-/
structure CanonicalResponseOfFaithModel : Type 1 where
  -- Kernel foundations
  analogical : AnalogicalPredicationSystem
  trinity : TrinitarianOntology
  grace : GraceGift
  life : SupernaturalLife
  freedom : HumanFreedom
  faithIntention : VoluntaryIntention
  cooperation : GraceFreeWillCooperation
  conscience : ConscienceJudgment
  ecclesial : EcclesialCommunion
  creator : CreatorDomain
  creature : CreatureDomain
  divineTarget : DomainSubject
  creatureTarget : DomainSubject
  baptismForm : SacramentalForm
  -- Pastoral anchors (`147, 164, 165`)
  pastoral147 : LiturgicalPrayerAnchor
  pastoral164 : LiturgicalPrayerAnchor
  pastoral165 : LiturgicalPrayerAnchor
  -- Distinct typed carriers
  FaithTargetKind : Type
  godTarget : FaithTargetKind
  creatureOnlyTarget : FaithTargetKind
  targetDomainOf : FaithTargetKind → FaithObjectCategory
  WitnessRole : Type
  abrahamWitness : WitnessRole
  maryWitness : WitnessRole
  TruthClaim : Type
  naturalTruth : TruthClaim
  revealedTruth : TruthClaim
  -- Domain predicates
  godEntity : analogical.Entity
  creatureEntity : analogical.Entity
  absoluteSelfEntrustmentValid : analogical.Entity → Prop
  trueInNaturalReason : TruthClaim → Prop
  trueInRevealedFaith : TruthClaim → Prop
  -- Obedience & witness predicates (`142..149`)
  /-- @provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY -/
  divineLoveInvitesIntoCompany : Prop
  /-- @provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY -/
  faithIsAdequateHumanResponse : Prop
  /-- @provenance ccc_id=143 span=0..233 register=R3_DEONTIC -/
  fullSubmissionOfIntellectAndWill : Prop
  /-- @provenance ccc_id=143 span=0..233 register=R3_DEONTIC -/
  wholeBeingAssentsToGodRevealer : Prop
  /-- @provenance ccc_id=144 span=0..300 register=R3_DEONTIC -/
  obAudireFreelySubmitsToTruthItself : Prop
  /-- @provenance ccc_id=145 span=0..468 register=R3_DEONTIC -/
  abrahamDeparturePilgrimagePromiseSacrifice : Prop
  /-- @provenance ccc_id=146 span=0..298 register=R1_ONTOLOGY -/
  abrahamAssuranceOfHopedAndUnseen : Prop
  /-- @provenance ccc_id=146 span=0..298 register=R1_ONTOLOGY -/
  abrahamReckonedRighteousFatherOfAll : Prop
  /-- @provenance ccc_id=147 span=0..303 register=R4_PASTORAL -/
  otAncestorsPointToGraceInChrist : Prop
  /-- @provenance ccc_id=148 span=0..502 register=R3_DEONTIC -/
  maryFiatPerfectEmbodiment : Prop
  /-- @provenance ccc_id=149 span=0..242 register=R3_DEONTIC -/
  maryFaithUnwaveringUntilCross : Prop
  -- Trinitarian adherence & grace-freedom synergy (`150..155`)
  /-- @provenance ccc_id=150 span=0..426 register=R3_DEONTIC -/
  personalAdherenceToGodInseparableFromWholeRevealedTruthAssent : Prop
  /-- @provenance ccc_id=150 span=0..426 register=R3_DEONTIC -/
  justToEntrustWhollyToGod : Prop
  /-- @provenance ccc_id=150 span=0..426 register=R3_DEONTIC -/
  futileAndFalseAbsoluteFaithInCreature : Prop
  /-- @provenance ccc_id=151 span=0..530 register=R1_ONTOLOGY -/
  believingGodInseparableFromSonIncarnate : Prop
  /-- @provenance ccc_id=151 span=0..530 register=R1_ONTOLOGY -/
  sonAloneKnowsAndRevealsFather : Prop
  /-- @provenance ccc_id=152 span=0..477 register=R1_ONTOLOGY -/
  believingSonRequiresSharingHolySpirit : Prop
  /-- @provenance ccc_id=152 span=0..477 register=R1_ONTOLOGY -/
  churchConfessesOneGodFatherSonSpirit : Prop
  /-- @provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY -/
  prevenientGraceAndInteriorSpiritHelpsRequired : Prop
  /-- @provenance ccc_id=154 span=0..706 register=R3_DEONTIC -/
  authenticallyHumanActFittingDignity : Prop
  /-- @provenance ccc_id=154 span=0..706 register=R3_DEONTIC -/
  interpersonalTrustAnalogySupportsDignity : Prop
  /-- @provenance ccc_id=155 span=0..187 register=R1_ONTOLOGY -/
  intellectAssentsByWillMovedThroughGrace : Prop
  -- Credibility, certainty, reason harmony, and perseverance (`156..165`)
  /-- @provenance ccc_id=156 span=0..790 register=R1_ONTOLOGY -/
  motiveIsAuthorityOfNonDeceivingGod : Prop
  /-- @provenance ccc_id=156 span=0..790 register=R1_ONTOLOGY -/
  externalMotivesOfCredibilityJoined : MotiveOfCredibilityKind → Prop
  /-- @provenance ccc_id=156 span=0..790 register=R1_ONTOLOGY -/
  assentNotBlindImpulse : Prop
  /-- @provenance ccc_id=157 span=0..361 register=R1_ONTOLOGY -/
  certaintyExceedsHumanKnowledge : Prop
  /-- @provenance ccc_id=157 span=0..361 register=R1_ONTOLOGY -/
  difficultiesDoNotEqualDoubt : Prop
  /-- @provenance ccc_id=158 span=0..778 register=R1_ONTOLOGY -/
  faithSeeksUnderstandingPerfectedBySpirit : Prop
  /-- @provenance ccc_id=159 span=0..766 register=R1_ONTOLOGY -/
  methodicalMoralScienceHarmonizesWithFaith : Prop
  /-- @provenance ccc_id=160 span=0..654 register=R3_DEONTIC -/
  actOfFaithIntrinsicallyFreeNoCoercion : Prop
  /-- @provenance ccc_id=161 span=0..349 register=R1_ONTOLOGY -/
  faithNecessaryForJustificationAndEternalLife : Prop
  /-- @provenance ccc_id=162 span=0..499 register=R3_DEONTIC -/
  giftCanBeLostViaRejectedConscience : Prop
  /-- @provenance ccc_id=162 span=0..499 register=R3_DEONTIC -/
  perseveresByWordPrayerCharityAndHope : Prop
  /-- @provenance ccc_id=163 span=0..402 register=R1_ONTOLOGY -/
  foretasteOfBeatificVisionFaceToFace : Prop
  /-- @provenance ccc_id=164 span=0..452 register=R4_PASTORAL -/
  pilgrimDarkTrialOfEvilAndSuffering : Prop
  /-- @provenance ccc_id=165 span=0..533 register=R4_PASTORAL -/
  cloudOfWitnessesSustainsPerseverance : Prop
  -- Ecclesial "We believe" matrix (`166..175`)
  /-- @provenance ccc_id=166 span=0..611 register=R1_ONTOLOGY -/
  personalYetNonIsolatedChainOfBelievers : Prop
  /-- @provenance ccc_id=167 span=0..433 register=R2_SACRAMENTAL -/
  creedConfessionsTaughtByMotherChurch : CreedConfessionForm → Prop
  /-- @provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL -/
  churchBelievesFirstAndSustainsViaBaptism : Prop
  /-- @provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL -/
  baptismImpartsFaithAndNewLife : Prop
  /-- @provenance ccc_id=169 span=0..298 register=R1_ONTOLOGY -/
  salvationFromGodAloneChurchIsMotherAndTeacher : Prop
  /-- @provenance ccc_id=169 span=0..298 register=R1_ONTOLOGY -/
  believeChurchAsMotherNotAuthorOfSalvation : Prop
  /-- @provenance ccc_id=170 span=0..432 register=R1_ONTOLOGY -/
  faithTerminatesInRealitiesNotBareFormulas : Prop
  /-- @provenance ccc_id=170 span=0..432 register=R1_ONTOLOGY -/
  formulasExpressTransmitCelebrateFaith : Prop
  /-- @provenance ccc_id=171 span=0..465 register=R1_ONTOLOGY -/
  churchGuardsDepositAndTeachesFaithLanguage : Prop
  /-- @provenance ccc_id=172 span=0..318 register=R1_ONTOLOGY -/
  oneFaithOneLordOneBaptismAcrossNations : Prop
  /-- @provenance ccc_id=173 span=0..416 register=R1_ONTOLOGY -/
  irenaeusSingleHouseOneSoulOneMouth : Prop
  /-- @provenance ccc_id=174 span=0..441 register=R1_ONTOLOGY -/
  traditionContentIdenticalAcrossLanguages : Prop
  /-- @provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY -/
  spiritConstantlyRenewsDepositAndVessel : Prop
  -- Unassumed *In Brief* bridge target predicates (`176..178, 180..184`)
  /-- @provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY -/
  revelationMadeThroughDeedsAndWords : Prop
  /-- @provenance ccc_id=177 span=0..137 register=R1_ONTOLOGY -/
  twofoldReferenceToWitnessingPersonAndTruth : Prop
  /-- @provenance ccc_id=178 span=0..75 register=R3_DEONTIC -/
  deonticProhibitionBelieveOnlyTriuneGod : Prop
  /-- @provenance ccc_id=180 span=0..97 register=R3_DEONTIC -/
  consciousHumanActMatchingDignity : Prop
  /-- @provenance ccc_id=181 span=0..258 register=R2_SACRAMENTAL -/
  cyprianGodAsFatherRequiresChurchAsMother : Prop
  /-- @provenance ccc_id=182 span=0..167 register=R1_ONTOLOGY -/
  believeAllWrittenOrHandedDownProposedByChurch : Prop
  /-- @provenance ccc_id=183 span=0..166 register=R1_ONTOLOGY -/
  mk16_16BelieveAndBaptizedSavedOrCondemned : Prop
  /-- @provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY -/
  aquinasForetasteOfBlessedKnowledge : Prop

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=154 span=0..706 register=R3_DEONTIC
@provenance ccc_id=155 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
@provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY
Adjudicated Body doctrine structure scoped strictly to `CCC 142..175` without
smuggling uncovered *In Brief* bridge lemmas (`IP-1120 .. IP-1127`).
-/
structure CanonicalResponseOfFaithBody (M : CanonicalResponseOfFaithModel) : Prop where
  -- Obedience & exemplars (`142..149`)
  divineFriendshipInvitation :
    M.divineLoveInvitesIntoCompany ∧ M.faithIsAdequateHumanResponse
  obedienceOfFaithSubmission :
    M.fullSubmissionOfIntellectAndWill ∧ M.wholeBeingAssentsToGodRevealer
  obAudireTruthGuarantee : M.obAudireFreelySubmitsToTruthItself
  abrahamWitness :
    M.abrahamDeparturePilgrimagePromiseSacrifice ∧
    M.abrahamAssuranceOfHopedAndUnseen ∧
    M.abrahamReckonedRighteousFatherOfAll
  maryWitness :
    M.maryFiatPerfectEmbodiment ∧ M.maryFaithUnwaveringUntilCross
  exemplarsDistinct :
    M.abrahamWitness ≠ M.maryWitness ∧
    FaithExemplar.abrahamFatherOfBelievers ≠ FaithExemplar.virginMaryPurestRealization
  otAncestorsPointToChrist : M.otAncestorsPointToGraceInChrist
  -- Trinitarian adherence & anti-idolatry (`150..152`)
  godIsCreator : M.analogical.isCreator M.godEntity
  creatureIsCreature : M.analogical.isCreature M.creatureEntity
  targetsDistinct : M.godTarget ≠ M.creatureOnlyTarget
  personalAdherenceAndTruthAssent :
    M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent ∧
    M.justToEntrustWhollyToGod ∧
    M.futileAndFalseAbsoluteFaithInCreature ∧
    M.divineTarget = .divine M.creator ∧
    M.creatureTarget = .creature M.creature ∧
    M.targetDomainOf M.godTarget = .triuneGodCreator ∧
    M.targetDomainOf M.creatureOnlyTarget = .finiteCreatureOrInstrument
  whollyTrustingGodIsRightAndJust : M.absoluteSelfEntrustmentValid M.godEntity
  absoluteFaithInCreatureFutileAndFalse :
    ∀ e : M.analogical.Entity, M.analogical.isCreature e → ¬ M.absoluteSelfEntrustmentValid e
  christologicalMediation :
    M.believingGodInseparableFromSonIncarnate ∧ M.sonAloneKnowsAndRevealsFather
  pneumatologicalAndTrinitarianUnity :
    M.believingSonRequiresSharingHolySpirit ∧
    M.churchConfessesOneGodFatherSonSpirit ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.trinity.ousiaOf M.trinity.father = M.trinity.ousiaOf M.trinity.son ∧
    M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.holySpirit
  -- Grace, freedom, and intellect-will synergy (`153..155, 160, 162`)
  faithInfusedSupernaturalGift :
    M.life.grace = M.grace ∧
    M.life.faith = true ∧
    M.grace.gratuitouslyGiven = true ∧
    M.grace.actualGrace = true ∧
    M.cooperation.precedingDivineInitiative = true ∧
    M.prevenientGraceAndInteriorSpiritHelpsRequired
  authenticallyHumanFreeAndReasonableAct :
    M.freedom.isAuthenticExercise = true ∧
    M.freedom.hasReasonAndWill = true ∧
    M.freedom.freeConsent = true ∧
    M.authenticallyHumanActFittingDignity ∧
    M.interpersonalTrustAnalogySupportsDignity
  intellectWillGraceCooperation :
    M.faithIntention.isDeliberate = true ∧
    M.faithIntention.allEndsGood = true ∧
    M.cooperation.grace = M.grace ∧
    M.cooperation.freedom = M.freedom ∧
    M.cooperation.isAuthenticMerit = true ∧
    M.intellectAssentsByWillMovedThroughGrace
  nobodyForcedBoundInConscienceNotCoerced :
    M.freedom.coercedOrCompelled = false ∧
    M.conscience.followsJudgmentInGoodFaith = true ∧
    M.actOfFaithIntrinsicallyFreeNoCoercion
  defectibilityAndPerseverance :
    M.giftCanBeLostViaRejectedConscience ∧
    M.perseveresByWordPrayerCharityAndHope ∧
    M.life.charity = true ∧ M.life.hope = true
  -- Credibility, certainty, science harmony, salvation, beatific foretaste (`156..159, 161, 163`)
  credibilityAndDivineAuthority :
    M.motiveIsAuthorityOfNonDeceivingGod ∧
    M.assentNotBlindImpulse ∧
    (∀ k : MotiveOfCredibilityKind, M.externalMotivesOfCredibilityJoined k)
  certaintySurpassesNaturalKnowledge :
    M.certaintyExceedsHumanKnowledge ∧ M.difficultiesDoNotEqualDoubt
  fidesQuaerensIntellectum : M.faithSeeksUnderstandingPerfectedBySpirit
  faithScienceHarmony :
    (∀ c : M.TruthClaim, ¬ (M.trueInNaturalReason c ∧ ¬ M.trueInNaturalReason c) ∧
      (M.trueInRevealedFaith c → ¬ M.trueInNaturalReason c → False)) ∧
    M.methodicalMoralScienceHarmonizesWithFaith
  salvationNecessity : M.faithNecessaryForJustificationAndEternalLife
  beatificForetaste : M.foretasteOfBeatificVisionFaceToFace
  pilgrimTrialAndCloudOfWitnesses :
    M.pilgrimDarkTrialOfEvilAndSuffering ∧ M.cloudOfWitnessesSustainsPerseverance
  -- Ecclesial "We believe" matrix (`166..175`)
  nonSolitaryChainOfBelievers : M.personalYetNonIsolatedChainOfBelievers
  personalAndEcclesialCreeds :
    (CredalSubjectMode.personalBaptismalIBelieve ≠ CredalSubjectMode.conciliarLiturgicalWeBelieve) ∧
    (∀ f : CreedConfessionForm, M.creedConfessionsTaughtByMotherChurch f)
  churchBelievesFirstAndBaptizes :
    M.baptismForm.kind = .baptism ∧
    M.baptismForm.isProperForm = true ∧
    M.baptismForm.trinitarianInvocation = true ∧
    M.churchBelievesFirstAndSustainsViaBaptism ∧
    M.baptismImpartsFaithAndNewLife
  godAloneSalvationAuthor :
    M.salvationFromGodAloneChurchIsMotherAndTeacher ∧
    M.believeChurchAsMotherNotAuthorOfSalvation
  realistSemanticsThroughFormulas :
    M.faithTerminatesInRealitiesNotBareFormulas ∧
    M.formulasExpressTransmitCelebrateFaith
  pillarAndBulwarkOfTruth :
    M.churchGuardsDepositAndTeachesFaithLanguage ∧
    M.ecclesial.isCanonical = true
  unityAcrossCultures :
    M.oneFaithOneLordOneBaptismAcrossNations ∧
    M.irenaeusSingleHouseOneSoulOneMouth ∧
    M.traditionContentIdenticalAcrossLanguages ∧
    M.spiritConstantlyRenewsDepositAndVessel
  -- Verified `3` `R4_PASTORAL` anchors (`147, 164, 165`)
  pastoralAnchorsExact :
    M.pastoral147.anchor.node.cccId = 147 ∧
    M.pastoral147.anchor.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral147.anchor.span.cccId = 147 ∧
    M.pastoral147.anchor.span.spanEnd = 303 ∧
    M.pastoral147.anchor.span.spanEnd ≤ M.pastoral147.anchor.node.charLength ∧
    M.pastoral147.disposesToOpenReception = true ∧
    M.pastoral164.anchor.node.cccId = 164 ∧
    M.pastoral164.anchor.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral164.anchor.span.cccId = 164 ∧
    M.pastoral164.anchor.span.spanEnd = 452 ∧
    M.pastoral164.anchor.span.spanEnd ≤ M.pastoral164.anchor.node.charLength ∧
    M.pastoral164.disposesToOpenReception = true ∧
    M.pastoral165.anchor.node.cccId = 165 ∧
    M.pastoral165.anchor.node.primaryRegister = .R4_PASTORAL ∧
    M.pastoral165.anchor.span.cccId = 165 ∧
    M.pastoral165.anchor.span.spanEnd = 533 ∧
    M.pastoral165.anchor.span.spanEnd ≤ M.pastoral165.anchor.node.charLength ∧
    M.pastoral165.disposesToOpenReception = true

/-! ## Section 3: Locked *In Brief* Target Predicates (`CCC 176..184`) -/

/-- @provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY -/
def InBrief176 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent ∧
  M.fullSubmissionOfIntellectAndWill ∧
  M.revelationMadeThroughDeedsAndWords

/-- @provenance ccc_id=177 span=0..137 register=R1_ONTOLOGY -/
def InBrief177 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent ∧
  M.motiveIsAuthorityOfNonDeceivingGod ∧
  M.twofoldReferenceToWitnessingPersonAndTruth

/-- @provenance ccc_id=178 span=0..75 register=R3_DEONTIC -/
def InBrief178 (M : CanonicalResponseOfFaithModel) : Prop :=
  (∀ e : M.analogical.Entity, M.analogical.isCreature e → ¬ M.absoluteSelfEntrustmentValid e) ∧
  M.absoluteSelfEntrustmentValid M.godEntity ∧
  M.justToEntrustWhollyToGod ∧
  M.futileAndFalseAbsoluteFaithInCreature ∧
  M.believingGodInseparableFromSonIncarnate ∧
  M.believingSonRequiresSharingHolySpirit ∧
  M.churchConfessesOneGodFatherSonSpirit ∧
  M.salvationFromGodAloneChurchIsMotherAndTeacher ∧
  M.deonticProhibitionBelieveOnlyTriuneGod

/-- @provenance ccc_id=179 span=0..108 register=R1_ONTOLOGY -/
def InBrief179 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.life.faith = true ∧
  M.grace.gratuitouslyGiven = true ∧
  M.grace.actualGrace = true ∧
  M.cooperation.precedingDivineInitiative = true

/-- @provenance ccc_id=180 span=0..97 register=R3_DEONTIC -/
def InBrief180 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.faithIntention.isDeliberate = true ∧
  M.freedom.isAuthenticExercise = true ∧
  M.freedom.coercedOrCompelled = false ∧
  M.authenticallyHumanActFittingDignity ∧
  M.actOfFaithIntrinsicallyFreeNoCoercion ∧
  M.consciousHumanActMatchingDignity

/-- @provenance ccc_id=181 span=0..258 register=R2_SACRAMENTAL -/
def InBrief181 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.personalYetNonIsolatedChainOfBelievers ∧
  M.churchBelievesFirstAndSustainsViaBaptism ∧
  M.creedConfessionsTaughtByMotherChurch .personalApostlesCreed ∧
  M.creedConfessionsTaughtByMotherChurch .liturgicalNiceneCreed ∧
  M.salvationFromGodAloneChurchIsMotherAndTeacher ∧
  M.cyprianGodAsFatherRequiresChurchAsMother

/-- @provenance ccc_id=182 span=0..167 register=R1_ONTOLOGY -/
def InBrief182 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent ∧
  M.churchGuardsDepositAndTeachesFaithLanguage ∧
  M.believeAllWrittenOrHandedDownProposedByChurch

/-- @provenance ccc_id=183 span=0..166 register=R1_ONTOLOGY -/
def InBrief183 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.faithNecessaryForJustificationAndEternalLife ∧
  M.mk16_16BelieveAndBaptizedSavedOrCondemned

/-- @provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY -/
def InBrief184 (M : CanonicalResponseOfFaithModel) : Prop :=
  M.foretasteOfBeatificVisionFaceToFace ∧
  M.aquinasForetasteOfBlessedKnowledge

/--
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=177 span=0..137 register=R1_ONTOLOGY
@provenance ccc_id=178 span=0..75 register=R3_DEONTIC
@provenance ccc_id=179 span=0..108 register=R1_ONTOLOGY
@provenance ccc_id=180 span=0..97 register=R3_DEONTIC
@provenance ccc_id=181 span=0..258 register=R2_SACRAMENTAL
@provenance ccc_id=182 span=0..167 register=R1_ONTOLOGY
@provenance ccc_id=183 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Locked *In Brief* bundle (`B05*`: `CCC 176..184`) for `P1_06_ResponseOfFaith`.
-/
structure ResponseOfFaithInBriefPredicates (M : CanonicalResponseOfFaithModel) : Prop where
  ib176 : InBrief176 M
  ib177 : InBrief177 M
  ib178 : InBrief178 M
  ib179 : InBrief179 M
  ib180 : InBrief180 M
  ib181 : InBrief181 M
  ib182 : InBrief182 M
  ib183 : InBrief183 M
  ib184 : InBrief184 M

/-! ## Section 4: Guardrail Theorems (Anti-Pelagianism, Anti-Coercion, Anti-Idolatry, Trinitarian Coherence) -/

/--
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=154 span=0..706 register=R3_DEONTIC
@provenance ccc_id=155 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=159 span=0..766 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=162 span=0..499 register=R3_DEONTIC
Anti-Pelagian, anti-coercion, and anti-fideism guardrail theorem grounded on
`Kernel.Ontology.authentic_merit_requires_grace_and_freedom`.
-/
theorem adjudicated_antiPelagian_antiCoercion_antiFideism
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    M.grace.gratuitouslyGiven = true ∧
    M.grace.actualGrace = true ∧
    M.freedom.freeConsent = true ∧
    M.freedom.coercedOrCompelled = false ∧
    M.actOfFaithIntrinsicallyFreeNoCoercion ∧
    M.methodicalMoralScienceHarmonizesWithFaith ∧
    M.giftCanBeLostViaRejectedConscience := by
  have hcoop := authentic_merit_requires_grace_and_freedom M.cooperation
    hBody.intellectWillGraceCooperation.2.2.2.2.1
  rw [hBody.intellectWillGraceCooperation.2.2.1,
      hBody.intellectWillGraceCooperation.2.2.2.1] at hcoop
  exact ⟨hcoop.1,
    hBody.faithInfusedSupernaturalGift.2.2.2.1,
    hcoop.2,
    hBody.nobodyForcedBoundInConscienceNotCoerced.1,
    hBody.nobodyForcedBoundInConscienceNotCoerced.2.2,
    hBody.faithScienceHarmony.2,
    hBody.defectibilityAndPerseverance.1⟩

/--
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=169 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=171 span=0..465 register=R1_ONTOLOGY
Blocks idolatrous faith in creatures and ecclesiolatry while preserving ecclesial
*subsistit in* fullness (`Kernel.CreedExt.subsistitIn_preserves_fullness_and_outside_elements`).
-/
theorem adjudicated_blocks_creature_faith_and_ecclesiolatry
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    M.godEntity ≠ M.creatureEntity ∧
    M.divineTarget ≠ M.creatureTarget ∧
    M.godTarget ≠ M.creatureOnlyTarget ∧
    ¬ M.absoluteSelfEntrustmentValid M.creatureEntity ∧
    M.salvationFromGodAloneChurchIsMotherAndTeacher ∧
    M.ecclesial.catholicChurch ≠ M.ecclesial.separatedCommunity := by
  have hEccl := subsistitIn_preserves_fullness_and_outside_elements M.ecclesial
  refine ⟨analogical_separates_creator_and_creature M.analogical
      hBody.godIsCreator hBody.creatureIsCreature,
    ?_,
    hBody.targetsDistinct,
    hBody.absoluteFaithInCreatureFutileAndFalse M.creatureEntity hBody.creatureIsCreature,
    hBody.godAloneSalvationAuthor.1,
    hEccl.2.2.2⟩
  rw [hBody.personalAdherenceAndTruthAssent.2.2.2.1,
      hBody.personalAdherenceAndTruthAssent.2.2.2.2.1]
  exact creator_ne_creature M.creator M.creature

/--
@provenance ccc_id=152 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=167 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
@provenance ccc_id=170 span=0..432 register=R1_ONTOLOGY
Cross-register coherence uniting Trinitarian non-collapse, baptismal form,
and personal/conciliar creedal voicing.
-/
theorem adjudicated_ecclesial_sacramental_and_trinitarian_coherence
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    ¬ (∀ x y : M.trinity.DivineHypostasis, x = y) ∧
    M.baptismForm.kind = .baptism ∧
    M.baptismForm.isProperForm = true ∧
    M.baptismForm.trinitarianInvocation = true ∧
    M.creedConfessionsTaughtByMotherChurch .personalApostlesCreed ∧
    M.creedConfessionsTaughtByMotherChurch .liturgicalNiceneCreed ∧
    M.faithTerminatesInRealitiesNotBareFormulas :=
  ⟨hBody.pneumatologicalAndTrinitarianUnity.2.2.1,
   hBody.pneumatologicalAndTrinitarianUnity.2.2.2.1,
   no_hypostasis_one_element_collapse M.trinity,
   hBody.churchBelievesFirstAndBaptizes.1,
   hBody.churchBelievesFirstAndBaptizes.2.1,
   hBody.churchBelievesFirstAndBaptizes.2.2.1,
   hBody.personalAndEcclesialCreeds.2 .personalApostlesCreed,
   hBody.personalAndEcclesialCreeds.2 .liturgicalNiceneCreed,
   hBody.realistSemanticsThroughFormulas.1⟩

/-! ## Section 5: Direct and Bridge-Parameterized *In Brief* Entailments (`IP-1120 .. IP-1127`) -/

/--
@provenance ccc_id=153 span=0..539 register=R1_ONTOLOGY
@provenance ccc_id=179 span=0..108 register=R1_ONTOLOGY
Direct zero-bridge entailment of `InBrief179` from `CCC 153` (`100%` aligned across Track A and B).
-/
theorem body_directly_entails_inBrief179
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    InBrief179 M :=
  ⟨hBody.faithInfusedSupernaturalGift.2.1,
   hBody.faithInfusedSupernaturalGift.2.2.1,
   hBody.faithInfusedSupernaturalGift.2.2.2.1,
   hBody.faithInfusedSupernaturalGift.2.2.2.2.1⟩

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=143 span=0..233 register=R3_DEONTIC
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=155 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
Entailment of `InBrief176` explicitly isolating `IP-1120` (`IP1120_DeedsAndWordsDisclosureBridge`).
-/
theorem body_entails_inBrief176
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1120 : IP1120_DeedsAndWordsDisclosureBridge
      M.divineLoveInvitesIntoCompany
      M.wholeBeingAssentsToGodRevealer
      M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
      M.intellectAssentsByWillMovedThroughGrace
      M.revelationMadeThroughDeedsAndWords) :
    InBrief176 M :=
  ⟨hBody.personalAdherenceAndTruthAssent.1,
   hBody.obedienceOfFaithSubmission.1,
   hip1120.selfDisclosureEnactedThroughDeedsAndWords
     hBody.divineFriendshipInvitation.1
     hBody.obedienceOfFaithSubmission.2
     hBody.personalAdherenceAndTruthAssent.1
     hBody.intellectWillGraceCooperation.2.2.2.2.2⟩

/--
@provenance ccc_id=144 span=0..300 register=R3_DEONTIC
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=156 span=0..790 register=R1_ONTOLOGY
@provenance ccc_id=177 span=0..137 register=R1_ONTOLOGY
Entailment of `InBrief177` explicitly isolating `IP-1121` (`IP1121_WitnessTrustReferenceBridge`).
-/
theorem body_entails_inBrief177
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1121 : IP1121_WitnessTrustReferenceBridge
      M.obAudireFreelySubmitsToTruthItself
      M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
      M.motiveIsAuthorityOfNonDeceivingGod
      M.twofoldReferenceToWitnessingPersonAndTruth) :
    InBrief177 M :=
  ⟨hBody.personalAdherenceAndTruthAssent.1,
   hBody.credibilityAndDivineAuthority.1,
   hip1121.testimonialTrustMediatesTruthAssent
     hBody.obAudireTruthGuarantee
     hBody.personalAdherenceAndTruthAssent.1
     hBody.credibilityAndDivineAuthority.1⟩

/--
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=151 span=0..530 register=R1_ONTOLOGY
@provenance ccc_id=152 span=0..477 register=R1_ONTOLOGY
@provenance ccc_id=169 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=178 span=0..75 register=R3_DEONTIC
Entailment of `InBrief178` explicitly isolating `IP-1122` (`IP1122_ExclusivelyTriuneBeliefDutyBridge`).
-/
theorem body_entails_inBrief178
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1122 : IP1122_ExclusivelyTriuneBeliefDutyBridge
      M.justToEntrustWhollyToGod
      M.futileAndFalseAbsoluteFaithInCreature
      M.believingGodInseparableFromSonIncarnate
      M.believingSonRequiresSharingHolySpirit
      M.churchConfessesOneGodFatherSonSpirit
      M.salvationFromGodAloneChurchIsMotherAndTeacher
      M.deonticProhibitionBelieveOnlyTriuneGod) :
    InBrief178 M :=
  ⟨hBody.absoluteFaithInCreatureFutileAndFalse,
   hBody.whollyTrustingGodIsRightAndJust,
   hBody.personalAdherenceAndTruthAssent.2.1,
   hBody.personalAdherenceAndTruthAssent.2.2.1,
   hBody.christologicalMediation.1,
   hBody.pneumatologicalAndTrinitarianUnity.1,
   hBody.pneumatologicalAndTrinitarianUnity.2.1,
   hBody.godAloneSalvationAuthor.1,
   hip1122.triuneConfessionAndCreatureProhibitionYieldDuty
     hBody.personalAdherenceAndTruthAssent.2.1
     hBody.personalAdherenceAndTruthAssent.2.2.1
     hBody.christologicalMediation.1
     hBody.pneumatologicalAndTrinitarianUnity.1
     hBody.pneumatologicalAndTrinitarianUnity.2.1
     hBody.godAloneSalvationAuthor.1⟩

/--
@provenance ccc_id=154 span=0..706 register=R3_DEONTIC
@provenance ccc_id=155 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=160 span=0..654 register=R3_DEONTIC
@provenance ccc_id=180 span=0..97 register=R3_DEONTIC
Entailment of `InBrief180` explicitly isolating `IP-1123` (`IP1123_ConsciousDignityActBridge`).
-/
theorem body_entails_inBrief180
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1123 : IP1123_ConsciousDignityActBridge
      M.freedom M.faithIntention
      M.authenticallyHumanActFittingDignity
      M.actOfFaithIntrinsicallyFreeNoCoercion
      M.consciousHumanActMatchingDignity) :
    InBrief180 M :=
  ⟨hBody.intellectWillGraceCooperation.1,
   hBody.authenticallyHumanFreeAndReasonableAct.1,
   hBody.nobodyForcedBoundInConscienceNotCoerced.1,
   hBody.authenticallyHumanFreeAndReasonableAct.2.2.2.1,
   hBody.nobodyForcedBoundInConscienceNotCoerced.2.2,
   hip1123.deliberateUncoercedActIsConsciousDignity
     hBody.authenticallyHumanFreeAndReasonableAct.1
     hBody.nobodyForcedBoundInConscienceNotCoerced.1
     hBody.intellectWillGraceCooperation.1
     hBody.authenticallyHumanFreeAndReasonableAct.2.2.2.1
     hBody.nobodyForcedBoundInConscienceNotCoerced.2.2⟩

/--
@provenance ccc_id=166 span=0..611 register=R1_ONTOLOGY
@provenance ccc_id=167 span=0..433 register=R2_SACRAMENTAL
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
@provenance ccc_id=169 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=181 span=0..258 register=R2_SACRAMENTAL
Entailment of `InBrief181` explicitly isolating `IP-1124` (`IP1124_CyprianEcclesialMaternityBridge`).
-/
theorem body_entails_inBrief181
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1124 : IP1124_CyprianEcclesialMaternityBridge
      M.personalYetNonIsolatedChainOfBelievers
      M.churchBelievesFirstAndSustainsViaBaptism
      M.salvationFromGodAloneChurchIsMotherAndTeacher
      M.cyprianGodAsFatherRequiresChurchAsMother) :
    InBrief181 M :=
  ⟨hBody.nonSolitaryChainOfBelievers,
   hBody.churchBelievesFirstAndBaptizes.2.2.2.1,
   hBody.personalAndEcclesialCreeds.2 .personalApostlesCreed,
   hBody.personalAndEcclesialCreeds.2 .liturgicalNiceneCreed,
   hBody.godAloneSalvationAuthor.1,
   hip1124.ecclesialMaternityConditionForDivinePaternity
     hBody.nonSolitaryChainOfBelievers
     hBody.churchBelievesFirstAndBaptizes.2.2.2.1
     hBody.godAloneSalvationAuthor.1⟩

/--
@provenance ccc_id=150 span=0..426 register=R3_DEONTIC
@provenance ccc_id=171 span=0..465 register=R1_ONTOLOGY
@provenance ccc_id=174 span=0..441 register=R1_ONTOLOGY
@provenance ccc_id=182 span=0..167 register=R1_ONTOLOGY
Entailment of `InBrief182` explicitly isolating `IP-1125` (`IP1125_DepositProposalCrossClusterBridge`).
-/
theorem body_entails_inBrief182
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1125 : IP1125_DepositProposalCrossClusterBridge
      M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
      M.churchGuardsDepositAndTeachesFaithLanguage
      M.traditionContentIdenticalAcrossLanguages
      M.believeAllWrittenOrHandedDownProposedByChurch) :
    InBrief182 M :=
  ⟨hBody.personalAdherenceAndTruthAssent.1,
   hBody.pillarAndBulwarkOfTruth.1,
   hip1125.guardedDepositCoversWrittenHandedDownProposed
     hBody.personalAdherenceAndTruthAssent.1
     hBody.pillarAndBulwarkOfTruth.1
     hBody.unityAcrossCultures.2.2.1⟩

/--
@provenance ccc_id=161 span=0..349 register=R1_ONTOLOGY
@provenance ccc_id=168 span=0..578 register=R2_SACRAMENTAL
@provenance ccc_id=183 span=0..166 register=R1_ONTOLOGY
Entailment of `InBrief183` explicitly isolating `IP-1126` (`IP1126_Mk16BaptismalSalvationBridge`).
-/
theorem body_entails_inBrief183
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1126 : IP1126_Mk16BaptismalSalvationBridge
      M.faithNecessaryForJustificationAndEternalLife
      M.baptismForm
      M.baptismImpartsFaithAndNewLife
      M.mk16_16BelieveAndBaptizedSavedOrCondemned) :
    InBrief183 M :=
  ⟨hBody.salvationNecessity,
   hip1126.faithNecessityWithBaptismYieldsMk16Clause
     hBody.salvationNecessity
     hBody.churchBelievesFirstAndBaptizes.1
     hBody.churchBelievesFirstAndBaptizes.2.1
     hBody.churchBelievesFirstAndBaptizes.2.2.1
     hBody.churchBelievesFirstAndBaptizes.2.2.2.2⟩

/--
@provenance ccc_id=163 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Entailment of `InBrief184` explicitly isolating `IP-1127` (`IP1127_AquinasBeatificKnowledgeBridge`).
-/
theorem body_entails_inBrief184
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1127 : IP1127_AquinasBeatificKnowledgeBridge
      M.foretasteOfBeatificVisionFaceToFace
      M.aquinasForetasteOfBlessedKnowledge) :
    InBrief184 M :=
  ⟨hBody.beatificForetaste,
   hip1127.beatificVisionForetasteYieldsBlessedKnowledge hBody.beatificForetaste⟩

/--
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Master *In Brief* entailment theorem proving `ResponseOfFaithInBriefPredicates M`
from `CanonicalResponseOfFaithBody M` plus explicit implicit premises `IP-1120 .. IP-1127`.
-/
theorem body_entails_response_inBrief
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1120 : IP1120_DeedsAndWordsDisclosureBridge
      M.divineLoveInvitesIntoCompany
      M.wholeBeingAssentsToGodRevealer
      M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
      M.intellectAssentsByWillMovedThroughGrace
      M.revelationMadeThroughDeedsAndWords)
    (hip1121 : IP1121_WitnessTrustReferenceBridge
      M.obAudireFreelySubmitsToTruthItself
      M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
      M.motiveIsAuthorityOfNonDeceivingGod
      M.twofoldReferenceToWitnessingPersonAndTruth)
    (hip1122 : IP1122_ExclusivelyTriuneBeliefDutyBridge
      M.justToEntrustWhollyToGod
      M.futileAndFalseAbsoluteFaithInCreature
      M.believingGodInseparableFromSonIncarnate
      M.believingSonRequiresSharingHolySpirit
      M.churchConfessesOneGodFatherSonSpirit
      M.salvationFromGodAloneChurchIsMotherAndTeacher
      M.deonticProhibitionBelieveOnlyTriuneGod)
    (hip1123 : IP1123_ConsciousDignityActBridge
      M.freedom M.faithIntention
      M.authenticallyHumanActFittingDignity
      M.actOfFaithIntrinsicallyFreeNoCoercion
      M.consciousHumanActMatchingDignity)
    (hip1124 : IP1124_CyprianEcclesialMaternityBridge
      M.personalYetNonIsolatedChainOfBelievers
      M.churchBelievesFirstAndSustainsViaBaptism
      M.salvationFromGodAloneChurchIsMotherAndTeacher
      M.cyprianGodAsFatherRequiresChurchAsMother)
    (hip1125 : IP1125_DepositProposalCrossClusterBridge
      M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
      M.churchGuardsDepositAndTeachesFaithLanguage
      M.traditionContentIdenticalAcrossLanguages
      M.believeAllWrittenOrHandedDownProposedByChurch)
    (hip1126 : IP1126_Mk16BaptismalSalvationBridge
      M.faithNecessaryForJustificationAndEternalLife
      M.baptismForm
      M.baptismImpartsFaithAndNewLife
      M.mk16_16BelieveAndBaptizedSavedOrCondemned)
    (hip1127 : IP1127_AquinasBeatificKnowledgeBridge
      M.foretasteOfBeatificVisionFaceToFace
      M.aquinasForetasteOfBlessedKnowledge) :
    ResponseOfFaithInBriefPredicates M :=
  { ib176 := body_entails_inBrief176 M hBody hip1120
    ib177 := body_entails_inBrief177 M hBody hip1121
    ib178 := body_entails_inBrief178 M hBody hip1122
    ib179 := body_directly_entails_inBrief179 M hBody
    ib180 := body_entails_inBrief180 M hBody hip1123
    ib181 := body_entails_inBrief181 M hBody hip1124
    ib182 := body_entails_inBrief182 M hBody hip1125
    ib183 := body_entails_inBrief183 M hBody hip1126
    ib184 := body_entails_inBrief184 M hBody hip1127 }

/-! ## Section 6: Dual-Blind Equivalence (`BlindA ↔ Canonical ↔ BlindB`) -/

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY
Project `(M, hBody)` directly into Blind Track A's `ResponseOfFaithBodyDoctrine`.
-/
def toBlindADoctrine
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    FormalCCC.BlindA.Pillar1.ResponseOfFaith.ResponseOfFaithBodyDoctrine :=
  { obedience :=
      { divineLoveInvitesIntoCompany := true
        faithIsAdequateHumanResponse := true
        fullSubmissionOfIntellectAndWill := true
        wholeBeingAssentsToGodRevealer := true
        obAudireFreelySubmitsToTruthItself := true
        abrahamDeparturePilgrimagePromiseSacrifice := true
        abrahamAssuranceOfHopedAndUnseen := true
        abrahamReckonedRighteousFatherOfAll := true
        maryFiatPerfectEmbodiment := true
        maryFaithUnwaveringUntilCross := true
        exemplarsDistinct := hBody.exemplarsDistinct.2 }
    trinitarian :=
      { analogical := M.analogical
        trinity := M.trinity
        godEntity := M.godEntity
        creatureEntity := M.creatureEntity
        godIsCreator := hBody.godIsCreator
        creatureIsCreature := hBody.creatureIsCreature
        absoluteSelfEntrustmentValid := M.absoluteSelfEntrustmentValid
        personalAdherenceAndTruthAssentInseparable := true
        whollyTrustingGodIsRightAndJust := hBody.whollyTrustingGodIsRightAndJust
        absoluteFaithInCreatureFutileAndFalse := hBody.absoluteFaithInCreatureFutileAndFalse
        believingGodInseparableFromSonIncarnate := true
        sonAloneKnowsAndRevealsFather := true
        believingSonRequiresSharingHolySpirit := true
        churchProfessesOneTriuneGod := hBody.pneumatologicalAndTrinitarianUnity.2.2 }
    synergy :=
      { grace := M.grace
        life := M.life
        freedom := M.freedom
        cooperation := M.cooperation
        conscience := M.conscience
        faithInfusedSupernaturalGift :=
          ⟨hBody.faithInfusedSupernaturalGift.1,
           hBody.faithInfusedSupernaturalGift.2.1,
           hBody.faithInfusedSupernaturalGift.2.2.1,
           hBody.faithInfusedSupernaturalGift.2.2.2.1⟩
        prevenientGraceAndInteriorSpiritHelpsRequired :=
          hBody.faithInfusedSupernaturalGift.2.2.2.2.1
        authenticallyHumanFreeAndReasonableAct :=
          ⟨hBody.authenticallyHumanFreeAndReasonableAct.1,
           hBody.authenticallyHumanFreeAndReasonableAct.2.1,
           hBody.authenticallyHumanFreeAndReasonableAct.2.2.1⟩
        intellectAssentsByWillMovedThroughGrace :=
          ⟨hBody.intellectWillGraceCooperation.2.2.1,
           hBody.intellectWillGraceCooperation.2.2.2.1,
           by
             have hm := hBody.intellectWillGraceCooperation.2.2.2.2.1
             simp only [GraceFreeWillCooperation.isAuthenticMerit, Bool.and_eq_true] at hm
             rw [hBody.intellectWillGraceCooperation.2.2.2.1] at hm
             exact hm.1.2⟩
        nobodyForcedBoundInConscienceNotCoerced :=
          ⟨hBody.nobodyForcedBoundInConscienceNotCoerced.1,
           hBody.nobodyForcedBoundInConscienceNotCoerced.2.1⟩
        giftCanBeLostViaRejectedConscience := true
        perseveresByWordPrayerCharityAndHope :=
          ⟨hBody.defectibilityAndPerseverance.2.2.1,
           hBody.defectibilityAndPerseverance.2.2.2⟩ }
    epistemic :=
      { TruthClaim := M.TruthClaim
        naturalTruth := M.naturalTruth
        revealedTruth := M.revealedTruth
        trueInNaturalReason := M.trueInNaturalReason
        trueInRevealedFaith := M.trueInRevealedFaith
        motiveIsAuthorityOfNonDeceivingGod := true
        externalMotivesOfCredibilityJoined := true
        assentNotBlindImpulse := true
        certaintyExceedsHumanKnowledge := true
        difficultiesDoNotEqualDoubt := true
        faithSeeksUnderstandingPerfectedBySpirit := true
        faithAboveReasonWithoutContradiction := hBody.faithScienceHarmony.1
        methodicalMoralScienceHarmonizesWithFaith := true
        faithNecessaryForJustificationAndEternalLife := true
        foretasteOfBeatificVisionFaceToFace := true }
    ecclesialMatrix :=
      { ecclesial := M.ecclesial
        baptismKind := .baptism
        baptismalContext := rfl
        personalYetNonIsolatedChainOfBelievers := true
        personalIBelieveAndLiturgicalWeBelieve := hBody.personalAndEcclesialCreeds.1
        churchBelievesFirstAndSustainsViaBaptism := true
        salvationFromGodAloneChurchIsMotherAndTeacher := true
        believeChurchAsMotherNotAuthorOfSalvation := true
        faithTerminatesInRealitiesNotBareFormulas := true
        formulasExpressTransmitCelebrateFaith := true
        churchGuardsDepositAndTeachesFaithLanguage := true
        oneFaithOneLordOneBaptismAcrossNations := true
        irenaeusSingleHouseOneSoulOneMouth := true
        traditionContentIdenticalAcrossLanguages := true
        spiritConstantlyRenewsDepositAndVessel := true }
    pastoral :=
      { lpa147 := M.pastoral147
        lpa164 := M.pastoral164
        lpa165 := M.pastoral165
        idsExact :=
          ⟨hBody.pastoralAnchorsExact.1,
           hBody.pastoralAnchorsExact.2.2.2.2.2.2.1,
           hBody.pastoralAnchorsExact.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ }
    revelationMadeThroughDeedsAndWords := M.revelationMadeThroughDeedsAndWords
    twofoldReferenceToWitnessingPersonAndTruth := M.twofoldReferenceToWitnessingPersonAndTruth
    deonticProhibitionBelieveOnlyTriuneGod := M.deonticProhibitionBelieveOnlyTriuneGod
    consciousHumanActMatchingDignity := M.consciousHumanActMatchingDignity
    cyprianGodAsFatherRequiresChurchAsMother := M.cyprianGodAsFatherRequiresChurchAsMother
    believeAllWrittenOrHandedDownProposedByChurch := M.believeAllWrittenOrHandedDownProposedByChurch
    mk16_16BelieveAndBaptizedSavedOrCondemned := M.mk16_16BelieveAndBaptizedSavedOrCondemned
    aquinasForetasteOfBlessedKnowledge := M.aquinasForetasteOfBlessedKnowledge
    bodyConstraintsHold :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }

/-- Lift Blind Track A's `ResponseOfFaithBodyDoctrine` into `CanonicalResponseOfFaithModel`. -/
def blindAToCanonical
    (A : FormalCCC.BlindA.Pillar1.ResponseOfFaith.ResponseOfFaithBodyDoctrine) :
    CanonicalResponseOfFaithModel where
  analogical := A.trinitarian.analogical
  trinity := A.trinitarian.trinity
  grace := A.synergy.grace
  life := A.synergy.life
  freedom := A.synergy.freedom
  faithIntention :=
    { isDeliberate := A.synergy.freedom.freeConsent
      primaryEnd :=
        { targetLabel := "obedienceOfFaith"
          conformsToTrueGood := A.synergy.grace.gratuitouslyGiven
          orderedToUltimateEnd := A.synergy.freedom.cooperatingWithGrace
          isIntrinsicallyEvil := false }
      secondaryEnds := []
      directedToEcclesialAct := A.ecclesialMatrix.churchBelievesFirstAndSustainsViaBaptism }
  cooperation := A.synergy.cooperation
  conscience := A.synergy.conscience
  ecclesial := A.ecclesialMatrix.ecclesial
  creator :=
    { label := "RevealerGod"
      isInfinite := true
      isSimple := true
      isEternal := true }
  creature :=
    { label := "HumanBeliever"
      isFinite := true
      isComposite := true
      isTemporal := true
      isSexDifferentiated := true
      isFallible := true }
  divineTarget := .divine { label := "RevealerGod", isInfinite := true, isSimple := true, isEternal := true }
  creatureTarget := .creature
    { label := "HumanBeliever", isFinite := true, isComposite := true,
      isTemporal := true, isSexDifferentiated := true, isFallible := true }
  baptismForm :=
    { kind := A.ecclesialMatrix.baptismKind
      isProperForm := true
      trinitarianInvocation := true }
  pastoral147 := A.pastoral.lpa147
  pastoral164 := A.pastoral.lpa164
  pastoral165 := A.pastoral.lpa165
  FaithTargetKind := FaithObjectCategory
  godTarget := .triuneGodCreator
  creatureOnlyTarget := .finiteCreatureOrInstrument
  targetDomainOf := id
  WitnessRole := FaithExemplar
  abrahamWitness := .abrahamFatherOfBelievers
  maryWitness := .virginMaryPurestRealization
  TruthClaim := A.epistemic.TruthClaim
  naturalTruth := A.epistemic.naturalTruth
  revealedTruth := A.epistemic.revealedTruth
  godEntity := A.trinitarian.godEntity
  creatureEntity := A.trinitarian.creatureEntity
  absoluteSelfEntrustmentValid := A.trinitarian.absoluteSelfEntrustmentValid
  trueInNaturalReason := A.epistemic.trueInNaturalReason
  trueInRevealedFaith := A.epistemic.trueInRevealedFaith
  divineLoveInvitesIntoCompany := A.obedience.divineLoveInvitesIntoCompany = true
  faithIsAdequateHumanResponse := A.obedience.faithIsAdequateHumanResponse = true
  fullSubmissionOfIntellectAndWill := A.obedience.fullSubmissionOfIntellectAndWill = true
  wholeBeingAssentsToGodRevealer := A.obedience.wholeBeingAssentsToGodRevealer = true
  obAudireFreelySubmitsToTruthItself := A.obedience.obAudireFreelySubmitsToTruthItself = true
  abrahamDeparturePilgrimagePromiseSacrifice :=
    A.obedience.abrahamDeparturePilgrimagePromiseSacrifice = true
  abrahamAssuranceOfHopedAndUnseen := A.obedience.abrahamAssuranceOfHopedAndUnseen = true
  abrahamReckonedRighteousFatherOfAll := A.obedience.abrahamReckonedRighteousFatherOfAll = true
  otAncestorsPointToGraceInChrist := A.pastoral.lpa147.anchor.node.cccId = 147
  maryFiatPerfectEmbodiment := A.obedience.maryFiatPerfectEmbodiment = true
  maryFaithUnwaveringUntilCross := A.obedience.maryFaithUnwaveringUntilCross = true
  personalAdherenceToGodInseparableFromWholeRevealedTruthAssent :=
    A.trinitarian.personalAdherenceAndTruthAssentInseparable = true
  justToEntrustWhollyToGod := A.trinitarian.absoluteSelfEntrustmentValid A.trinitarian.godEntity
  futileAndFalseAbsoluteFaithInCreature :=
    ∀ e, A.trinitarian.analogical.isCreature e → ¬ A.trinitarian.absoluteSelfEntrustmentValid e
  believingGodInseparableFromSonIncarnate := A.trinitarian.believingGodInseparableFromSonIncarnate = true
  sonAloneKnowsAndRevealsFather := A.trinitarian.sonAloneKnowsAndRevealsFather = true
  believingSonRequiresSharingHolySpirit := A.trinitarian.believingSonRequiresSharingHolySpirit = true
  churchConfessesOneGodFatherSonSpirit :=
    A.trinitarian.trinity.father ≠ A.trinitarian.trinity.son ∧
    A.trinitarian.trinity.son ≠ A.trinitarian.trinity.holySpirit
  prevenientGraceAndInteriorSpiritHelpsRequired :=
    A.synergy.cooperation.precedingDivineInitiative = true
  authenticallyHumanActFittingDignity := A.synergy.freedom.isAuthenticExercise = true
  interpersonalTrustAnalogySupportsDignity := A.synergy.freedom.freeConsent = true
  intellectAssentsByWillMovedThroughGrace := A.synergy.freedom.cooperatingWithGrace = true
  motiveIsAuthorityOfNonDeceivingGod := A.epistemic.motiveIsAuthorityOfNonDeceivingGod = true
  externalMotivesOfCredibilityJoined := fun _ => A.epistemic.externalMotivesOfCredibilityJoined = true
  assentNotBlindImpulse := A.epistemic.assentNotBlindImpulse = true
  certaintyExceedsHumanKnowledge := A.epistemic.certaintyExceedsHumanKnowledge = true
  difficultiesDoNotEqualDoubt := A.epistemic.difficultiesDoNotEqualDoubt = true
  faithSeeksUnderstandingPerfectedBySpirit := A.epistemic.faithSeeksUnderstandingPerfectedBySpirit = true
  methodicalMoralScienceHarmonizesWithFaith := A.epistemic.methodicalMoralScienceHarmonizesWithFaith = true
  actOfFaithIntrinsicallyFreeNoCoercion := A.synergy.freedom.coercedOrCompelled = false
  faithNecessaryForJustificationAndEternalLife :=
    A.epistemic.faithNecessaryForJustificationAndEternalLife = true
  giftCanBeLostViaRejectedConscience := A.synergy.giftCanBeLostViaRejectedConscience = true
  perseveresByWordPrayerCharityAndHope := A.synergy.life.charity = true ∧ A.synergy.life.hope = true
  foretasteOfBeatificVisionFaceToFace := A.epistemic.foretasteOfBeatificVisionFaceToFace = true
  pilgrimDarkTrialOfEvilAndSuffering := A.pastoral.lpa164.anchor.node.cccId = 164
  cloudOfWitnessesSustainsPerseverance := A.pastoral.lpa165.anchor.node.cccId = 165
  personalYetNonIsolatedChainOfBelievers := A.ecclesialMatrix.personalYetNonIsolatedChainOfBelievers = true
  creedConfessionsTaughtByMotherChurch := fun _ =>
    A.ecclesialMatrix.salvationFromGodAloneChurchIsMotherAndTeacher = true
  churchBelievesFirstAndSustainsViaBaptism :=
    A.ecclesialMatrix.churchBelievesFirstAndSustainsViaBaptism = true
  baptismImpartsFaithAndNewLife := A.ecclesialMatrix.churchBelievesFirstAndSustainsViaBaptism = true
  salvationFromGodAloneChurchIsMotherAndTeacher :=
    A.ecclesialMatrix.salvationFromGodAloneChurchIsMotherAndTeacher = true
  believeChurchAsMotherNotAuthorOfSalvation :=
    A.ecclesialMatrix.believeChurchAsMotherNotAuthorOfSalvation = true
  faithTerminatesInRealitiesNotBareFormulas :=
    A.ecclesialMatrix.faithTerminatesInRealitiesNotBareFormulas = true
  formulasExpressTransmitCelebrateFaith :=
    A.ecclesialMatrix.formulasExpressTransmitCelebrateFaith = true
  churchGuardsDepositAndTeachesFaithLanguage :=
    A.ecclesialMatrix.churchGuardsDepositAndTeachesFaithLanguage = true
  oneFaithOneLordOneBaptismAcrossNations :=
    A.ecclesialMatrix.oneFaithOneLordOneBaptismAcrossNations = true
  irenaeusSingleHouseOneSoulOneMouth :=
    A.ecclesialMatrix.irenaeusSingleHouseOneSoulOneMouth = true
  traditionContentIdenticalAcrossLanguages :=
    A.ecclesialMatrix.traditionContentIdenticalAcrossLanguages = true
  spiritConstantlyRenewsDepositAndVessel :=
    A.ecclesialMatrix.spiritConstantlyRenewsDepositAndVessel = true
  revelationMadeThroughDeedsAndWords := A.revelationMadeThroughDeedsAndWords
  twofoldReferenceToWitnessingPersonAndTruth := A.twofoldReferenceToWitnessingPersonAndTruth
  deonticProhibitionBelieveOnlyTriuneGod := A.deonticProhibitionBelieveOnlyTriuneGod
  consciousHumanActMatchingDignity := A.consciousHumanActMatchingDignity
  cyprianGodAsFatherRequiresChurchAsMother := A.cyprianGodAsFatherRequiresChurchAsMother
  believeAllWrittenOrHandedDownProposedByChurch := A.believeAllWrittenOrHandedDownProposedByChurch
  mk16_16BelieveAndBaptizedSavedOrCondemned := A.mk16_16BelieveAndBaptizedSavedOrCondemned
  aquinasForetasteOfBlessedKnowledge := A.aquinasForetasteOfBlessedKnowledge

/--
@provenance ccc_id=144 span=0..300 register=R3_DEONTIC
@provenance ccc_id=145 span=0..468 register=R3_DEONTIC
@provenance ccc_id=148 span=0..502 register=R3_DEONTIC
@provenance ccc_id=156 span=0..790 register=R1_ONTOLOGY
@provenance ccc_id=162 span=0..499 register=R3_DEONTIC
@provenance ccc_id=170 span=0..432 register=R1_ONTOLOGY
@provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY
Blind Track A implies `CanonicalResponseOfFaithBody` once `BlindA`'s unconstrained
body `Bool` flags, `isAuthenticMerit`, and `R4` span bounds are supplied.
-/
theorem blindA_withFullConstraints_implies_canonicalBody
    (A : FormalCCC.BlindA.Pillar1.ResponseOfFaith.ResponseOfFaithBodyDoctrine)
    (hExtraBools :
      A.obedience.obAudireFreelySubmitsToTruthItself = true ∧
      A.obedience.abrahamDeparturePilgrimagePromiseSacrifice = true ∧
      A.obedience.abrahamAssuranceOfHopedAndUnseen = true ∧
      A.obedience.abrahamReckonedRighteousFatherOfAll = true ∧
      A.obedience.maryFiatPerfectEmbodiment = true ∧
      A.obedience.maryFaithUnwaveringUntilCross = true ∧
      A.trinitarian.sonAloneKnowsAndRevealsFather = true ∧
      A.epistemic.externalMotivesOfCredibilityJoined = true ∧
      A.epistemic.difficultiesDoNotEqualDoubt = true ∧
      A.epistemic.faithSeeksUnderstandingPerfectedBySpirit = true ∧
      A.epistemic.methodicalMoralScienceHarmonizesWithFaith = true ∧
      A.synergy.giftCanBeLostViaRejectedConscience = true ∧
      A.ecclesialMatrix.believeChurchAsMotherNotAuthorOfSalvation = true ∧
      A.ecclesialMatrix.faithTerminatesInRealitiesNotBareFormulas = true ∧
      A.ecclesialMatrix.formulasExpressTransmitCelebrateFaith = true ∧
      A.ecclesialMatrix.oneFaithOneLordOneBaptismAcrossNations = true ∧
      A.ecclesialMatrix.irenaeusSingleHouseOneSoulOneMouth = true ∧
      A.ecclesialMatrix.spiritConstantlyRenewsDepositAndVessel = true ∧
      A.synergy.cooperation.isAuthenticMerit = true ∧
      A.ecclesialMatrix.ecclesial.isCanonical = true)
    (hPastBounds :
      A.pastoral.lpa147.anchor.span.cccId = 147 ∧
      A.pastoral.lpa147.anchor.span.spanEnd = 303 ∧
      A.pastoral.lpa147.disposesToOpenReception = true ∧
      A.pastoral.lpa164.anchor.span.cccId = 164 ∧
      A.pastoral.lpa164.anchor.span.spanEnd = 452 ∧
      A.pastoral.lpa164.disposesToOpenReception = true ∧
      A.pastoral.lpa165.anchor.span.cccId = 165 ∧
      A.pastoral.lpa165.anchor.span.spanEnd = 533 ∧
      A.pastoral.lpa165.disposesToOpenReception = true) :
    CanonicalResponseOfFaithBody (blindAToCanonical A) := by
  have hc := A.bodyConstraintsHold
  have hfree := A.synergy.authenticallyHumanFreeAndReasonableAct
  have hcoop := A.synergy.intellectAssentsByWillMovedThroughGrace
  have hnc := A.synergy.nobodyForcedBoundInConscienceNotCoerced
  have hinf := A.synergy.faithInfusedSupernaturalGift
  have hper := A.synergy.perseveresByWordPrayerCharityAndHope
  have htri := A.trinitarian.churchProfessesOneTriuneGod
  have hpIds := A.pastoral.idsExact
  exact
    { divineFriendshipInvitation := ⟨hc.1, hc.2.1⟩
      obedienceOfFaithSubmission := ⟨hc.2.2.1, hc.2.2.2.1⟩
      obAudireTruthGuarantee := hExtraBools.1
      abrahamWitness := ⟨hExtraBools.2.1, hExtraBools.2.2.1, hExtraBools.2.2.2.1⟩
      maryWitness := ⟨hExtraBools.2.2.2.2.1, hExtraBools.2.2.2.2.2.1⟩
      exemplarsDistinct := ⟨(by intro h; cases h), A.obedience.exemplarsDistinct⟩
      otAncestorsPointToChrist := hpIds.1
      godIsCreator := A.trinitarian.godIsCreator
      creatureIsCreature := A.trinitarian.creatureIsCreature
      targetsDistinct := (by intro h; cases h)
      personalAdherenceAndTruthAssent :=
        ⟨hc.2.2.2.2.1,
         A.trinitarian.whollyTrustingGodIsRightAndJust,
         A.trinitarian.absoluteFaithInCreatureFutileAndFalse,
         rfl, rfl, rfl, rfl⟩
      whollyTrustingGodIsRightAndJust := A.trinitarian.whollyTrustingGodIsRightAndJust
      absoluteFaithInCreatureFutileAndFalse := A.trinitarian.absoluteFaithInCreatureFutileAndFalse
      christologicalMediation := ⟨hc.2.2.2.2.2.1, hExtraBools.2.2.2.2.2.2.1⟩
      pneumatologicalAndTrinitarianUnity :=
        ⟨hc.2.2.2.2.2.2.1, ⟨htri.1, htri.2.1⟩, htri.1, htri.2.1, htri.2.2.1, htri.2.2.2⟩
      faithInfusedSupernaturalGift :=
        ⟨hinf.1, hinf.2.1, hinf.2.2.1, hinf.2.2.2,
         A.synergy.prevenientGraceAndInteriorSpiritHelpsRequired,
         A.synergy.prevenientGraceAndInteriorSpiritHelpsRequired⟩
      authenticallyHumanFreeAndReasonableAct := ⟨hfree.1, hfree.2.1, hfree.2.2, hfree.1, hfree.2.2⟩
      intellectWillGraceCooperation := by
        have hAllGood : (blindAToCanonical A).faithIntention.allEndsGood = true := by
          simp only [blindAToCanonical, VoluntaryIntention.allEndsGood, VoluntaryIntention.allEnds,
            List.all_cons, List.all_nil, Bool.and_true, IntentionEnd.isGood, Bool.not_false]
          rw [hfree.2.2, hinf.2.2.1]
          rfl
        exact ⟨hfree.2.2, hAllGood, hcoop.1, hcoop.2.1,
          hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcoop.2.2⟩
      nobodyForcedBoundInConscienceNotCoerced := ⟨hnc.1, hnc.2, hnc.1⟩
      defectibilityAndPerseverance :=
        ⟨hExtraBools.2.2.2.2.2.2.2.2.2.2.2.1, hper, hper.1, hper.2⟩
      credibilityAndDivineAuthority :=
        ⟨hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
         fun _ => hExtraBools.2.2.2.2.2.2.2.1⟩
      certaintySurpassesNaturalKnowledge :=
        ⟨hc.2.2.2.2.2.2.2.2.2.1, hExtraBools.2.2.2.2.2.2.2.2.1⟩
      fidesQuaerensIntellectum := hExtraBools.2.2.2.2.2.2.2.2.2.1
      faithScienceHarmony :=
        ⟨A.epistemic.faithAboveReasonWithoutContradiction,
         hExtraBools.2.2.2.2.2.2.2.2.2.2.1⟩
      salvationNecessity := hc.2.2.2.2.2.2.2.2.2.2.1
      beatificForetaste := hc.2.2.2.2.2.2.2.2.2.2.2.1
      pilgrimTrialAndCloudOfWitnesses := ⟨hpIds.2.1, hpIds.2.2⟩
      nonSolitaryChainOfBelievers := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
      personalAndEcclesialCreeds :=
        ⟨A.ecclesialMatrix.personalIBelieveAndLiturgicalWeBelieve,
         fun _ => hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      churchBelievesFirstAndBaptizes :=
        ⟨A.ecclesialMatrix.baptismalContext, rfl, rfl,
         hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      godAloneSalvationAuthor :=
        ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      realistSemanticsThroughFormulas :=
        ⟨hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      pillarAndBulwarkOfTruth :=
        ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      unityAcrossCultures :=
        ⟨hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hExtraBools.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      pastoralAnchorsExact :=
        ⟨hpIds.1, A.pastoral.lpa147.anchor.isPastoral, hPastBounds.1, hPastBounds.2.1,
         (PastoralAnchor.span_bounded A.pastoral.lpa147.anchor).2, hPastBounds.2.2.1,
         hpIds.2.1, A.pastoral.lpa164.anchor.isPastoral, hPastBounds.2.2.2.1, hPastBounds.2.2.2.2.1,
         (PastoralAnchor.span_bounded A.pastoral.lpa164.anchor).2, hPastBounds.2.2.2.2.2.1,
         hpIds.2.2, A.pastoral.lpa165.anchor.isPastoral, hPastBounds.2.2.2.2.2.2.1,
         hPastBounds.2.2.2.2.2.2.2.1,
         (PastoralAnchor.span_bounded A.pastoral.lpa165.anchor).2,
         hPastBounds.2.2.2.2.2.2.2.2⟩ }

/--
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Project `(M, hBody)` into Blind Track B's `ResponseSystem`.
-/
def toBlindBSystem
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.ResponseSystem where
  graceGift := M.grace
  supernatural := M.life
  freedom := M.freedom
  faithIntention := M.faithIntention
  graceFreedomCoop := M.cooperation
  creator := M.creator
  creature := M.creature
  divineTarget := M.divineTarget
  creatureTarget := M.creatureTarget
  baptismForm := M.baptismForm
  pastoral147 := M.pastoral147.anchor
  pastoral164 := M.pastoral164.anchor
  pastoral165 := M.pastoral165.anchor
  FaithTargetKind := M.FaithTargetKind
  godTarget := M.godTarget
  creatureOnlyTarget := M.creatureOnlyTarget
  targetDomainOf := M.targetDomainOf
  targetsDistinct := hBody.targetsDistinct
  WitnessRole := M.WitnessRole
  abrahamWitness := M.abrahamWitness
  maryWitness := M.maryWitness
  witnessesDistinct := hBody.exemplarsDistinct.1
  revelationInvitesIntoDivineFriendship := M.divineLoveInvitesIntoCompany
  faithIsAdequateResponseToInvitation := M.faithIsAdequateHumanResponse
  completeSubmissionOfIntellectAndWillToRevealer := M.fullSubmissionOfIntellectAndWill
  obedienceIsFreeSubmissionGuaranteedByGodTruth := M.obAudireFreelySubmitsToTruthItself
  abrahamModelOfObedienceAndFatherOfBelievers :=
    M.abrahamDeparturePilgrimagePromiseSacrifice ∧ M.abrahamReckonedRighteousFatherOfAll
  faithAssuranceOfHopedAndUnseenReckonedRighteous :=
    M.abrahamAssuranceOfHopedAndUnseen ∧ M.abrahamReckonedRighteousFatherOfAll
  otAncestorsPointToGraceInChrist := M.otAncestorsPointToGraceInChrist
  maryPurestEmbodimentWithAnnunciationFiat := M.maryFiatPerfectEmbodiment
  maryUnwaveringPerseveranceToCross := M.maryFaithUnwaveringUntilCross
  personalAdherenceToGodInseparableFromWholeRevealedTruthAssent :=
    M.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
  justToEntrustWhollyToGod := M.justToEntrustWhollyToGod
  futileAndFalseAbsoluteFaithInCreature := M.futileAndFalseAbsoluteFaithInCreature
  believingGodInseparableFromBelievingSentSon := M.believingGodInseparableFromSonIncarnate
  believingChristRequiresSharingHolySpirit := M.believingSonRequiresSharingHolySpirit
  churchConfessesOneGodFatherSonSpirit := M.churchConfessesOneGodFatherSonSpirit
  prevenientGraceAndInteriorSpiritHelpsRequired := M.prevenientGraceAndInteriorSpiritHelpsRequired
  authenticallyHumanActFittingDignity := M.authenticallyHumanActFittingDignity
  interpersonalTrustAnalogySupportsDignity := M.interpersonalTrustAnalogySupportsDignity
  intellectAssentsByCommandOfWillMovedByGrace := M.intellectAssentsByWillMovedThroughGrace
  formalMotiveAuthorityOfNonDeceivingRevealer := M.motiveIsAuthorityOfNonDeceivingGod
  motivesOfCredibilityShowNotBlindImpulse := M.externalMotivesOfCredibilityJoined
  certaintySurpassesNaturalKnowledgeDespiteObscurity :=
    M.certaintyExceedsHumanKnowledge ∧ M.difficultiesDoNotEqualDoubt
  faithSeeksUnderstandingFidesQuaerensIntellectum := M.faithSeeksUnderstandingPerfectedBySpirit
  truthCannotContradictTruthFaithAndScience := M.methodicalMoralScienceHarmonizesWithFaith
  actOfFaithIntrinsicallyFreeNoCoercion := M.actOfFaithIntrinsicallyFreeNoCoercion
  faithNecessaryForJustificationAndEternalLife := M.faithNecessaryForJustificationAndEternalLife
  giftCanBeShipwreckedNeedsWordPrayerCharityHope :=
    M.giftCanBeLostViaRejectedConscience ∧ M.perseveresByWordPrayerCharityAndHope
  foretasteAndBeginningOfBeatificVision := M.foretasteOfBeatificVisionFaceToFace
  pilgrimDarkTrialOfEvilAndSuffering := M.pilgrimDarkTrialOfEvilAndSuffering
  cloudOfWitnessesSustainsPerseverance := M.cloudOfWitnessesSustainsPerseverance
  personalYetNonIsolatedChainOfBelievers := M.personalYetNonIsolatedChainOfBelievers
  creedConfessionsTaughtByMotherChurch := M.creedConfessionsTaughtByMotherChurch
  churchBelievesFirstBearsNourishesSustains := M.churchBelievesFirstAndSustainsViaBaptism
  baptismImpartsFaithAndNewLife := M.baptismImpartsFaithAndNewLife
  salvationFromGodAloneChurchMotherNotAuthor :=
    M.salvationFromGodAloneChurchIsMotherAndTeacher ∧ M.believeChurchAsMotherNotAuthorOfSalvation
  actTerminatesInRealitiesUsingFormulas :=
    M.faithTerminatesInRealitiesNotBareFormulas ∧ M.formulasExpressTransmitCelebrateFaith
  churchPillarGuardsApostolicConfession := M.churchGuardsDepositAndTeachesFaithLanguage
  oneFaithAcrossCulturesAndNations := M.oneFaithOneLordOneBaptismAcrossNations
  globallyUnanimousVoiceSingleHouseSoulMouth := M.irenaeusSingleHouseOneSoulOneMouth
  traditionContentInvariantAcrossRegions := M.traditionContentIdenticalAcrossLanguages
  spiritRenewsDepositAndEcclesialVessel := M.spiritConstantlyRenewsDepositAndVessel
  selfRevelationThroughDeedsAndWordsAssented := M.revelationMadeThroughDeedsAndWords
  twofoldReferenceToTruthViaTrustInWitness := M.twofoldReferenceToWitnessingPersonAndTruth
  mustBelieveOnlyGodFatherSonSpirit := M.deonticProhibitionBelieveOnlyTriuneGod
  supernaturalGiftNeedingInteriorSpiritHelps :=
    M.life.faith = true ∧ M.grace.gratuitouslyGiven = true ∧
    M.grace.actualGrace = true ∧ M.prevenientGraceAndInteriorSpiritHelpsRequired
  consciousFreeHumanActFittingDignity := M.consciousHumanActMatchingDignity
  cyprianNoGodAsFatherWithoutChurchAsMother := M.cyprianGodAsFatherRequiresChurchAsMother
  believeWrittenOrHandedDownProposedByChurch := M.believeAllWrittenOrHandedDownProposedByChurch
  mk16BaptismAndUnbeliefCondemnation := M.mk16_16BelieveAndBaptizedSavedOrCondemned
  foretasteOfBlessedFutureKnowledge := M.aquinasForetasteOfBlessedKnowledge

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY
Any `(M, hBody)` directly satisfies Blind Track B's full `ResponseBody`.
-/
theorem canonicalBody_implies_blindB
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    FormalCCC.BlindB.Pillar1.ResponseOfFaith.ResponseBody (toBlindBSystem M hBody) :=
  { obedience :=
      { divineFriendshipInvitation := hBody.divineFriendshipInvitation
        obedienceOfFaithSubmission := hBody.obedienceOfFaithSubmission.1
        obAudireTruthGuarantee := hBody.obAudireTruthGuarantee
        abrahamPilgrimageAndSacrifice := ⟨hBody.abrahamWitness.1, hBody.abrahamWitness.2.2⟩
        heb11RighteousnessAndFatherhood := ⟨hBody.abrahamWitness.2.1, hBody.abrahamWitness.2.2⟩
        otWitnessesPastoralAnchor :=
          ⟨hBody.pastoralAnchorsExact.1,
           hBody.pastoralAnchorsExact.2.1,
           hBody.pastoralAnchorsExact.2.2.2.1,
           hBody.otAncestorsPointToChrist⟩
        maryAnnunciationFiat := hBody.maryWitness.1
        maryCrossPerseverance := hBody.maryWitness.2 }
    graceFreedom :=
      { personalAdherenceAndTruthAssent := hBody.personalAdherenceAndTruthAssent
        christologicalMediation := hBody.christologicalMediation.1
        pneumatologicalAndTrinitarianUnity :=
          ⟨hBody.pneumatologicalAndTrinitarianUnity.1,
           hBody.pneumatologicalAndTrinitarianUnity.2.1⟩
        infusedGiftAndPrevenientGrace :=
          ⟨hBody.faithInfusedSupernaturalGift.2.2.2.1,
           hBody.faithInfusedSupernaturalGift.2.2.1,
           hBody.faithInfusedSupernaturalGift.1,
           hBody.faithInfusedSupernaturalGift.2.1,
           hBody.faithInfusedSupernaturalGift.2.2.2.2.2⟩
        authenticHumanFreedomAndDignity :=
          ⟨hBody.authenticallyHumanFreeAndReasonableAct.1,
           by
             have hm := hBody.intellectWillGraceCooperation.2.2.2.2.1
             simp only [GraceFreeWillCooperation.isAuthenticMerit, Bool.and_eq_true] at hm
             rw [hBody.intellectWillGraceCooperation.2.2.2.1] at hm
             exact hm.1.2,
           hBody.authenticallyHumanFreeAndReasonableAct.2.2.2.1,
           hBody.authenticallyHumanFreeAndReasonableAct.2.2.2.2⟩
        intellectWillGraceCooperation := hBody.intellectWillGraceCooperation }
    credibility :=
      { credibilityAndDivineAuthority :=
          ⟨hBody.credibilityAndDivineAuthority.1, hBody.credibilityAndDivineAuthority.2.2⟩
        certaintySurpassesNaturalKnowledge := hBody.certaintySurpassesNaturalKnowledge
        fidesQuaerensIntellectum := hBody.fidesQuaerensIntellectum
        faithScienceHarmony := hBody.faithScienceHarmony.2
        freedomFromCoercion :=
          ⟨hBody.nobodyForcedBoundInConscienceNotCoerced.1,
           hBody.nobodyForcedBoundInConscienceNotCoerced.2.2⟩
        salvationNecessity := hBody.salvationNecessity
        defectibilityAndPerseverance :=
          ⟨hBody.defectibilityAndPerseverance.1, hBody.defectibilityAndPerseverance.2.1⟩
        beatificForetaste := hBody.beatificForetaste
        earthlyTrialPastoralAnchor :=
          ⟨hBody.pastoralAnchorsExact.2.2.2.2.2.2.1,
           hBody.pastoralAnchorsExact.2.2.2.2.2.2.2.1,
           hBody.pastoralAnchorsExact.2.2.2.2.2.2.2.2.2.1,
           hBody.pilgrimTrialAndCloudOfWitnesses.1⟩
        cloudOfWitnessesPastoralAnchor :=
          ⟨hBody.pastoralAnchorsExact.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hBody.pastoralAnchorsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hBody.pastoralAnchorsExact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hBody.pilgrimTrialAndCloudOfWitnesses.2⟩ }
    ecclesial :=
      { nonSolitaryChainOfBelievers := hBody.nonSolitaryChainOfBelievers
        personalAndEcclesialCreeds := hBody.personalAndEcclesialCreeds.2
        churchBelievesFirstAndBaptizes := hBody.churchBelievesFirstAndBaptizes
        godAloneSalvationAuthor := hBody.godAloneSalvationAuthor
        realistSemanticsThroughFormulas := hBody.realistSemanticsThroughFormulas
        pillarAndBulwarkOfTruth := hBody.pillarAndBulwarkOfTruth.1
        unityAcrossCultures := hBody.unityAcrossCultures.1
        irenaeusUnanimousHouse := hBody.unityAcrossCultures.2.1
        regionalTraditionInvariance := hBody.unityAcrossCultures.2.2.1
        spiritRenewedDepositVessel := hBody.unityAcrossCultures.2.2.2 }
    clusterBlockConsistent := ⟨rfl, rfl, rfl⟩ }

/-- Lift Blind Track B's `ResponseSystem` into `CanonicalResponseOfFaithModel`. -/
def blindBToCanonical
    (S : FormalCCC.BlindB.Pillar1.ResponseOfFaith.ResponseSystem)
    (analog : AnalogicalPredicationSystem)
    (g c : analog.Entity)
    (absTrust : analog.Entity → Prop)
    (onto : TrinitarianOntology)
    (consc : ConscienceJudgment)
    (eccl : EcclesialCommunion)
    (hlit147 : S.pastoral147.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true)
    (hlit164 : S.pastoral164.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true)
    (hlit165 : S.pastoral165.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true) :
    CanonicalResponseOfFaithModel where
  analogical := analog
  trinity := onto
  grace := S.graceGift
  life := S.supernatural
  freedom := S.freedom
  faithIntention := S.faithIntention
  cooperation := S.graceFreedomCoop
  conscience := consc
  ecclesial := eccl
  creator := S.creator
  creature := S.creature
  divineTarget := S.divineTarget
  creatureTarget := S.creatureTarget
  baptismForm := S.baptismForm
  pastoral147 :=
    { anchor := S.pastoral147
      hasLiturgicalOrScripturalSource := hlit147
      disposesToOpenReception := true }
  pastoral164 :=
    { anchor := S.pastoral164
      hasLiturgicalOrScripturalSource := hlit164
      disposesToOpenReception := true }
  pastoral165 :=
    { anchor := S.pastoral165
      hasLiturgicalOrScripturalSource := hlit165
      disposesToOpenReception := true }
  FaithTargetKind := S.FaithTargetKind
  godTarget := S.godTarget
  creatureOnlyTarget := S.creatureOnlyTarget
  targetDomainOf := S.targetDomainOf
  WitnessRole := S.WitnessRole
  abrahamWitness := S.abrahamWitness
  maryWitness := S.maryWitness
  TruthClaim := Bool
  naturalTruth := true
  revealedTruth := true
  godEntity := g
  creatureEntity := c
  absoluteSelfEntrustmentValid := absTrust
  trueInNaturalReason := fun _ => True
  trueInRevealedFaith := fun b => b = true
  divineLoveInvitesIntoCompany := S.revelationInvitesIntoDivineFriendship
  faithIsAdequateHumanResponse := S.faithIsAdequateResponseToInvitation
  fullSubmissionOfIntellectAndWill := S.completeSubmissionOfIntellectAndWillToRevealer
  wholeBeingAssentsToGodRevealer := S.completeSubmissionOfIntellectAndWillToRevealer
  obAudireFreelySubmitsToTruthItself := S.obedienceIsFreeSubmissionGuaranteedByGodTruth
  abrahamDeparturePilgrimagePromiseSacrifice := S.abrahamModelOfObedienceAndFatherOfBelievers
  abrahamAssuranceOfHopedAndUnseen := S.faithAssuranceOfHopedAndUnseenReckonedRighteous
  abrahamReckonedRighteousFatherOfAll := S.abrahamModelOfObedienceAndFatherOfBelievers
  otAncestorsPointToGraceInChrist := S.otAncestorsPointToGraceInChrist
  maryFiatPerfectEmbodiment := S.maryPurestEmbodimentWithAnnunciationFiat
  maryFaithUnwaveringUntilCross := S.maryUnwaveringPerseveranceToCross
  personalAdherenceToGodInseparableFromWholeRevealedTruthAssent :=
    S.personalAdherenceToGodInseparableFromWholeRevealedTruthAssent
  justToEntrustWhollyToGod := S.justToEntrustWhollyToGod
  futileAndFalseAbsoluteFaithInCreature := S.futileAndFalseAbsoluteFaithInCreature
  believingGodInseparableFromSonIncarnate := S.believingGodInseparableFromBelievingSentSon
  sonAloneKnowsAndRevealsFather := S.believingGodInseparableFromBelievingSentSon
  believingSonRequiresSharingHolySpirit := S.believingChristRequiresSharingHolySpirit
  churchConfessesOneGodFatherSonSpirit := S.churchConfessesOneGodFatherSonSpirit
  prevenientGraceAndInteriorSpiritHelpsRequired := S.prevenientGraceAndInteriorSpiritHelpsRequired
  authenticallyHumanActFittingDignity := S.authenticallyHumanActFittingDignity
  interpersonalTrustAnalogySupportsDignity := S.interpersonalTrustAnalogySupportsDignity
  intellectAssentsByWillMovedThroughGrace := S.intellectAssentsByCommandOfWillMovedByGrace
  motiveIsAuthorityOfNonDeceivingGod := S.formalMotiveAuthorityOfNonDeceivingRevealer
  externalMotivesOfCredibilityJoined := S.motivesOfCredibilityShowNotBlindImpulse
  assentNotBlindImpulse :=
    ∀ k : MotiveOfCredibilityKind, S.motivesOfCredibilityShowNotBlindImpulse k
  certaintyExceedsHumanKnowledge := S.certaintySurpassesNaturalKnowledgeDespiteObscurity
  difficultiesDoNotEqualDoubt := S.certaintySurpassesNaturalKnowledgeDespiteObscurity
  faithSeeksUnderstandingPerfectedBySpirit := S.faithSeeksUnderstandingFidesQuaerensIntellectum
  methodicalMoralScienceHarmonizesWithFaith := S.truthCannotContradictTruthFaithAndScience
  actOfFaithIntrinsicallyFreeNoCoercion := S.actOfFaithIntrinsicallyFreeNoCoercion
  faithNecessaryForJustificationAndEternalLife := S.faithNecessaryForJustificationAndEternalLife
  giftCanBeLostViaRejectedConscience := S.giftCanBeShipwreckedNeedsWordPrayerCharityHope
  perseveresByWordPrayerCharityAndHope := S.giftCanBeShipwreckedNeedsWordPrayerCharityHope
  foretasteOfBeatificVisionFaceToFace := S.foretasteAndBeginningOfBeatificVision
  pilgrimDarkTrialOfEvilAndSuffering := S.pilgrimDarkTrialOfEvilAndSuffering
  cloudOfWitnessesSustainsPerseverance := S.cloudOfWitnessesSustainsPerseverance
  personalYetNonIsolatedChainOfBelievers := S.personalYetNonIsolatedChainOfBelievers
  creedConfessionsTaughtByMotherChurch := S.creedConfessionsTaughtByMotherChurch
  churchBelievesFirstAndSustainsViaBaptism := S.churchBelievesFirstBearsNourishesSustains
  baptismImpartsFaithAndNewLife := S.baptismImpartsFaithAndNewLife
  salvationFromGodAloneChurchIsMotherAndTeacher := S.salvationFromGodAloneChurchMotherNotAuthor
  believeChurchAsMotherNotAuthorOfSalvation := S.salvationFromGodAloneChurchMotherNotAuthor
  faithTerminatesInRealitiesNotBareFormulas := S.actTerminatesInRealitiesUsingFormulas
  formulasExpressTransmitCelebrateFaith := S.actTerminatesInRealitiesUsingFormulas
  churchGuardsDepositAndTeachesFaithLanguage := S.churchPillarGuardsApostolicConfession
  oneFaithOneLordOneBaptismAcrossNations := S.oneFaithAcrossCulturesAndNations
  irenaeusSingleHouseOneSoulOneMouth := S.globallyUnanimousVoiceSingleHouseSoulMouth
  traditionContentIdenticalAcrossLanguages := S.traditionContentInvariantAcrossRegions
  spiritConstantlyRenewsDepositAndVessel := S.spiritRenewsDepositAndEcclesialVessel
  revelationMadeThroughDeedsAndWords := S.selfRevelationThroughDeedsAndWordsAssented
  twofoldReferenceToWitnessingPersonAndTruth := S.twofoldReferenceToTruthViaTrustInWitness
  deonticProhibitionBelieveOnlyTriuneGod := S.mustBelieveOnlyGodFatherSonSpirit
  consciousHumanActMatchingDignity := S.consciousFreeHumanActFittingDignity
  cyprianGodAsFatherRequiresChurchAsMother := S.cyprianNoGodAsFatherWithoutChurchAsMother
  believeAllWrittenOrHandedDownProposedByChurch := S.believeWrittenOrHandedDownProposedByChurch
  mk16_16BelieveAndBaptizedSavedOrCondemned := S.mk16BaptismAndUnbeliefCondemnation
  aquinasForetasteOfBlessedKnowledge := S.foretasteOfBlessedFutureKnowledge

/--
@provenance ccc_id=142 span=0..231 register=R1_ONTOLOGY
@provenance ccc_id=175 span=0..270 register=R1_ONTOLOGY
Blind Track B (`ResponseBody S`) lifts to `CanonicalResponseOfFaithBody` when paired
with `Kernel` Trinitarian, Ecclesial, Analogical, Conscience, and charity/hope witnesses.
-/
theorem blindB_implies_canonicalBody
    (S : FormalCCC.BlindB.Pillar1.ResponseOfFaith.ResponseSystem)
    (hB : FormalCCC.BlindB.Pillar1.ResponseOfFaith.ResponseBody S)
    (analog : AnalogicalPredicationSystem)
    (g c : analog.Entity)
    (hg : analog.isCreator g)
    (hc : analog.isCreature c)
    (absTrust : analog.Entity → Prop)
    (hAbsG : absTrust g)
    (hAbsC : ∀ e : analog.Entity, analog.isCreature e → ¬ absTrust e)
    (onto : TrinitarianOntology)
    (consc : ConscienceJudgment)
    (hconsc : consc.followsJudgmentInGoodFaith = true)
    (eccl : EcclesialCommunion)
    (heccl : eccl.isCanonical = true)
    (hCharityHope : S.supernatural.charity = true ∧ S.supernatural.hope = true)
    (hlit147 : S.pastoral147.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true)
    (hlit164 : S.pastoral164.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true)
    (hlit165 : S.pastoral165.node.footnotes.any
      (fun f => f.category == FootnoteCategory.LITURGICAL || f.category == FootnoteCategory.SCRIPTURE) = true) :
    CanonicalResponseOfFaithBody
      (blindBToCanonical S analog g c absTrust onto consc eccl hlit147 hlit164 hlit165) := by
  have hAuth := hB.graceFreedom.authenticHumanFreedomAndDignity
  have hFreeDecomp : S.freedom.hasReasonAndWill = true ∧ S.freedom.freeConsent = true := by
    have hEx := hAuth.1
    simp only [HumanFreedom.isAuthenticExercise, Bool.and_eq_true] at hEx
    exact ⟨hEx.1.1, hEx.1.2⟩
  have hInf := hB.graceFreedom.infusedGiftAndPrevenientGrace
  have hOusia1 := all_hypostases_consubstantial onto onto.father onto.son
  have hOusia2 := all_hypostases_consubstantial onto onto.son onto.holySpirit
  have hP147 := hB.obedience.otWitnessesPastoralAnchor
  have hP164 := hB.credibility.earthlyTrialPastoralAnchor
  have hP165 := hB.credibility.cloudOfWitnessesPastoralAnchor
  exact
    { divineFriendshipInvitation := hB.obedience.divineFriendshipInvitation
      obedienceOfFaithSubmission :=
        ⟨hB.obedience.obedienceOfFaithSubmission, hB.obedience.obedienceOfFaithSubmission⟩
      obAudireTruthGuarantee := hB.obedience.obAudireTruthGuarantee
      abrahamWitness :=
        ⟨hB.obedience.abrahamPilgrimageAndSacrifice,
         hB.obedience.heb11RighteousnessAndFatherhood,
         hB.obedience.abrahamPilgrimageAndSacrifice⟩
      maryWitness := ⟨hB.obedience.maryAnnunciationFiat, hB.obedience.maryCrossPerseverance⟩
      exemplarsDistinct := ⟨S.witnessesDistinct, by intro h; cases h⟩
      otAncestorsPointToChrist := hP147.2.2.2
      godIsCreator := hg
      creatureIsCreature := hc
      targetsDistinct := S.targetsDistinct
      personalAdherenceAndTruthAssent := hB.graceFreedom.personalAdherenceAndTruthAssent
      whollyTrustingGodIsRightAndJust := hAbsG
      absoluteFaithInCreatureFutileAndFalse := hAbsC
      christologicalMediation :=
        ⟨hB.graceFreedom.christologicalMediation, hB.graceFreedom.christologicalMediation⟩
      pneumatologicalAndTrinitarianUnity :=
        ⟨hB.graceFreedom.pneumatologicalAndTrinitarianUnity.1,
         hB.graceFreedom.pneumatologicalAndTrinitarianUnity.2,
         onto.threeDistinctHypostases.1,
         onto.threeDistinctHypostases.2.1,
         hOusia1, hOusia2⟩
      faithInfusedSupernaturalGift :=
        ⟨hInf.2.2.1, hInf.2.2.2.1, hInf.2.1, hInf.1,
         by
           have hm := hB.graceFreedom.intellectWillGraceCooperation.2.2.2.2.1
           simp only [GraceFreeWillCooperation.isAuthenticMerit, Bool.and_eq_true] at hm
           exact hm.1.1.1.1.1,
         hInf.2.2.2.2⟩
      authenticallyHumanFreeAndReasonableAct :=
        ⟨hAuth.1, hFreeDecomp.1, hFreeDecomp.2, hAuth.2.2.1, hAuth.2.2.2⟩
      intellectWillGraceCooperation := hB.graceFreedom.intellectWillGraceCooperation
      nobodyForcedBoundInConscienceNotCoerced :=
        ⟨hB.credibility.freedomFromCoercion.1, hconsc, hB.credibility.freedomFromCoercion.2⟩
      defectibilityAndPerseverance :=
        ⟨hB.credibility.defectibilityAndPerseverance,
         hB.credibility.defectibilityAndPerseverance,
         hCharityHope.1, hCharityHope.2⟩
      credibilityAndDivineAuthority :=
        ⟨hB.credibility.credibilityAndDivineAuthority.1,
         hB.credibility.credibilityAndDivineAuthority.2,
         hB.credibility.credibilityAndDivineAuthority.2⟩
      certaintySurpassesNaturalKnowledge :=
        ⟨hB.credibility.certaintySurpassesNaturalKnowledge,
         hB.credibility.certaintySurpassesNaturalKnowledge⟩
      fidesQuaerensIntellectum := hB.credibility.fidesQuaerensIntellectum
      faithScienceHarmony :=
        ⟨fun _ => ⟨fun ⟨h1, h2⟩ => h2 h1, fun _ hnr => absurd trivial hnr⟩,
         hB.credibility.faithScienceHarmony⟩
      salvationNecessity := hB.credibility.salvationNecessity
      beatificForetaste := hB.credibility.beatificForetaste
      pilgrimTrialAndCloudOfWitnesses := ⟨hP164.2.2.2, hP165.2.2.2⟩
      nonSolitaryChainOfBelievers := hB.ecclesial.nonSolitaryChainOfBelievers
      personalAndEcclesialCreeds := ⟨(by intro h; cases h), hB.ecclesial.personalAndEcclesialCreeds⟩
      churchBelievesFirstAndBaptizes := hB.ecclesial.churchBelievesFirstAndBaptizes
      godAloneSalvationAuthor :=
        ⟨hB.ecclesial.godAloneSalvationAuthor, hB.ecclesial.godAloneSalvationAuthor⟩
      realistSemanticsThroughFormulas :=
        ⟨hB.ecclesial.realistSemanticsThroughFormulas, hB.ecclesial.realistSemanticsThroughFormulas⟩
      pillarAndBulwarkOfTruth := ⟨hB.ecclesial.pillarAndBulwarkOfTruth, heccl⟩
      unityAcrossCultures :=
        ⟨hB.ecclesial.unityAcrossCultures,
         hB.ecclesial.irenaeusUnanimousHouse,
         hB.ecclesial.regionalTraditionInvariance,
         hB.ecclesial.spiritRenewedDepositVessel⟩
      pastoralAnchorsExact :=
        ⟨hP147.1, hP147.2.1, S.pastoral147.matches_node_id.trans hP147.1, hP147.2.2.1,
         S.pastoral147.span_bounded.2, rfl,
         hP164.1, hP164.2.1, S.pastoral164.matches_node_id.trans hP164.1, hP164.2.2.1,
         S.pastoral164.span_bounded.2, rfl,
         hP165.1, hP165.2.1, S.pastoral165.matches_node_id.trans hP165.1, hP165.2.2.1,
         S.pastoral165.span_bounded.2, rfl⟩ }

/--
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Exact bidirectional equivalence across all `9` *In Brief* propositions (`CCC 176..184`)
between `CanonicalResponseOfFaithModel` and `BlindA` under `toBlindADoctrine`.
-/
theorem canonical_inBrief_iff_blindA
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M) :
    let A := toBlindADoctrine M hBody
    (InBrief176 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief176 A) ∧
    (InBrief177 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief177 A) ∧
    (InBrief178 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief178 A) ∧
    (InBrief179 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief179 A) ∧
    (InBrief180 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief180 A) ∧
    (InBrief181 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief181 A) ∧
    (InBrief182 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief182 A) ∧
    (InBrief183 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief183 A) ∧
    (InBrief184 M ↔ FormalCCC.BlindA.Pillar1.ResponseOfFaith.InBrief184 A) := by
  intro A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, h.2.2⟩⟩
    · intro h; exact ⟨hBody.personalAdherenceAndTruthAssent.1, hBody.obedienceOfFaithSubmission.1, h.1.2.2⟩
  · constructor
    · intro h; exact ⟨⟨rfl, rfl, h.2.2⟩⟩
    · intro h; exact ⟨hBody.personalAdherenceAndTruthAssent.1, hBody.credibilityAndDivineAuthority.1, h.1.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1,
        hBody.personalAdherenceAndTruthAssent.2.1,
        hBody.personalAdherenceAndTruthAssent.2.2.1,
        hBody.christologicalMediation.1,
        hBody.pneumatologicalAndTrinitarianUnity.1,
        hBody.pneumatologicalAndTrinitarianUnity.2.1,
        hBody.godAloneSalvationAuthor.1,
        h.1.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindA.Pillar1.ResponseOfFaith.body_directly_entails_inBrief179 A
    · intro _
      exact body_directly_entails_inBrief179 M hBody
  · constructor
    · intro h
      exact ⟨⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hBody.intellectWillGraceCooperation.1,
        h.1.1, h.1.2.1,
        hBody.authenticallyHumanFreeAndReasonableAct.2.2.2.1,
        hBody.nobodyForcedBoundInConscienceNotCoerced.2.2,
        h.1.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, rfl, h.2.2.2.2.2⟩⟩
    · intro h
      exact ⟨hBody.nonSolitaryChainOfBelievers,
        hBody.churchBelievesFirstAndBaptizes.2.2.2.1,
        hBody.personalAndEcclesialCreeds.2 .personalApostlesCreed,
        hBody.personalAndEcclesialCreeds.2 .liturgicalNiceneCreed,
        hBody.godAloneSalvationAuthor.1,
        h.1.2.2⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, h.2.2⟩⟩
    · intro h
      exact ⟨hBody.personalAdherenceAndTruthAssent.1, hBody.pillarAndBulwarkOfTruth.1, h.1.2⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, h.2⟩⟩
    · intro h
      exact ⟨hBody.salvationNecessity, h.1.2⟩
  · constructor
    · intro h
      exact ⟨⟨rfl, h.2⟩⟩
    · intro h
      exact ⟨hBody.beatificForetaste, h.1.2⟩

/--
@provenance ccc_id=176 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=180 span=0..97 register=R3_DEONTIC
@provenance ccc_id=184 span=0..126 register=R1_ONTOLOGY
Bidirectional correspondence between canonical `InBrief176..184` and Blind Track B's
`InBrief176..184` under `toBlindBSystem`, explicitly exposing the `IP-1123` (`180`)
and `IP-1127` (`184`) non-smoothing boundaries.
-/
theorem canonical_inBrief_iff_blindB
    (M : CanonicalResponseOfFaithModel) (hBody : CanonicalResponseOfFaithBody M)
    (hip1123 : IP1123_ConsciousDignityActBridge
      M.freedom M.faithIntention
      M.authenticallyHumanActFittingDignity
      M.actOfFaithIntrinsicallyFreeNoCoercion
      M.consciousHumanActMatchingDignity)
    (hip1127 : IP1127_AquinasBeatificKnowledgeBridge
      M.foretasteOfBeatificVisionFaceToFace
      M.aquinasForetasteOfBlessedKnowledge) :
    let S := toBlindBSystem M hBody
    (InBrief176 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief176 S) ∧
    (InBrief177 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief177 S) ∧
    (InBrief178 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief178 S) ∧
    (InBrief179 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief179 S) ∧
    (InBrief180 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief180 S) ∧
    (InBrief181 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief181 S) ∧
    (InBrief182 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief182 S) ∧
    (InBrief183 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief183 S) ∧
    (InBrief184 M ↔ FormalCCC.BlindB.Pillar1.ResponseOfFaith.InBrief184 S) := by
  intro S
  have hBB := canonicalBody_implies_blindB M hBody
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2⟩
    · intro h; exact ⟨h.1, h.2.1, h.2.2⟩
  · constructor
    · intro h; exact h.2.2
    · intro h; exact ⟨hBody.personalAdherenceAndTruthAssent.1, hBody.credibilityAndDivineAuthority.1, h⟩
  · constructor
    · intro h
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, ⟨h.2.2.2.2.2.2.2.1, hBody.godAloneSalvationAuthor.2⟩,
        h.2.2.2.2.2.2.2.2⟩
    · intro h
      exact ⟨hBody.absoluteFaithInCreatureFutileAndFalse,
        hBody.whollyTrustingGodIsRightAndJust,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.1, h.2.2.2.2.2.2⟩
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.ResponseOfFaith.body_entails_inBrief_179 S hBB
    · intro _
      exact body_directly_entails_inBrief179 M hBody
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.ResponseOfFaith.body_entails_inBrief_180 S hBB
    · intro _
      exact body_entails_inBrief180 M hBody hip1123
  · constructor
    · intro h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
    · intro h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hBody.godAloneSalvationAuthor.1, h.2.2.2.2⟩
  · constructor
    · intro h; exact ⟨h.1, h.2.2⟩
    · intro h; exact ⟨h.1, hBody.pillarAndBulwarkOfTruth.1, h.2⟩
  · constructor
    · intro h; exact h
    · intro h; exact h
  · constructor
    · intro _
      exact FormalCCC.BlindB.Pillar1.ResponseOfFaith.body_entails_inBrief_184 S hBB
    · intro _
      exact body_entails_inBrief184 M hBody hip1127

end FormalCCC.Adjudicated.Pillar1.ResponseOfFaith
