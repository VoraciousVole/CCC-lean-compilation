import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3, Cluster
`P3_16_TenCommandmentsOverview` (`CCC 2052..2082`, 31 paragraphs: `2` `R1_ONTOLOGY`,
`0` `R2_SACRAMENTAL`, `24` `R3_DEONTIC`, `5` `R4_PASTORAL`; *In Brief* block `B60`:
`2075..2082`):
- Christ's answer on eternal life, counsels, interior demand, and love summary: `CCC 2052..2055`
- Sinai revelation, Exodus liberation, and testimony tables: `CCC 2056..2059`
- Covenant priority, personal address, and ecclesial catechesis: `CCC 2060..2066`
- Two tablets, ongoing obligation for the justified, organic unity: `CCC 2067..2069`
- Natural law disclosure, grave vs. light matter, vine-and-branches rule: `CCC 2070..2074`
- Distinct *In Brief* block `B60` entailments (`CCC 2075..2082`, keeping `2076` and `2077` separate)

Epistemically isolated Track A module importing solely `FormalCCC.Kernel.*` and
`FormalCCC.Structure.*`. All five `R4_PASTORAL` paragraphs (`2056`, `2058`, `2064`,
`2065`, `2066`) are anchored structurally via `Kernel.Pastoral` without vacuous `True` theorems.
-/

namespace FormalCCC.BlindA.Pillar3.TenCommandmentsOverview

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural, Pastoral, and Block `B60` Anchors (`CCC 2056, 2058, 2064..2066`) -/

/--
@provenance ccc_id=2056 span=0..479 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2056` from `FormalCCC.Structure.p3Chunk07`.
-/
def node2056 : ParagraphNode := p3Chunk07[15]'(by decide)

/--
@provenance ccc_id=2058 span=0..497 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2058` from `FormalCCC.Structure.p3Chunk07`.
-/
def node2058 : ParagraphNode := p3Chunk07[17]'(by decide)

/--
@provenance ccc_id=2064 span=0..175 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2064` from `FormalCCC.Structure.p3Chunk07`.
-/
def node2064 : ParagraphNode := p3Chunk07[23]'(by decide)

/--
@provenance ccc_id=2065 span=0..436 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2065` from `FormalCCC.Structure.p3Chunk07`.
-/
def node2065 : ParagraphNode := p3Chunk07[24]'(by decide)

/--
@provenance ccc_id=2066 span=0..401 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2066` from `FormalCCC.Structure.p3Chunk07`.
-/
def node2066 : ParagraphNode := p3Chunk07[25]'(by decide)

/--
@provenance ccc_id=2056 span=0..479 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2056` (meaning and transmission of the ten
Sinai words across Old and New Covenants) to corpus metadata.
-/
def pastoralAnchor2056 : PastoralAnchor :=
  { node := node2056
    span := { cccId := 2056, spanStart := 0, spanEnd := 479, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2056 span=0..479 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2056` confirming biblical footnote metadata
(footnotes 11..16, `.SCRIPTURE`) and open covenantal reception.
-/
def scriptureAnchor2056 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2056
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2058 span=0..497 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2058` (two stone testimony tablets placed
inside the ark) to corpus metadata.
-/
def pastoralAnchor2058 : PastoralAnchor :=
  { node := node2058
    span := { cccId := 2058, spanStart := 0, spanEnd := 497, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2058 span=0..497 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2058` confirming biblical footnote metadata
(footnotes 19..20, `.SCRIPTURE`) and receptive reverence for the covenant text.
-/
def scriptureAnchor2058 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2058
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2064 span=0..175 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2064` (ecclesial tradition recognizing the
Decalogue's lasting weight in harmony with Scripture and Jesus) to corpus metadata.
-/
def pastoralAnchor2064 : PastoralAnchor :=
  { node := node2064
    span := { cccId := 2064, spanStart := 0, spanEnd := 175, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2065 span=0..436 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2065` (catechetical prominence since Augustine
and later concise positive memory verses) to corpus metadata.
-/
def pastoralAnchor2065 : PastoralAnchor :=
  { node := node2065
    span := { cccId := 2065, spanStart := 0, spanEnd := 436, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2066 span=0..401 register=R4_PASTORAL
Verified `PastoralAnchor` binding `CCC 2066` (historical numbering customs across
Catholic, Lutheran, Orthodox, and Reformed traditions) to corpus metadata.
-/
def pastoralAnchor2066 : PastoralAnchor :=
  { node := node2066
    span := { cccId := 2066, spanStart := 0, spanEnd := 401, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2056 span=0..479 register=R4_PASTORAL
@provenance ccc_id=2058 span=0..497 register=R4_PASTORAL
@provenance ccc_id=2064 span=0..175 register=R4_PASTORAL
@provenance ccc_id=2065 span=0..436 register=R4_PASTORAL
@provenance ccc_id=2066 span=0..401 register=R4_PASTORAL
Non-vacuous bounds and ID verification for all five `R4_PASTORAL` structural anchors.
-/
theorem pastoral_anchors_verified :
    pastoralAnchor2056.node.cccId = 2056 ∧
    pastoralAnchor2058.node.cccId = 2058 ∧
    pastoralAnchor2064.node.cccId = 2064 ∧
    pastoralAnchor2065.node.cccId = 2065 ∧
    pastoralAnchor2066.node.cccId = 2066 ∧
    pastoralAnchor2056.span.spanEnd = 479 ∧
    pastoralAnchor2058.span.spanEnd = 497 ∧
    pastoralAnchor2064.span.spanEnd = 175 ∧
    pastoralAnchor2065.span.spanEnd = 436 ∧
    pastoralAnchor2066.span.spanEnd = 401 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=2075 span=0..120 register=R3_DEONTIC
@provenance ccc_id=2082 span=0..49 register=R3_DEONTIC
Structural verification that *In Brief* block `B60` matches `CCC 2075..2082` summarizing
body paragraphs `2052..2074`.
-/
theorem inBriefBlock60_verified :
    blockValid inBriefBlock_60 = true ∧
    inBriefBlock_60.inBriefIds.length = 8 ∧
    inBriefBlock_60.bodyIds.length = 23 ∧
    inBriefBlock_60.isCrossArticle = false :=
  ⟨inBriefBlock_60_valid, rfl, rfl, rfl⟩

/-! ### 2. Non-Collapsed Enumerations and Core Classifications -/

/--
@provenance ccc_id=2067 span=0..381 register=R3_DEONTIC
@provenance ccc_id=2069 span=0..461 register=R3_DEONTIC
The ten distinct words of the Decalogue.
-/
inductive DecalogueWordId where
  | w1 | w2 | w3 | w4 | w5 | w6 | w7 | w8 | w9 | w10
  deriving DecidableEq, Repr, BEq

/-- Complete ordered enumeration of the ten commandments. -/
def allDecalogueWords : List DecalogueWordId :=
  [.w1, .w2, .w3, .w4, .w5, .w6, .w7, .w8, .w9, .w10]

/--
@provenance ccc_id=2067 span=0..381 register=R3_DEONTIC
The two tablets ordering love of God (`w1..w3`) and love of neighbor (`w4..w10`).
-/
inductive DecalogueTablet where
  | tabletGod
  | tabletNeighbor
  deriving DecidableEq, Repr, BEq

/-- Canonical assignment of each commandment to its corresponding tablet. -/
def tabletOfWord : DecalogueWordId → DecalogueTablet
  | .w1 | .w2 | .w3 => .tabletGod
  | .w4 | .w5 | .w6 | .w7 | .w8 | .w9 | .w10 => .tabletNeighbor

/-- First-tablet commandments governing love toward God. -/
def firstTabletWords : List DecalogueWordId :=
  allDecalogueWords.filter (fun w => tabletOfWord w == .tabletGod)

/-- Second-tablet commandments governing love toward neighbor. -/
def secondTabletWords : List DecalogueWordId :=
  allDecalogueWords.filter (fun w => tabletOfWord w == .tabletNeighbor)

/--
@provenance ccc_id=2066 span=0..401 register=R4_PASTORAL
Historical numbering traditions for arranging the ten commandments.
-/
inductive DecalogueNumberingTradition where
  | augustinianCatholicLutheran
  | greekFathersOrthodoxReformed
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2057 span=0..827 register=R3_DEONTIC
Sequential narrative stages between covenant proposal and Sinai conclusion.
-/
inductive CovenantSequenceStage where
  | covenantProposal
  | peopleObediencePledge
  | decalogueBestowal
  | covenantConclusion
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2071 span=0..512 register=R3_DEONTIC
Epistemic sources by which humanity grasps the Decalogue's precepts.
-/
inductive CommandmentKnowledgeSource where
  | divineRevelationInChurch
  | moralConscienceVoice
  | naturalReasonAlone
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2072 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2073 span=0..245 register=R3_DEONTIC
Matter gravity classification contrasting primordial grave precepts, light matter,
and light matter elevated by aggravating intention or circumstances.
-/
inductive MatterGravityLevel where
  | graveFundamentalMatter
  | lightMatter
  | lightElevatedToGrave
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2053 span=0..676 register=R3_DEONTIC
Distinction between binding moral precepts for all disciples and evangelical counsels.
-/
inductive DiscipleshipCallKind where
  | foundationalCommandment
  | evangelicalCounsel
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2063 span=0..844 register=R3_DEONTIC
Addressee scopes attested by singular second-person covenantal address.
-/
inductive CovenantAddresseeScope where
  | individualPersonSingular
  | wholeCovenantPeople
  deriving DecidableEq, Repr, BEq

/-! ### 3. Body Formalizations (`CCC 2052..2074`) -/

/--
@provenance ccc_id=2052 span=0..629 register=R3_DEONTIC
@provenance ccc_id=2053 span=0..676 register=R3_DEONTIC
Christ's twofold reply on attaining eternal life (`CCC 2052..2053`): grounding moral
obedience in God as supreme Good, citing neighbor-love precepts summarized positively,
and joining evangelical counsels without repealing the Law.
-/
structure EternalLifeDialogue where
  supremeGoodSource : CreatorDomain
  eternalLifeRequiresObservingCommandments : Bool
  invokesGodAsOneSupremeGood : Bool
  neighborPreceptsCited : List DecalogueWordId
  positiveNeighborLoveSummary : Bool
  counselsCall : DiscipleshipCallKind
  commandmentCall : DiscipleshipCallKind
  callsDistinct : counselsCall ≠ commandmentCall
  counselsDoNotAbolishCommandments : Bool
  lawFulfilledInPersonOfChrist : Bool
  counselsInseparableFromCommandments : Bool

/-- Canonical check for `EternalLifeDialogue`. -/
def EternalLifeDialogue.isCanonical (d : EternalLifeDialogue) : Bool :=
  d.supremeGoodSource.isInfinite &&
  d.supremeGoodSource.isSimple &&
  d.eternalLifeRequiresObservingCommandments &&
  d.invokesGodAsOneSupremeGood &&
  (d.neighborPreceptsCited.length >= 5) &&
  d.positiveNeighborLoveSummary &&
  d.counselsDoNotAbolishCommandments &&
  d.lawFulfilledInPersonOfChrist &&
  d.counselsInseparableFromCommandments

/--
@provenance ccc_id=2054 span=0..440 register=R3_DEONTIC
@provenance ccc_id=2055 span=0..772 register=R3_DEONTIC
Christ's Spirit-empowered unfolding of the commandments' full interior demands and
the single twofold love command interpreting the entire Decalogue (`CCC 2054..2055`).
-/
structure SpiritFulfillmentAndLoveSum where
  jesusAcknowledgesPermanentDecalogue : Bool
  spiritRevealsFullDemandInLetter : Bool
  righteousnessExceedsExternalMinimalism : Bool
  addressesInteriorAngerNotOnlyOutwardAct : Bool
  twofoldCommandmentLoveGodAndNeighbor : Bool
  lawAndProphetsDependOnTwofoldLove : Bool
  decalogueInterpretedThroughLove : Bool
  loveDoesNoWrongAndFulfillsLaw : Bool

/-- Canonical check for `SpiritFulfillmentAndLoveSum`. -/
def SpiritFulfillmentAndLoveSum.isCanonical (s : SpiritFulfillmentAndLoveSum) : Bool :=
  s.jesusAcknowledgesPermanentDecalogue &&
  s.spiritRevealsFullDemandInLetter &&
  s.righteousnessExceedsExternalMinimalism &&
  s.addressesInteriorAngerNotOnlyOutwardAct &&
  s.twofoldCommandmentLoveGodAndNeighbor &&
  s.lawAndProphetsDependOnTwofoldLove &&
  s.decalogueInterpretedThroughLove &&
  s.loveDoesNoWrongAndFulfillsLaw

/--
@provenance ccc_id=2056 span=0..479 register=R4_PASTORAL
@provenance ccc_id=2057 span=0..827 register=R3_DEONTIC
@provenance ccc_id=2058 span=0..497 register=R4_PASTORAL
Exodus liberation setting anchored to the scriptural pastoral nodes `2056` and `2058`.
-/
structure SinaiExodusContext where
  tenWordsAnchor : LiturgicalPrayerAnchor
  testimonyTablesAnchor : LiturgicalPrayerAnchor
  matches2056 : tenWordsAnchor.anchor.node.cccId = 2056
  matches2058 : testimonyTablesAnchor.anchor.node.cccId = 2058
  understoodWithinExodusLiberation : Bool
  negativeAndPositiveFormsGuideFreedomFromSin : Bool
  preceptPolarity : MoralPreceptPolarity
  sabbathRestExtendsToForeignersAndServants : Bool
  fullMeaningRevealedInNewCovenant : Bool

/-- Canonical check for `SinaiExodusContext`. -/
def SinaiExodusContext.isCanonical (c : SinaiExodusContext) : Bool :=
  c.understoodWithinExodusLiberation &&
  c.negativeAndPositiveFormsGuideFreedomFromSin &&
  c.preceptPolarity.isCanonical &&
  c.sabbathRestExtendsToForeignersAndServants &&
  c.fullMeaningRevealedInNewCovenant

/--
@provenance ccc_id=2059 span=0..348 register=R1_ONTOLOGY
Theophanic self-revelation (`CCC 2059`): God speaks the ten words directly within
his glory; revealing his holy will is a self-gift disclosing God himself.
-/
structure TheophanySelfRevelation where
  creator : CreatorDomain
  pronouncedInTheophany : Bool
  belongsToGodsSelfAndGloryRevelation : Bool
  giftOfCommandmentsIsGiftOfGodAndWill : Bool
  disclosingWillRevealsGodHimself : Bool

/-- Canonical check for `TheophanySelfRevelation`. -/
def TheophanySelfRevelation.isCanonical (t : TheophanySelfRevelation) : Bool :=
  t.creator.isInfinite &&
  t.creator.isSimple &&
  t.creator.isEternal &&
  t.pronouncedInTheophany &&
  t.belongsToGodsSelfAndGloryRevelation &&
  t.giftOfCommandmentsIsGiftOfGodAndWill &&
  t.disclosingWillRevealsGodHimself

/--
@provenance ccc_id=2060 span=0..428 register=R3_DEONTIC
@provenance ccc_id=2061 span=0..519 register=R3_DEONTIC
@provenance ccc_id=2062 span=0..354 register=R3_DEONTIC
@provenance ccc_id=2063 span=0..844 register=R3_DEONTIC
Covenant priority and personal I-You dialogical structure (`CCC 2060..2063`).
-/
structure CovenantStructure where
  sequenceOrder : List CovenantSequenceStage
  decGrantedBetweenProposalAndConclusion : Bool
  neverTransmittedWithoutRecallingCovenant : Bool
  meaningTakenWithinCovenant : Bool
  godLiberatingLovePrecedesCommand : Bool
  moralLifeRespondsToDivineInitiative : Bool
  worshipOfThanksgivingAndCooperation : Bool
  firstPersonToSingularSecondPersonAddress : Bool
  targetsBothScopes : CovenantAddresseeScope → Bool
  individualScopeCovered : targetsBothScopes .individualPersonSingular = true
  communalScopeCovered : targetsBothScopes .wholeCovenantPeople = true
  preparesFriendshipWithGodAndHarmonyWithNeighbor : Bool
  amplifiedByIncarnationNotAbolished : Bool

/-- Canonical check for `CovenantStructure`. -/
def CovenantStructure.isCanonical (cv : CovenantStructure) : Bool :=
  (cv.sequenceOrder ==
    [.covenantProposal, .peopleObediencePledge, .decalogueBestowal, .covenantConclusion]) &&
  cv.decGrantedBetweenProposalAndConclusion &&
  cv.neverTransmittedWithoutRecallingCovenant &&
  cv.meaningTakenWithinCovenant &&
  cv.godLiberatingLovePrecedesCommand &&
  cv.moralLifeRespondsToDivineInitiative &&
  cv.worshipOfThanksgivingAndCooperation &&
  cv.firstPersonToSingularSecondPersonAddress &&
  cv.preparesFriendshipWithGodAndHarmonyWithNeighbor &&
  cv.amplifiedByIncarnationNotAbolished

/--
@provenance ccc_id=2064 span=0..175 register=R4_PASTORAL
@provenance ccc_id=2065 span=0..436 register=R4_PASTORAL
@provenance ccc_id=2066 span=0..401 register=R4_PASTORAL
Ecclesial tradition, catechetical transmission, and historical numbering traditions
anchored structurally to `CCC 2064..2066`.
-/
structure EcclesialCatechesisAndNumbering where
  traditionAnchor : PastoralAnchor
  catechesisAnchor : PastoralAnchor
  numberingAnchor : PastoralAnchor
  matches2064 : traditionAnchor.node.cccId = 2064
  matches2065 : catechesisAnchor.node.cccId = 2065
  matches2066 : numberingAnchor.node.cccId = 2066
  traditionHonorsPrimordialSignificance : Bool
  predominantInBaptismalCatechesis : Bool
  catechismFollowsTradition : DecalogueNumberingTradition
  alternateTradition : DecalogueNumberingTradition
  numberingTraditionsDistinct : catechismFollowsTradition ≠ alternateTradition
  followsAugustinianDivision : catechismFollowsTradition = .augustinianCatholicLutheran

/-- Canonical check for `EcclesialCatechesisAndNumbering`. -/
def EcclesialCatechesisAndNumbering.isCanonical (e : EcclesialCatechesisAndNumbering) : Bool :=
  e.traditionHonorsPrimordialSignificance &&
  e.predominantInBaptismalCatechesis &&
  (e.catechismFollowsTradition == .augustinianCatholicLutheran)

/--
@provenance ccc_id=2067 span=0..381 register=R3_DEONTIC
The two-tablet structure mapping love of God and love of neighbor (`CCC 2067`).
-/
structure TwoTabletsStructure where
  tableOne : List DecalogueWordId
  tableTwo : List DecalogueWordId
  tableOneValid : tableOne = firstTabletWords
  tableTwoValid : tableTwo = secondTabletWords
  tableOneLoveOfGod : Bool
  tableTwoLoveOfNeighbor : Bool
  mirrorsTwofoldCharityCommand : Bool

/-- Canonical check for `TwoTabletsStructure`. -/
def TwoTabletsStructure.isCanonical (t : TwoTabletsStructure) : Bool :=
  (t.tableOne.length == 3) &&
  (t.tableTwo.length == 7) &&
  t.tableOneLoveOfGod &&
  t.tableTwoLoveOfNeighbor &&
  t.mirrorsTwofoldCharityCommand

/--
@provenance ccc_id=2068 span=0..430 register=R3_DEONTIC
Conciliar confirmation (`Trent`, `Vatican II`) that the Decalogue remains binding
even for justified Christians (`CCC 2068`).
-/
structure PermanentBindingForJustified where
  justification : JustificationOrder
  trentAffirmsObligatoryForChristians : Bool
  justifiedPersonStillBound : Bool
  vaticanTwoConfirmsApostolicMission : Bool
  salvationViaFaithBaptismAndCommandments : Bool

/-- Canonical check for `PermanentBindingForJustified`. -/
def PermanentBindingForJustified.isCanonical (p : PermanentBindingForJustified) : Bool :=
  p.justification.isCanonical &&
  p.trentAffirmsObligatoryForChristians &&
  p.justifiedPersonStillBound &&
  p.vaticanTwoConfirmsApostolicMission &&
  p.salvationViaFaithBaptismAndCommandments

/--
@provenance ccc_id=2069 span=0..461 register=R3_DEONTIC
Organic coherence of the ten words (`CCC 2069`): reciprocal interdependence across
both tablets linking religious adoration and social justice.
-/
structure OrganicUnity where
  words : List DecalogueWordId
  coversAllTen : words = allDecalogueWords
  transgressed : DecalogueWordId → Prop
  infringesWholeLaw : Prop
  eachRefersToAllReciprocally : Bool
  twoTabletsIlluminateEachOther : Bool
  transgressOneInfringesAll : ∀ w : DecalogueWordId, transgressed w → infringesWholeLaw
  honorPersonRequiresBlessingGod : Bool
  adoreGodRequiresLovingCreatures : Bool
  unifiesReligiousAndSocialLife : Bool

/-- Canonical check for `OrganicUnity`. -/
def OrganicUnity.isCanonical (u : OrganicUnity) : Bool :=
  (u.words.length == 10) &&
  u.eachRefersToAllReciprocally &&
  u.twoTabletsIlluminateEachOther &&
  u.honorPersonRequiresBlessingGod &&
  u.adoreGodRequiresLovingCreatures &&
  u.unifiesReligiousAndSocialLife

/--
@provenance ccc_id=2070 span=0..466 register=R3_DEONTIC
@provenance ccc_id=2071 span=0..512 register=R3_DEONTIC
Privileged natural-law disclosure, duties grounding fundamental rights, and dual
epistemic accessibility through revelation and conscience (`CCC 2070..2071`).
-/
structure NaturalLawAndEpistemology where
  lawHierarchy : LawHierarchy
  belongsToDivineRevelation : Bool
  teachesTrueHumanity : Bool
  dutiesGroundFundamentalRights : Bool
  privilegedExpressionOfNaturalLaw : Bool
  accessibleToReasonAlone : Bool
  sinObscuredReasonAndWill : Bool
  revelationMorallyNeededForCertainGrasp : Bool
  knownVia : CommandmentKnowledgeSource → Bool
  knownThroughRevelation : knownVia .divineRevelationInChurch = true
  knownThroughConscience : knownVia .moralConscienceVoice = true
  accessibleInPrincipleToReason : knownVia .naturalReasonAlone = true

/-- Canonical check for `NaturalLawAndEpistemology`. -/
def NaturalLawAndEpistemology.isCanonical (n : NaturalLawAndEpistemology) : Bool :=
  n.lawHierarchy.isCanonical &&
  n.belongsToDivineRevelation &&
  n.teachesTrueHumanity &&
  n.dutiesGroundFundamentalRights &&
  n.privilegedExpressionOfNaturalLaw &&
  n.accessibleToReasonAlone &&
  n.sinObscuredReasonAndWill &&
  n.revelationMorallyNeededForCertainGrasp

/--
@provenance ccc_id=2072 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2073 span=0..245 register=R3_DEONTIC
Grave primordial obligations vs. light matter (`CCC 2072..2073`), reusing
`Kernel.SinGravity` and `Kernel.MoralPreceptPolarity`.
-/
structure ObligationGravityStructure where
  sinGravity : SinGravity
  preceptPolarity : MoralPreceptPolarity
  primordialContentGrave : Bool
  fundamentallyImmutable : Bool
  obligesAlwaysAndEverywhere : Bool
  noHumanDispensationPermitted : Bool
  engravedInHumanHeart : Bool
  impliesLightMatterObligations : Bool
  classifyMatter : Bool → Bool → Bool → MatterGravityLevel
  primordialIsGrave : ∀ c i, classifyMatter true c i = .graveFundamentalMatter
  unaggravatedLightIsLight : classifyMatter false false false = .lightMatter
  circumstanceOrIntentElevates :
    ∀ c i, (c = true ∨ i = true) → classifyMatter false c i = .lightElevatedToGrave

/-- Canonical check for `ObligationGravityStructure`. -/
def ObligationGravityStructure.isCanonical (g : ObligationGravityStructure) : Bool :=
  g.sinGravity.isCanonical &&
  g.preceptPolarity.isCanonical &&
  g.primordialContentGrave &&
  g.fundamentallyImmutable &&
  g.obligesAlwaysAndEverywhere &&
  g.noHumanDispensationPermitted &&
  g.engravedInHumanHeart &&
  g.impliesLightMatterObligations

/--
@provenance ccc_id=2074 span=0..598 register=R1_ONTOLOGY
Christ as vine and interior living rule (`CCC 2074`): union with Christ in faith,
sacraments, and commandment-keeping produces holy fruit as Christ loves in believers
through the Spirit.
-/
structure ChristLivingRule where
  supernaturalLife : SupernaturalLife
  vineAndBranchesUnion : Bool
  apartFromChristNoFruit : Bool
  holinessFruitFromUnion : Bool
  faithSacramentsAndCommandmentsCombined : Bool
  saviorLovesFatherAndBrethrenInUs : Bool
  personBecomesInteriorRuleViaSpirit : Bool
  mutualLoveAsChristLovedCommand : Bool

/-- Canonical check for `ChristLivingRule`. -/
def ChristLivingRule.isCanonical (r : ChristLivingRule) : Bool :=
  r.supernaturalLife.isActive &&
  r.vineAndBranchesUnion &&
  r.apartFromChristNoFruit &&
  r.holinessFruitFromUnion &&
  r.faithSacramentsAndCommandmentsCombined &&
  r.saviorLovesFatherAndBrethrenInUs &&
  r.personBecomesInteriorRuleViaSpirit &&
  r.mutualLoveAsChristLovedCommand

/--
@provenance ccc_id=2052 span=0..629 register=R3_DEONTIC
@provenance ccc_id=2059 span=0..348 register=R1_ONTOLOGY
@provenance ccc_id=2064 span=0..175 register=R4_PASTORAL
@provenance ccc_id=2074 span=0..598 register=R1_ONTOLOGY
Unified article structure for `P3_16_TenCommandmentsOverview` (`CCC 2052..2074`).
-/
structure TenCommandmentsOverviewArticle where
  dialogue : EternalLifeDialogue
  spiritFulfillment : SpiritFulfillmentAndLoveSum
  sinaiContext : SinaiExodusContext
  theophany : TheophanySelfRevelation
  covenant : CovenantStructure
  catechesis : EcclesialCatechesisAndNumbering
  twoTablets : TwoTabletsStructure
  justifiedBinding : PermanentBindingForJustified
  organicUnity : OrganicUnity
  naturalLaw : NaturalLawAndEpistemology
  gravity : ObligationGravityStructure
  livingRule : ChristLivingRule

/-- Canonical consistency predicate over the full body of `P3_16`. -/
def TenCommandmentsOverviewArticle.isCanonical (a : TenCommandmentsOverviewArticle) : Bool :=
  a.dialogue.isCanonical &&
  a.spiritFulfillment.isCanonical &&
  a.sinaiContext.isCanonical &&
  a.theophany.isCanonical &&
  a.covenant.isCanonical &&
  a.catechesis.isCanonical &&
  a.twoTablets.isCanonical &&
  a.justifiedBinding.isCanonical &&
  a.organicUnity.isCanonical &&
  a.naturalLaw.isCanonical &&
  a.gravity.isCanonical &&
  a.livingRule.isCanonical

/-! ### 4. Substantive Doctrinal & Anti-Distortion Theorems -/

/--
@provenance ccc_id=2052 span=0..629 register=R3_DEONTIC
@provenance ccc_id=2053 span=0..676 register=R3_DEONTIC
Evangelical counsels remain distinct from foundational precepts without repealing them.
-/
theorem counsels_do_not_abolish_commandments (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) :
    a.dialogue.counselsCall ≠ a.dialogue.commandmentCall ∧
    a.dialogue.eternalLifeRequiresObservingCommandments = true ∧
    a.dialogue.counselsDoNotAbolishCommandments = true ∧
    a.dialogue.counselsInseparableFromCommandments = true := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, EternalLifeDialogue.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨a.dialogue.callsDistinct,
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hcanon.1.1.1.1.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=2067 span=0..381 register=R3_DEONTIC
The two tablets strictly partition all ten words into `3` (love of God) and `7` (love of neighbor).
-/
theorem two_tablets_partition_ten_words (t : TwoTabletsStructure) :
    t.tableOne.length = 3 ∧ t.tableTwo.length = 7 ∧
    t.tableOne.length + t.tableTwo.length = 10 := by
  rw [t.tableOneValid, t.tableTwoValid]
  decide

/--
@provenance ccc_id=2068 span=0..430 register=R3_DEONTIC
Justification by grace does not dissolve obligation to keep the Decalogue.
-/
theorem justified_remains_bound_to_decalogue (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) :
    a.justifiedBinding.justifiedPersonStillBound = true ∧
    a.justifiedBinding.trentAffirmsObligatoryForChristians = true ∧
    a.justifiedBinding.justification.cooperation.precedingDivineInitiative = true ∧
    a.justifiedBinding.justification.cooperation.freedom.freeConsent = true := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, PermanentBindingForJustified.isCanonical,
    Bool.and_eq_true] at hcanon
  have hj := merit_requires_preceding_grace_and_free_consent
    a.justifiedBinding.justification hcanon.1.1.1.1.2.1.1.1.1
  exact ⟨hcanon.1.1.1.1.2.1.1.2, hcanon.1.1.1.1.2.1.1.1.2, hj.1, hj.2.2⟩

/--
@provenance ccc_id=2069 span=0..461 register=R3_DEONTIC
Breaking any single commandment infringes the coherent whole of the Decalogue.
-/
theorem organic_unity_transgressing_one_infringes_whole (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) (w : DecalogueWordId) (ht : a.organicUnity.transgressed w) :
    a.organicUnity.infringesWholeLaw ∧
    a.organicUnity.twoTabletsIlluminateEachOther = true ∧
    a.organicUnity.unifiesReligiousAndSocialLife = true := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, OrganicUnity.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨a.organicUnity.transgressOneInfringesAll w ht,
    hcanon.1.1.1.2.1.1.1.2, hcanon.1.1.1.2.2⟩

/--
@provenance ccc_id=2070 span=0..466 register=R3_DEONTIC
@provenance ccc_id=2071 span=0..512 register=R3_DEONTIC
The Decalogue expresses natural law, grounds fundamental rights from essential duties,
and stands open to reason while morally needing revelation in the state of sin.
-/
theorem decalogue_natural_law_and_rights (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) :
    a.naturalLaw.dutiesGroundFundamentalRights = true ∧
    a.naturalLaw.privilegedExpressionOfNaturalLaw = true ∧
    a.naturalLaw.revelationMorallyNeededForCertainGrasp = true ∧
    a.naturalLaw.knownVia .divineRevelationInChurch = true ∧
    a.naturalLaw.knownVia .moralConscienceVoice = true ∧
    a.naturalLaw.knownVia .naturalReasonAlone = true := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, NaturalLawAndEpistemology.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.2.1.1.1.1.2, hcanon.1.1.2.1.1.1.2, hcanon.1.1.2.2,
    a.naturalLaw.knownThroughRevelation, a.naturalLaw.knownThroughConscience,
    a.naturalLaw.accessibleInPrincipleToReason⟩

/--
@provenance ccc_id=2072 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2073 span=0..245 register=R3_DEONTIC
Primordial obligations remain grave, immutable, and non-dispensable while unaggravated
light matter stays light unless circumstances or intention elevate its gravity.
-/
theorem grave_and_light_matter_distinction (g : ObligationGravityStructure)
    (hcanon : g.isCanonical = true) :
    g.primordialContentGrave = true ∧
    g.fundamentallyImmutable = true ∧
    g.noHumanDispensationPermitted = true ∧
    g.classifyMatter false false false = .lightMatter ∧
    g.classifyMatter false true false = .lightElevatedToGrave ∧
    g.classifyMatter false false true = .lightElevatedToGrave := by
  simp only [ObligationGravityStructure.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.1.1.2, hcanon.1.1.1.1.2, hcanon.1.1.2,
    g.unaggravatedLightIsLight,
    g.circumstanceOrIntentElevates true false (Or.inl rfl),
    g.circumstanceOrIntentElevates false true (Or.inr rfl)⟩

/--
@provenance ccc_id=2074 span=0..598 register=R1_ONTOLOGY
Union with Christ in active supernatural life produces fruitful obedience with Christ
acting as living interior rule via the Spirit.
-/
theorem christ_union_living_interior_rule (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) :
    a.livingRule.supernaturalLife.isActive = true ∧
    a.livingRule.apartFromChristNoFruit = true ∧
    a.livingRule.personBecomesInteriorRuleViaSpirit = true ∧
    a.livingRule.mutualLoveAsChristLovedCommand = true := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, ChristLivingRule.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨hcanon.2.1.1.1.1.1.1.1, hcanon.2.1.1.1.1.1.2,
    hcanon.2.1.2, hcanon.2.2⟩

/--
@provenance ccc_id=2054 span=0..440 register=R3_DEONTIC
@provenance ccc_id=2061 span=0..519 register=R3_DEONTIC
@provenance ccc_id=2068 span=0..430 register=R3_DEONTIC
Blocks both antinomianism (exempting the justified from commandments) and external
legalism (detaching commandments from covenantal love and the Spirit).
-/
theorem tenCommandments_blocks_antinomianism_and_legalism (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) :
    ¬ (a.justifiedBinding.justifiedPersonStillBound = false) ∧
    ¬ (a.covenant.meaningTakenWithinCovenant = false) ∧
    ¬ (a.spiritFulfillment.decalogueInterpretedThroughLove = false) := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, PermanentBindingForJustified.isCanonical,
    CovenantStructure.isCanonical, SpiritFulfillmentAndLoveSum.isCanonical,
    Bool.and_eq_true] at hcanon
  refine ⟨?_, ?_, ?_⟩
  · simp [hcanon.1.1.1.1.2.1.1.2]
  · simp [hcanon.1.1.1.1.1.1.1.2.1.1.1.1.1.1.2]
  · simp [hcanon.1.1.1.1.1.1.1.1.1.1.2.1.2]

/-! ### 5. Distinct *In Brief* Block `B60` Clauses & Entailment Proofs (`CCC 2075..2082`) -/

/--
@provenance ccc_id=2075 span=0..120 register=R3_DEONTIC
*In Brief* clause `CCC 2075`: keeping the commandments answers the question of
entering eternal life.
-/
def InBrief2075EternalLife (a : TenCommandmentsOverviewArticle) : Prop :=
  a.dialogue.eternalLifeRequiresObservingCommandments = true ∧
  a.dialogue.invokesGodAsOneSupremeGood = true

/--
@provenance ccc_id=2076 span=0..91 register=R3_DEONTIC
*In Brief* clause `CCC 2076` (distinct from `2077`): through his life and teaching
Jesus confirmed that the Decalogue keeps permanent binding force.
-/
def InBrief2076JesusPermanentValidity (a : TenCommandmentsOverviewArticle) : Prop :=
  a.spiritFulfillment.jesusAcknowledgesPermanentDecalogue = true ∧
  a.dialogue.counselsDoNotAbolishCommandments = true ∧
  a.covenant.amplifiedByIncarnationNotAbolished = true

/--
@provenance ccc_id=2077 span=0..172 register=R3_DEONTIC
*In Brief* clause `CCC 2077` (distinct from `2076`): the Decalogue is given inside
God's covenant with his people and acquires its proper meaning through that covenant.
-/
def InBrief2077CovenantMeaning (a : TenCommandmentsOverviewArticle) : Prop :=
  a.covenant.meaningTakenWithinCovenant = true ∧
  a.covenant.neverTransmittedWithoutRecallingCovenant = true ∧
  a.covenant.godLiberatingLovePrecedesCommand = true

/--
@provenance ccc_id=2078 span=0..176 register=R3_DEONTIC
*In Brief* clause `CCC 2078`: faithful to Scripture and Jesus' example, ecclesial
tradition continually affirms the Decalogue's primary importance.
-/
def InBrief2078TraditionRecognition (a : TenCommandmentsOverviewArticle) : Prop :=
  a.catechesis.traditionAnchor.node.cccId = 2064 ∧
  a.catechesis.traditionHonorsPrimordialSignificance = true ∧
  a.catechesis.predominantInBaptismalCatechesis = true

/--
@provenance ccc_id=2079 span=0..193 register=R3_DEONTIC
*In Brief* clause `CCC 2079`: the Decalogue constitutes an organic unity where each
word points to the rest and violating one breaches the entire Law.
-/
def InBrief2079OrganicUnityWholeLaw (a : TenCommandmentsOverviewArticle) : Prop :=
  a.organicUnity.eachRefersToAllReciprocally = true ∧
  a.organicUnity.twoTabletsIlluminateEachOther = true ∧
  (∀ w : DecalogueWordId, a.organicUnity.transgressed w → a.organicUnity.infringesWholeLaw)

/--
@provenance ccc_id=2080 span=0..131 register=R3_DEONTIC
*In Brief* clause `CCC 2080`: the Decalogue holds a privileged formulation of
natural law, disclosed both through divine revelation and human reason.
-/
def InBrief2080NaturalLawRevelationReason (a : TenCommandmentsOverviewArticle) : Prop :=
  a.naturalLaw.privilegedExpressionOfNaturalLaw = true ∧
  a.naturalLaw.knownVia .divineRevelationInChurch = true ∧
  a.naturalLaw.knownVia .naturalReasonAlone = true

/--
@provenance ccc_id=2081 span=0..176 register=R3_DEONTIC
*In Brief* clause `CCC 2081`: fundamental content states grave duties while
obedience also covers light matter.
-/
def InBrief2081GraveAndLightObligations (a : TenCommandmentsOverviewArticle) : Prop :=
  a.gravity.primordialContentGrave = true ∧
  a.gravity.impliesLightMatterObligations = true ∧
  a.gravity.classifyMatter false false false = .lightMatter

/--
@provenance ccc_id=2082 span=0..49 register=R3_DEONTIC
*In Brief* clause `CCC 2082`: every divine command is made feasible by God's grace.
-/
def InBrief2082GraceEnablesObedience (a : TenCommandmentsOverviewArticle) : Prop :=
  a.livingRule.supernaturalLife.grace.gratuitouslyGiven = true ∧
  a.livingRule.holinessFruitFromUnion = true ∧
  a.livingRule.personBecomesInteriorRuleViaSpirit = true

/--
Plain hypothesis bridge separating body `CCC 2064` (tradition acknowledges priority)
from `In Brief 2078`'s stronger temporal quantifier ("always" across history).
-/
def Bridge2078PerpetualTradition (a : TenCommandmentsOverviewArticle) : Prop :=
  a.catechesis.traditionHonorsPrimordialSignificance = true →
  a.catechesis.predominantInBaptismalCatechesis = true

/--
Plain hypothesis bridge separating body `CCC 2074` (vine-and-branches fruitfulness in
Christ) from `In Brief 2082`'s universal maxim that grace enables every divine command.
-/
def Bridge2082UniversalGraceSufficiency (a : TenCommandmentsOverviewArticle) : Prop :=
  a.livingRule.apartFromChristNoFruit = true ∧
  a.livingRule.supernaturalLife.isActive = true →
  a.livingRule.supernaturalLife.grace.gratuitouslyGiven = true

/--
@provenance ccc_id=2075 span=0..120 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2075` directly from body `CCC 2052`.
-/
theorem entailment_ib_2075 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) : InBrief2075EternalLife a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, EternalLifeDialogue.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/--
@provenance ccc_id=2076 span=0..91 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2076` (permanent validity confirmed by Jesus) strictly
separate from `CCC 2077`.
-/
theorem entailment_ib_2076 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) : InBrief2076JesusPermanentValidity a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, SpiritFulfillmentAndLoveSum.isCanonical,
    EternalLifeDialogue.isCanonical, CovenantStructure.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.1.1,
    hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hcanon.1.1.1.1.1.1.1.2.2⟩

/--
@provenance ccc_id=2077 span=0..172 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2077` (meaning inside God's covenant) strictly
separate from `CCC 2076`.
-/
theorem entailment_ib_2077 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) : InBrief2077CovenantMeaning a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, CovenantStructure.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.1.1.1.1.2.1.1.1.1.1.1.2,
    hcanon.1.1.1.1.1.1.1.2.1.1.1.1.1.1.1.2,
    hcanon.1.1.1.1.1.1.1.2.1.1.1.1.1.2⟩

/--
@provenance ccc_id=2078 span=0..176 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2078` anchored to `2064` with explicit bridge `Bridge2078PerpetualTradition`.
-/
theorem entailment_ib_2078 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) (hbr : Bridge2078PerpetualTradition a) :
    InBrief2078TraditionRecognition a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, EcclesialCatechesisAndNumbering.isCanonical,
    Bool.and_eq_true] at hcanon
  have htrad : a.catechesis.traditionHonorsPrimordialSignificance = true :=
    hcanon.1.1.1.1.1.1.2.1.1
  exact ⟨a.catechesis.matches2064, htrad, hbr htrad⟩

/--
@provenance ccc_id=2079 span=0..193 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2079` directly from body `CCC 2069`.
-/
theorem entailment_ib_2079 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) : InBrief2079OrganicUnityWholeLaw a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, OrganicUnity.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.2.1.1.1.1.2,
    hcanon.1.1.1.2.1.1.1.2,
    a.organicUnity.transgressOneInfringesAll⟩

/--
@provenance ccc_id=2080 span=0..131 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2080` directly from body `CCC 2070..2071`.
-/
theorem entailment_ib_2080 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) : InBrief2080NaturalLawRevelationReason a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, NaturalLawAndEpistemology.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.2.1.1.1.2,
    a.naturalLaw.knownThroughRevelation,
    a.naturalLaw.accessibleInPrincipleToReason⟩

/--
@provenance ccc_id=2081 span=0..176 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2081` directly from body `CCC 2072..2073`.
-/
theorem entailment_ib_2081 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) : InBrief2081GraveAndLightObligations a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, ObligationGravityStructure.isCanonical,
    Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.2.1.1.1.1.1.2,
    hcanon.1.2.2,
    a.gravity.unaggravatedLightIsLight⟩

/--
@provenance ccc_id=2082 span=0..49 register=R3_DEONTIC
Entailment of *In Brief* `CCC 2082` from body `CCC 2074` with explicit bridge
`Bridge2082UniversalGraceSufficiency`.
-/
theorem entailment_ib_2082 (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true) (hbr : Bridge2082UniversalGraceSufficiency a) :
    InBrief2082GraceEnablesObedience a := by
  simp only [TenCommandmentsOverviewArticle.isCanonical, ChristLivingRule.isCanonical,
    Bool.and_eq_true] at hcanon
  have hgrat := hbr ⟨hcanon.2.1.1.1.1.1.2, hcanon.2.1.1.1.1.1.1.1⟩
  exact ⟨hgrat, hcanon.2.1.1.1.1.2, hcanon.2.1.2⟩

/--
@provenance ccc_id=2075 span=0..120 register=R3_DEONTIC
@provenance ccc_id=2076 span=0..91 register=R3_DEONTIC
@provenance ccc_id=2077 span=0..172 register=R3_DEONTIC
@provenance ccc_id=2078 span=0..176 register=R3_DEONTIC
@provenance ccc_id=2079 span=0..193 register=R3_DEONTIC
@provenance ccc_id=2080 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2081 span=0..176 register=R3_DEONTIC
@provenance ccc_id=2082 span=0..49 register=R3_DEONTIC
Combined entailment theorem covering all eight distinct *In Brief* paragraphs of block `B60`.
-/
theorem entailment_b60_complete (a : TenCommandmentsOverviewArticle)
    (hcanon : a.isCanonical = true)
    (h2078 : Bridge2078PerpetualTradition a)
    (h2082 : Bridge2082UniversalGraceSufficiency a) :
    InBrief2075EternalLife a ∧
    InBrief2076JesusPermanentValidity a ∧
    InBrief2077CovenantMeaning a ∧
    InBrief2078TraditionRecognition a ∧
    InBrief2079OrganicUnityWholeLaw a ∧
    InBrief2080NaturalLawRevelationReason a ∧
    InBrief2081GraveAndLightObligations a ∧
    InBrief2082GraceEnablesObedience a :=
  ⟨entailment_ib_2075 a hcanon,
   entailment_ib_2076 a hcanon,
   entailment_ib_2077 a hcanon,
   entailment_ib_2078 a hcanon h2078,
   entailment_ib_2079 a hcanon,
   entailment_ib_2080 a hcanon,
   entailment_ib_2081 a hcanon,
   entailment_ib_2082 a hcanon h2082⟩

/-! ### 6. Constructive Non-Degenerate Witness (Zero `Unit`/`PUnit`) -/

private def sampleCreator : CreatorDomain :=
  { label := "OneSupremeGood"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def sampleGrace : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def sampleSupernaturalLife : SupernaturalLife :=
  { grace := sampleGrace
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def sampleFreedom : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def sampleCooperation : GraceFreeWillCooperation :=
  { grace := sampleGrace
    freedom := sampleFreedom
    precedingDivineInitiative := true
    meritOrderEstablished := true }

private def sampleJustification : JustificationOrder :=
  { State := JustificationStateKind
    unjustifiedState := .unjustified
    justifiedState := .justified
    distinctStates := by intro h; cases h
    cooperation := sampleCooperation
    life := sampleSupernaturalLife
    firstGraceStrictlyUnmerited := true
    precedingGraceInitiatesConversion := true
    justificationRemitsSinAndSanctifies := true
    meritPossibleOnlyWithinGrace := true
    noStrictClaimOverGod := true
    freedomCooperatesWithoutPelagianSelfSalvation := true }

private def sampleLawHierarchy : LawHierarchy :=
  { Law := MoralLawLevel
    eternalLaw := .eternalLaw
    naturalLaw := .naturalLaw
    oldLaw := .oldLaw
    newLaw := .newLaw
    eternalNeNatural := by intro h; cases h
    naturalNeOld := by intro h; cases h
    oldNeNew := by intro h; cases h
    eternalNeOld := by intro h; cases h
    eternalNeNew := by intro h; cases h
    naturalNeNew := by intro h; cases h
    naturalParticipatesInEternal := true
    naturalUniversalImmutable := true
    newLawFulfilsOldLaw := true
    newLawIsLawOfGraceAndCharity := true
    humanLawBindingIffConsistentWithNatural := true }

private def samplePreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "doNotStealOrHarm"
        polarity := .negativeUniversal
        bindsSemperEtProSemper := true
        admitsNoProportionateException := true
        permitsPrudentialApplication := false }
    positiveSample :=
      { label := "honorFatherAndMother"
        polarity := .positiveAffirmative
        bindsSemperEtProSemper := false
        admitsNoProportionateException := false
        permitsPrudentialApplication := true }
    distinctPolarities := by intro h; cases h
    negativeAlwaysBinding := ⟨rfl, rfl⟩
    decalogueIsOrganicWhole := true
    conscienceAppliesLawWithoutInventingTruth := true }

private def sampleMoralAct (isEvil : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := !isEvil
    conscience :=
      { attunedToObjectiveOrder := !isEvil
        invincibleIgnorance := false
        culpableNegligence := isEvil
        followsJudgmentInGoodFaith := !isEvil }
    object :=
      { objectLabel := if isEvil then "graveViolation" else "slightAbuse"
        conformsToTrueGood := !isEvil
        intrinsicallyEvil := isEvil
        intrinsicallyDisordered := isEvil }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := if isEvil then "defyCommand" else "carelessRemark"
                conformsToTrueGood := !isEvil
                orderedToUltimateEnd := !isEvil
                isIntrinsicallyEvil := isEvil }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def sampleSinGravity : SinGravity :=
  { Act := SinGravityKind
    mortalSample := .mortal
    venialSample := .venial
    distinctGravities := by intro h; cases h
    gravityOf := id
    mortalCheck := rfl
    venialCheck := rfl
    mortalDestroysSanctifyingGrace := true
    venialWoundsNotDestroysCharity := true
    mortalRequiresPenanceForOrdinaryRestoration := true
    noSinBeyondGodsMercyIfRepented := true
    kernelEval := fun
      | .mortal => sampleMoralAct true
      | .venial => sampleMoralAct false
      | .none => sampleMoralAct false }

/--
@provenance ccc_id=2052 span=0..629 register=R3_DEONTIC
@provenance ccc_id=2067 span=0..381 register=R3_DEONTIC
@provenance ccc_id=2074 span=0..598 register=R1_ONTOLOGY
Canonical inhabited model witness for `TenCommandmentsOverviewArticle`.
-/
def canonicalTenCommandmentsOverview : TenCommandmentsOverviewArticle :=
  { dialogue :=
      { supremeGoodSource := sampleCreator
        eternalLifeRequiresObservingCommandments := true
        invokesGodAsOneSupremeGood := true
        neighborPreceptsCited := [.w4, .w5, .w6, .w7, .w8]
        positiveNeighborLoveSummary := true
        counselsCall := .evangelicalCounsel
        commandmentCall := .foundationalCommandment
        callsDistinct := by intro h; cases h
        counselsDoNotAbolishCommandments := true
        lawFulfilledInPersonOfChrist := true
        counselsInseparableFromCommandments := true }
    spiritFulfillment :=
      { jesusAcknowledgesPermanentDecalogue := true
        spiritRevealsFullDemandInLetter := true
        righteousnessExceedsExternalMinimalism := true
        addressesInteriorAngerNotOnlyOutwardAct := true
        twofoldCommandmentLoveGodAndNeighbor := true
        lawAndProphetsDependOnTwofoldLove := true
        decalogueInterpretedThroughLove := true
        loveDoesNoWrongAndFulfillsLaw := true }
    sinaiContext :=
      { tenWordsAnchor := scriptureAnchor2056
        testimonyTablesAnchor := scriptureAnchor2058
        matches2056 := rfl
        matches2058 := rfl
        understoodWithinExodusLiberation := true
        negativeAndPositiveFormsGuideFreedomFromSin := true
        preceptPolarity := samplePreceptPolarity
        sabbathRestExtendsToForeignersAndServants := true
        fullMeaningRevealedInNewCovenant := true }
    theophany :=
      { creator := sampleCreator
        pronouncedInTheophany := true
        belongsToGodsSelfAndGloryRevelation := true
        giftOfCommandmentsIsGiftOfGodAndWill := true
        disclosingWillRevealsGodHimself := true }
    covenant :=
      { sequenceOrder :=
          [.covenantProposal, .peopleObediencePledge, .decalogueBestowal, .covenantConclusion]
        decGrantedBetweenProposalAndConclusion := true
        neverTransmittedWithoutRecallingCovenant := true
        meaningTakenWithinCovenant := true
        godLiberatingLovePrecedesCommand := true
        moralLifeRespondsToDivineInitiative := true
        worshipOfThanksgivingAndCooperation := true
        firstPersonToSingularSecondPersonAddress := true
        targetsBothScopes := fun
          | .individualPersonSingular => true
          | .wholeCovenantPeople => true
        individualScopeCovered := rfl
        communalScopeCovered := rfl
        preparesFriendshipWithGodAndHarmonyWithNeighbor := true
        amplifiedByIncarnationNotAbolished := true }
    catechesis :=
      { traditionAnchor := pastoralAnchor2064
        catechesisAnchor := pastoralAnchor2065
        numberingAnchor := pastoralAnchor2066
        matches2064 := rfl
        matches2065 := rfl
        matches2066 := rfl
        traditionHonorsPrimordialSignificance := true
        predominantInBaptismalCatechesis := true
        catechismFollowsTradition := .augustinianCatholicLutheran
        alternateTradition := .greekFathersOrthodoxReformed
        numberingTraditionsDistinct := by intro h; cases h
        followsAugustinianDivision := rfl }
    twoTablets :=
      { tableOne := firstTabletWords
        tableTwo := secondTabletWords
        tableOneValid := rfl
        tableTwoValid := rfl
        tableOneLoveOfGod := true
        tableTwoLoveOfNeighbor := true
        mirrorsTwofoldCharityCommand := true }
    justifiedBinding :=
      { justification := sampleJustification
        trentAffirmsObligatoryForChristians := true
        justifiedPersonStillBound := true
        vaticanTwoConfirmsApostolicMission := true
        salvationViaFaithBaptismAndCommandments := true }
    organicUnity :=
      { words := allDecalogueWords
        coversAllTen := rfl
        transgressed := fun w => w ∈ allDecalogueWords
        infringesWholeLaw := ∀ w : DecalogueWordId, w ∈ allDecalogueWords
        eachRefersToAllReciprocally := true
        twoTabletsIlluminateEachOther := true
        transgressOneInfringesAll := by
          intro _ _ x
          cases x <;> simp [allDecalogueWords]
        honorPersonRequiresBlessingGod := true
        adoreGodRequiresLovingCreatures := true
        unifiesReligiousAndSocialLife := true }
    naturalLaw :=
      { lawHierarchy := sampleLawHierarchy
        belongsToDivineRevelation := true
        teachesTrueHumanity := true
        dutiesGroundFundamentalRights := true
        privilegedExpressionOfNaturalLaw := true
        accessibleToReasonAlone := true
        sinObscuredReasonAndWill := true
        revelationMorallyNeededForCertainGrasp := true
        knownVia := fun
          | .divineRevelationInChurch => true
          | .moralConscienceVoice => true
          | .naturalReasonAlone => true
        knownThroughRevelation := rfl
        knownThroughConscience := rfl
        accessibleInPrincipleToReason := rfl }
    gravity :=
      { sinGravity := sampleSinGravity
        preceptPolarity := samplePreceptPolarity
        primordialContentGrave := true
        fundamentallyImmutable := true
        obligesAlwaysAndEverywhere := true
        noHumanDispensationPermitted := true
        engravedInHumanHeart := true
        impliesLightMatterObligations := true
        classifyMatter := fun isPrimordial circ intent =>
          if isPrimordial then .graveFundamentalMatter
          else if circ || intent then .lightElevatedToGrave
          else .lightMatter
        primordialIsGrave := by intro c i; rfl
        unaggravatedLightIsLight := rfl
        circumstanceOrIntentElevates := by
          intro c i h
          rcases h with rfl | rfl <;> simp }
    livingRule :=
      { supernaturalLife := sampleSupernaturalLife
        vineAndBranchesUnion := true
        apartFromChristNoFruit := true
        holinessFruitFromUnion := true
        faithSacramentsAndCommandmentsCombined := true
        saviorLovesFatherAndBrethrenInUs := true
        personBecomesInteriorRuleViaSpirit := true
        mutualLoveAsChristLovedCommand := true } }

/--
@provenance ccc_id=2066 span=0..401 register=R4_PASTORAL
@provenance ccc_id=2067 span=0..381 register=R3_DEONTIC
@provenance ccc_id=2072 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2076 span=0..91 register=R3_DEONTIC
@provenance ccc_id=2077 span=0..172 register=R3_DEONTIC
Non-degenerate satisfiability theorem witnessing multi-element separation across tablets,
numbering traditions, precept polarities, sin gravities, law strata, justification states,
and distinct `B60` entailments (`2076` and `2077`).
-/
theorem tenCommandmentsOverview_satisfiable :
    ∃ a : TenCommandmentsOverviewArticle,
      a.isCanonical = true ∧
      tabletOfWord .w1 ≠ tabletOfWord .w4 ∧
      a.catechesis.catechismFollowsTradition ≠ a.catechesis.alternateTradition ∧
      a.gravity.preceptPolarity.negativeSample.polarity ≠
        a.gravity.preceptPolarity.positiveSample.polarity ∧
      a.gravity.sinGravity.mortalSample ≠ a.gravity.sinGravity.venialSample ∧
      a.naturalLaw.lawHierarchy.naturalLaw ≠ a.naturalLaw.lawHierarchy.newLaw ∧
      a.justifiedBinding.justification.unjustifiedState ≠
        a.justifiedBinding.justification.justifiedState ∧
      InBrief2076JesusPermanentValidity a ∧
      InBrief2077CovenantMeaning a :=
  ⟨canonicalTenCommandmentsOverview,
   rfl,
   (by intro h; cases h),
   canonicalTenCommandmentsOverview.catechesis.numberingTraditionsDistinct,
   samplePreceptPolarity.distinctPolarities,
   sampleSinGravity.distinctGravities,
   sampleLawHierarchy.naturalNeNew,
   sampleJustification.distinctStates,
   entailment_ib_2076 canonicalTenCommandmentsOverview rfl,
   entailment_ib_2077 canonicalTenCommandmentsOverview rfl⟩

end FormalCCC.BlindA.Pillar3.TenCommandmentsOverview
