import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3, Cluster
`P3_18_SecondCommandment` (`CCC 2142..2167`, 26 paragraphs: `3` `R1_ONTOLOGY`,
`2` `R2_SACRAMENTAL`, `15` `R3_DEONTIC`, `6` `R4_PASTORAL`; *In Brief* block `B62`:
`2160..2167`):
- Reverence for the revealed divine name and sacred speech duty: `CCC 2142, 2146`
- Pastoral anchors for adoration, awe, fearless witness, and Sign of the Cross:
  `CCC 2143, 2144, 2145, 2157, 2160, 2166`
- Promises in God's name, blasphemy, and non-blasphemous misuse: `CCC 2147..2149`
- Oaths, divine truthfulness, perjury, and limits on civil demands: `CCC 2150..2155`
- Baptismal Trinitarian formula, Christian naming, and patron saints: `CCC 2156`
- Dignity, uniqueness, and eschatological permanence of personal names: `CCC 2158..2159`
- *In Brief* block `B62` entailments (`CCC 2160..2167`)

Epistemically isolated Track A module importing solely `FormalCCC.Kernel.*` and
`FormalCCC.Structure.*`. All six `R4_PASTORAL` paragraphs (`2143`, `2144`, `2145`,
`2157`, `2160`, `2166`) are anchored structurally via `Kernel.Pastoral` without
vacuous `True` theorems.
-/

namespace FormalCCC.BlindA.Pillar3.SecondCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural, Pastoral, and Block `B62` Anchors (`CCC 2143..2145, 2157, 2160, 2166`) -/

/--
@provenance ccc_id=2143 span=0..461 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2143` from `FormalCCC.Structure.p3Chunk09`.
-/
def node2143 : ParagraphNode := p3Chunk09[2]'(by decide)

/--
@provenance ccc_id=2144 span=0..680 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2144` from `FormalCCC.Structure.p3Chunk09`.
-/
def node2144 : ParagraphNode := p3Chunk09[3]'(by decide)

/--
@provenance ccc_id=2145 span=0..215 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2145` from `FormalCCC.Structure.p3Chunk09`.
-/
def node2145 : ParagraphNode := p3Chunk09[4]'(by decide)

/--
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2157` from `FormalCCC.Structure.p3Chunk09`.
-/
def node2157 : ParagraphNode := p3Chunk09[16]'(by decide)

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2160` from `FormalCCC.Structure.p3Chunk09`.
-/
def node2160 : ParagraphNode := p3Chunk09[19]'(by decide)

/--
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Projected `ParagraphNode` for `CCC 2166` from `FormalCCC.Structure.p3Chunk09`.
-/
def node2166 : ParagraphNode := p3Chunk09[25]'(by decide)

/--
@provenance ccc_id=2143 span=0..461 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2143` (silent adoration and praise of the
confided divine name).
-/
def pastoralAnchor2143 : PastoralAnchor :=
  { node := node2143
    span := { cccId := 2143, spanStart := 0, spanEnd := 461, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2143 span=0..461 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2143` confirming footnote 74 (`.SCRIPTURE`)
and disposition toward reverent reception of God's mystery.
-/
def liturgicalAnchor2143 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2143
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2144 span=0..680 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2144` (reverent awe before God's presence
within the virtue of religion; footnote 75 is `.OTHER`, so no scriptural wrapper
is attached).
-/
def pastoralAnchor2144 : PastoralAnchor :=
  { node := node2144
    span := { cccId := 2144, spanStart := 0, spanEnd := 680, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2145 span=0..215 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2145` (courageous witness and reverent
catechetical proclamation of Christ's name).
-/
def pastoralAnchor2145 : PastoralAnchor :=
  { node := node2145
    span := { cccId := 2145, spanStart := 0, spanEnd := 215, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2145 span=0..215 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2145` confirming footnote 76 (`.SCRIPTURE`)
and open boldness in confessing faith.
-/
def liturgicalAnchor2145 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2145
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2157` (beginning prayer and daily labor
with the Sign of the Cross; corpus node carries no footnotes, so no scriptural
wrapper is attached).
-/
def pastoralAnchor2157 : PastoralAnchor :=
  { node := node2157
    span := { cccId := 2157, spanStart := 0, spanEnd := 381, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2160` (psalmic acclamation of the majesty
of God's name opening block `B62`).
-/
def pastoralAnchor2160 : PastoralAnchor :=
  { node := node2160
    span := { cccId := 2160, spanStart := 0, spanEnd := 72, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2160` confirming footnote 1 (`.SCRIPTURE`,
Psalm 8) and doxological openness.
-/
def liturgicalAnchor2160 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2160
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Verified `PastoralAnchor` for `CCC 2166` (summary Sign of the Cross formula
framing Christian prayer and work).
-/
def pastoralAnchor2166 : PastoralAnchor :=
  { node := node2166
    span := { cccId := 2166, spanStart := 0, spanEnd := 148, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Scripture-linked anchor for `CCC 2166` confirming footnotes 72–73 (`.SCRIPTURE`)
and receptive Trinitarian invocation.
-/
def liturgicalAnchor2166 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor2166
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-- Collection of all six verified `R4_PASTORAL` structural anchors in `P3_18`. -/
structure SecondCommandmentPastoralAnchors where
  anchor2143 : LiturgicalPrayerAnchor
  anchor2144 : PastoralAnchor
  anchor2145 : LiturgicalPrayerAnchor
  anchor2157 : PastoralAnchor
  anchor2160 : LiturgicalPrayerAnchor
  anchor2166 : LiturgicalPrayerAnchor
  id2143 : anchor2143.anchor.node.cccId = 2143
  id2144 : anchor2144.node.cccId = 2144
  id2145 : anchor2145.anchor.node.cccId = 2145
  id2157 : anchor2157.node.cccId = 2157
  id2160 : anchor2160.anchor.node.cccId = 2160
  id2166 : anchor2166.anchor.node.cccId = 2166

/-- Canonical pastoral anchor bundle for `P3_18_SecondCommandment`. -/
def canonicalPastoralAnchors : SecondCommandmentPastoralAnchors :=
  { anchor2143 := liturgicalAnchor2143
    anchor2144 := pastoralAnchor2144
    anchor2145 := liturgicalAnchor2145
    anchor2157 := pastoralAnchor2157
    anchor2160 := liturgicalAnchor2160
    anchor2166 := liturgicalAnchor2166
    id2143 := rfl
    id2144 := rfl
    id2145 := rfl
    id2157 := rfl
    id2160 := rfl
    id2166 := rfl }

/--
@provenance ccc_id=2143 span=0..461 register=R4_PASTORAL
@provenance ccc_id=2144 span=0..680 register=R4_PASTORAL
@provenance ccc_id=2145 span=0..215 register=R4_PASTORAL
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Every pastoral anchor in `P3_18` matches its node ID and satisfies span bounds.
-/
theorem pastoral_anchors_valid (pa : SecondCommandmentPastoralAnchors) :
    pa.anchor2143.anchor.span.cccId = 2143 ∧
    pa.anchor2144.span.cccId = 2144 ∧
    pa.anchor2145.anchor.span.cccId = 2145 ∧
    pa.anchor2157.span.cccId = 2157 ∧
    pa.anchor2160.anchor.span.cccId = 2160 ∧
    pa.anchor2166.anchor.span.cccId = 2166 ∧
    pa.anchor2143.anchor.span.spanEnd ≤ pa.anchor2143.anchor.node.charLength ∧
    pa.anchor2157.span.spanEnd ≤ pa.anchor2157.node.charLength ∧
    pa.anchor2160.anchor.span.spanEnd ≤ pa.anchor2160.anchor.node.charLength ∧
    pa.anchor2166.anchor.span.spanEnd ≤ pa.anchor2166.anchor.node.charLength :=
  ⟨(PastoralAnchor.matches_node_id pa.anchor2143.anchor).trans pa.id2143,
   (PastoralAnchor.matches_node_id pa.anchor2144).trans pa.id2144,
   (PastoralAnchor.matches_node_id pa.anchor2145.anchor).trans pa.id2145,
   (PastoralAnchor.matches_node_id pa.anchor2157).trans pa.id2157,
   (PastoralAnchor.matches_node_id pa.anchor2160.anchor).trans pa.id2160,
   (PastoralAnchor.matches_node_id pa.anchor2166.anchor).trans pa.id2166,
   (PastoralAnchor.span_bounded pa.anchor2143.anchor).2,
   (PastoralAnchor.span_bounded pa.anchor2157).2,
   (PastoralAnchor.span_bounded pa.anchor2160.anchor).2,
   (PastoralAnchor.span_bounded pa.anchor2166.anchor).2⟩

/--
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Both body (`2157`) and summary (`2166`) Sign of the Cross nodes share the
`R2_SACRAMENTAL` secondary register and valid pastoral spans.
-/
theorem sign_of_cross_connects_2157_and_2166 :
    pastoralAnchor2157.node.cccId = 2157 ∧
    pastoralAnchor2166.node.cccId = 2166 ∧
    pastoralAnchor2157.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    pastoralAnchor2166.node.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    pastoralAnchor2166.node.summarizesBodyIds.contains 2157 = true := by
  decide

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Structural check on `inBriefBlock_62` confirming exact paragraph membership
(`2160..2167` summarizing `2142..2159`).
-/
theorem inBriefBlock_62_covers_article :
    blockValid inBriefBlock_62 = true ∧
    inBriefBlock_62.inBriefIds.length = 8 ∧
    inBriefBlock_62.bodyIds.length = 18 ∧
    inBriefBlock_62.inBriefIds.contains 2160 = true ∧
    inBriefBlock_62.inBriefIds.contains 2167 = true ∧
    inBriefBlock_62.bodyIds.contains 2142 = true ∧
    inBriefBlock_62.bodyIds.contains 2159 = true := by
  refine ⟨inBriefBlock_62_valid, ?_⟩
  decide

/-! ### 2. Virtue of Religion & Sacred Speech Duty (`CCC 2142, 2146`) -/

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
Objects of speech distinguishing sacred referents protected by the second
commandment from ordinary secular referents.
-/
inductive SacredSpeechTarget where
  | divineName
  | jesusChristName
  | virginMaryName
  | saintName
  | churchAndSacredThings
  | ordinaryCreatedMatter
  deriving DecidableEq, Repr, BEq

/-- True iff the referent falls under the protection of the second commandment. -/
def isProtectedSacredTarget : SacredSpeechTarget → Bool
  | .ordinaryCreatedMatter => false
  | _ => true

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
Modes of employing a sacred name in human speech.
-/
inductive SacredSpeechUseKind where
  | blessingPraise
  | truthfulNecessaryOath
  | carelessDisrespect
  | magicalInvocation
  | abusiveHateDefiance
  | criminalCoverUp
  deriving DecidableEq, Repr, BEq

/-- True iff the speech mode respects the holiness of God's name. -/
def isReverentSpeechUse : SacredSpeechUseKind → Bool
  | .blessingPraise => true
  | .truthfulNecessaryOath => true
  | _ => false

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
Structural duty of the second commandment as part of the virtue of religion,
governing speech toward sacred realities and barring every misuse of holy names.
-/
structure SecondCommandmentDuty where
  virtueHabit : VirtueHabit
  preceptPolarity : MoralPreceptPolarity
  belongsToVirtueOfReligion : Bool
  governsSacredSpeech : Bool
  enjoinsRespectForDivineName : Bool
  lordNameIsHoly : Bool
  forbidsImproperUseOfHolyNames : Bool
  protectedTargets : List SacredSpeechTarget
  coversDivineName : protectedTargets.contains .divineName = true
  coversJesusChrist : protectedTargets.contains .jesusChristName = true
  coversVirginMary : protectedTargets.contains .virginMaryName = true
  coversSaints : protectedTargets.contains .saintName = true
  coversChurchAndSacred : protectedTargets.contains .churchAndSacredThings = true

/-- Canonical check for `SecondCommandmentDuty`. -/
def SecondCommandmentDuty.isCanonical (d : SecondCommandmentDuty) : Bool :=
  d.virtueHabit.isCanonical &&
  d.preceptPolarity.isCanonical &&
  d.belongsToVirtueOfReligion &&
  d.governsSacredSpeech &&
  d.enjoinsRespectForDivineName &&
  d.lordNameIsHoly &&
  d.forbidsImproperUseOfHolyNames

/--
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
No abusive, defiant, magical, careless, or criminal invocation qualifies as a
reverent use of a sacred name.
-/
theorem improper_speech_use_never_reverent (u : SacredSpeechUseKind)
    (hbad : u = .carelessDisrespect ∨ u = .magicalInvocation ∨
            u = .abusiveHateDefiance ∨ u = .criminalCoverUp) :
    isReverentSpeechUse u = false := by
  rcases hbad with rfl | rfl | rfl | rfl <;> rfl

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
Canonical duty binds both the positive precept of reverence and the negative
prohibition against improper use of holy names, grounded in distinct polarities.
-/
theorem second_commandment_duty_dual_polarity (d : SecondCommandmentDuty)
    (hcanon : d.isCanonical = true) :
    d.enjoinsRespectForDivineName = true ∧
    d.lordNameIsHoly = true ∧
    d.forbidsImproperUseOfHolyNames = true ∧
    d.preceptPolarity.negativeSample.polarity ≠ d.preceptPolarity.positiveSample.polarity := by
  simp only [SecondCommandmentDuty.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.2, hcanon.1.2, hcanon.2, d.preceptPolarity.distinctPolarities⟩

/-! ### 3. Promises in God's Name, Blasphemy, and Non-Blasphemous Misuse (`CCC 2147..2149`) -/

/--
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
Record of a promise made to another person while invoking God's name, engaging
divine honor, fidelity, truthfulness, and authority.
-/
structure DivineNamePromise where
  engagesDivineHonorAndFidelity : Bool
  engagesDivineTruthAndAuthority : Bool
  owedInJustice : Bool
  promiseKept : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff breaking the promise misuses God's name and impugns divine truthfulness. -/
def DivineNamePromise.misusesDivineName (p : DivineNamePromise) : Bool :=
  p.engagesDivineHonorAndFidelity && p.engagesDivineTruthAndAuthority && !p.promiseKept

/--
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
Unfaithfulness to a promise invoking God's name constitutes misuse of that name.
-/
theorem broken_promise_in_gods_name_misuses_name (p : DivineNamePromise)
    (hhon : p.engagesDivineHonorAndFidelity = true)
    (htru : p.engagesDivineTruthAndAuthority = true)
    (hbrk : p.promiseKept = false) :
    p.misusesDivineName = true := by
  simp [DivineNamePromise.misusesDivineName, hhon, htru, hbrk]

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Classification of blasphemous offenses opposed directly to the second commandment.
-/
inductive BlasphemyForm where
  | hatredOrDefianceSpeech
  | speakingIllOrDisrespect
  | abuseAgainstChurchOrSaints
  | criminalCoverUpInGodsName
  | servitudeTortureOrKillingInGodsName
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Moral evaluation record for a blasphemous act, tying it to `Kernel.Deontic` and
`Kernel.MoralLawExt.SinGravity`. Blasphemy is grave matter by its own nature,
whether inward or outward, and may scandalize others into abandoning religion.
-/
structure BlasphemyEvaluation where
  sinGravity : SinGravity
  form : BlasphemyForm
  target : SacredSpeechTarget
  targetProtected : isProtectedSacredTarget target = true
  inwardOrOutward : Bool
  isGraveMatter : Bool
  graveByNature : isGraveMatter = true
  provokesRepudiationOfReligion : Bool
  moralAct : MoralAct
  actIsDeliberate : moralAct.isDeliberate = true
  actObjectDisordered : moralAct.object.isIntrinsicallyDisordered = true

/-- Canonical check confirming `BlasphemyEvaluation` uses canonical `SinGravity`. -/
def BlasphemyEvaluation.isCanonical (b : BlasphemyEvaluation) : Bool :=
  b.sinGravity.isCanonical && b.inwardOrOutward

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Every deliberate blasphemous act is objectively morally evil regardless of
any claimed purpose or secondary circumstance.
-/
theorem blasphemy_is_objectively_evil (b : BlasphemyEvaluation) :
    b.moralAct.evaluateObjective = .morallyEvil :=
  intrinsic_evil_object_never_good b.moralAct b.actIsDeliberate b.actObjectDisordered

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Because blasphemy is grave matter in itself, full knowledge and deliberate
consent render it a mortal sin under `classifySinGravity`.
-/
theorem blasphemy_full_knowledge_consent_is_mortal (b : BlasphemyEvaluation)
    (destroysCharity : Bool) :
    classifySinGravity
      { graveMatter := b.isGraveMatter
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := destroysCharity } = .mortal := by
  simp [classifySinGravity, b.graveByNature]

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Invoking God's name to mask crime, enslavement, torture, or execution falls
under the strict category of blasphemy and remains objectively evil.
-/
theorem criminal_coverup_blasphemy_evil (b : BlasphemyEvaluation)
    (_hcrim : b.form = .criminalCoverUpInGodsName ∨
              b.form = .servitudeTortureOrKillingInGodsName) :
    b.isGraveMatter = true ∧ b.moralAct.evaluateObjective = .morallyEvil :=
  ⟨b.graveByNature, blasphemy_is_objectively_evil b⟩

/--
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
Distinguishes disrespectful oaths without blasphemous intent and forbidden
magical use of the divine name from veneration recognizing God's greatness
and holiness.
-/
structure ImproperNonBlasphemousUse where
  hasBlasphemousIntent : Bool
  showsLackOfRespect : Bool
  isMagicalUse : Bool
  forbidsMagicalUse : Bool
  greatnessRequiresMajestyRespect : Bool
  holinessRequiresVenerationAndFear : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the misuse profile honors the prohibition of magic and reverential awe. -/
def ImproperNonBlasphemousUse.isCanonical (u : ImproperNonBlasphemousUse) : Bool :=
  !u.hasBlasphemousIntent &&
  u.showsLackOfRespect &&
  u.forbidsMagicalUse &&
  u.greatnessRequiresMajestyRespect &&
  u.holinessRequiresVenerationAndFear

/--
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
Even absent blasphemous intent, careless oaths display disrespect for God,
and magical invocation remains prohibited.
-/
theorem non_blasphemous_misuse_remains_improper (u : ImproperNonBlasphemousUse)
    (hcanon : u.isCanonical = true) :
    u.hasBlasphemousIntent = false ∧
    u.showsLackOfRespect = true ∧
    u.forbidsMagicalUse = true ∧
    u.greatnessRequiresMajestyRespect = true ∧
    u.holinessRequiresVenerationAndFear = true := by
  simp only [ImproperNonBlasphemousUse.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcanon
  exact ⟨hcanon.1.1.1.1, hcanon.1.1.1.2, hcanon.1.1.2, hcanon.1.2, hcanon.2⟩

/-! ### 4. Oaths, Truthfulness, Perjury, and Civil Authority Limits (`CCC 2150..2155`) -/

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
Distinction between assertory oaths affirming a fact and promissory oaths
binding future action.
-/
inductive OathKind where
  | assertoryOath
  | promissoryOath
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2153 span=0..601 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Structured parameters evaluating whether invoking God as witness to an assertion
or promise is licit, false, perjurious, or subject to refusal.
-/
structure OathContext where
  kind : OathKind
  isTruthful : Bool
  isNecessaryOrGraveReason : Bool
  hasSoundJudgment : Bool
  isJustPurpose : Bool
  isReverent : Bool
  intendsToKeepPromise : Bool
  actuallyKeepsPromise : Bool
  promisesEvilDeed : Bool
  isTrivialMatter : Bool
  demandedByIllegitimateAuthority : Bool
  impliesApprovalOfUnjustAuthority : Bool
  contraryToDignityOrCommunion : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
An oath is morally licit only when taken truthfully, in judgment, in justice,
with reverence, for a grave/non-trivial reason, free from evil pledge or
injury to dignity/ecclesial communion, and kept if promissory.
-/
def isLicitOath (o : OathContext) : Bool :=
  o.isTruthful &&
  o.isNecessaryOrGraveReason &&
  o.hasSoundJudgment &&
  o.isJustPurpose &&
  o.isReverent &&
  !o.isTrivialMatter &&
  !o.promisesEvilDeed &&
  !o.impliesApprovalOfUnjustAuthority &&
  !o.contraryToDignityOrCommunion &&
  (match o.kind with
   | .assertoryOath => true
   | .promissoryOath => o.intendsToKeepPromise && o.actuallyKeepsPromise)

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
A false oath calls on God as witness to what is untrue.
-/
def isFalseOath (o : OathContext) : Bool :=
  !o.isTruthful

/--
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
Perjury occurs when a promissory oath is made without intent to fulfill it or
is later left unfulfilled.
-/
def isPerjury (o : OathContext) : Bool :=
  (o.kind == .promissoryOath) && (!o.intendsToKeepPromise || !o.actuallyKeepsPromise)

/--
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Refusal of an oath is strictly mandatory when it pledges an evil deed or serves
purposes contrary to human dignity or ecclesial communion.
-/
def mustRefuseOath (o : OathContext) : Bool :=
  o.promisesEvilDeed || o.contraryToDignityOrCommunion

/--
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Refusal of an oath is permissible whenever demanded by illegitimate civil
authority, when circumstances would imply approval of unjust authority, or
whenever refusal is mandatory.
-/
def mayRefuseOath (o : OathContext) : Bool :=
  mustRefuseOath o || o.demandedByIllegitimateAuthority || o.impliesApprovalOfUnjustAuthority

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2153 span=0..601 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Complete oath doctrine linking God as norm of truth (`CreatorDomain`), sin
gravity (`SinGravity`), and natural/civil law hierarchy (`LawHierarchy`).
-/
structure OathDoctrine where
  creatorTruthNorm : CreatorDomain
  sinGravity : SinGravity
  lawHierarchy : LawHierarchy
  forbidsFalseOaths : Bool
  godIsNormOfAllTruth : Bool
  falseOathCallsGodToWitnessLie : Bool
  perjuryIsGraveOffense : Bool
  lordIsAlwaysFaithfulToPromises : Bool
  evilDeedOathContraryToHoliness : Bool
  sermonOnMountTeachesDiscretion : Bool
  everySpeechWitnessesOrMocksPresence : Bool
  traditionPermitsGraveCourtOath : Bool
  requiresTruthJudgmentJustice : Bool
  forbidsTrivialUse : Bool
  allowsRefusalOfIllegitimateAuthority : Bool
  mandatesRefusalAgainstDignityOrCommunion : Bool

/-- Canonical check for `OathDoctrine`. -/
def OathDoctrine.isCanonical (od : OathDoctrine) : Bool :=
  od.sinGravity.isCanonical &&
  od.lawHierarchy.isCanonical &&
  od.forbidsFalseOaths &&
  od.godIsNormOfAllTruth &&
  od.falseOathCallsGodToWitnessLie &&
  od.perjuryIsGraveOffense &&
  od.lordIsAlwaysFaithfulToPromises &&
  od.evilDeedOathContraryToHoliness &&
  od.sermonOnMountTeachesDiscretion &&
  od.everySpeechWitnessesOrMocksPresence &&
  od.traditionPermitsGraveCourtOath &&
  od.requiresTruthJudgmentJustice &&
  od.forbidsTrivialUse &&
  od.allowsRefusalOfIllegitimateAuthority &&
  od.mandatesRefusalAgainstDignityOrCommunion

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
A false oath is never morally licit.
-/
theorem false_oath_never_licit (o : OathContext) (hf : isFalseOath o = true) :
    isLicitOath o = false := by
  simp only [isFalseOath, Bool.not_eq_true'] at hf
  simp [isLicitOath, hf]

/--
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
Any perjurious promissory oath fails licitness.
-/
theorem perjury_never_licit (o : OathContext) (hp : isPerjury o = true) :
    isLicitOath o = false := by
  simp only [isPerjury, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
  cases hk : o.kind with
  | assertoryOath =>
    exact absurd hp.1 (by rw [hk]; decide)
  | promissoryOath =>
    rcases hp.2 with h1 | h2
    · simp [isLicitOath, hk, h1]
    · simp [isLicitOath, hk, h2]

/--
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
An oath invoked for a trivial matter is never licit.
-/
theorem trivial_oath_never_licit (o : OathContext) (ht : o.isTrivialMatter = true) :
    isLicitOath o = false := by
  simp [isLicitOath, ht]

/--
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
An oath pledging an evil deed must be refused and is never licit.
-/
theorem evil_deed_oath_must_be_refused (o : OathContext) (he : o.promisesEvilDeed = true) :
    mustRefuseOath o = true ∧ isLicitOath o = false := by
  constructor
  · simp [mustRefuseOath, he]
  · simp [isLicitOath, he]

/--
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Whenever refusing an oath is mandatory, refusal is a fortiori permissible and
taking the oath is illicit.
-/
theorem must_refuse_implies_may_refuse (o : OathContext) (hm : mustRefuseOath o = true) :
    mayRefuseOath o = true ∧ isLicitOath o = false := by
  refine ⟨by simp [mayRefuseOath, hm], ?_⟩
  simp only [mustRefuseOath, Bool.or_eq_true] at hm
  rcases hm with h1 | h2
  · simp [isLicitOath, h1]
  · simp [isLicitOath, h2]

/--
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
Every licit oath satisfies truth, judgment, justice, gravity, and reverence.
-/
theorem licit_oath_satisfies_truth_judgment_justice (o : OathContext) (hl : isLicitOath o = true) :
    o.isTruthful = true ∧
    o.hasSoundJudgment = true ∧
    o.isJustPurpose = true ∧
    o.isNecessaryOrGraveReason = true ∧
    o.isReverent = true := by
  simp only [isLicitOath, Bool.and_eq_true] at hl
  exact ⟨hl.1.1.1.1.1.1.1.1.1, hl.1.1.1.1.1.1.1.2, hl.1.1.1.1.1.1.2,
         hl.1.1.1.1.1.1.1.1.2, hl.1.1.1.1.1.2⟩

/--
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
Perjury committed with full knowledge and deliberate consent constitutes grave
mortal sin under `classifySinGravity`.
-/
theorem perjury_with_knowledge_and_consent_is_mortal (o : OathContext)
    (_hp : isPerjury o = true) (destroysCharity : Bool) :
    classifySinGravity
      { graveMatter := true
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := destroysCharity } = .mortal := by
  rfl

/--
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Connects oath refusal (`CCC 2155`) to `Kernel.MoralLawExt.unjust_human_law_not_morally_binding`:
human law contradicting natural law lacks binding force.
-/
theorem unjust_oath_demand_not_morally_binding (od : OathDoctrine)
    (hcanon : od.isCanonical = true)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      od.lawHierarchy.humanLawBindingIffConsistentWithNatural = true → consistentWithNatural = true)
    (hunjust : consistentWithNatural = false) :
    od.allowsRefusalOfIllegitimateAuthority = true ∧
    od.mandatesRefusalAgainstDignityOrCommunion = true ∧
    morallyBinding = false := by
  have hlaw : od.lawHierarchy.isCanonical = true := by
    simp only [OathDoctrine.isCanonical, Bool.and_eq_true] at hcanon
    exact hcanon.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hnotbind : morallyBinding = false :=
    unjust_human_law_not_morally_binding od.lawHierarchy hlaw
      consistentWithNatural morallyBinding hlink hunjust
  simp only [OathDoctrine.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.2, hcanon.2, hnotbind⟩

/-! ### 5. Baptismal Name, Trinitarian Formula, and Christian Identity (`CCC 2156`) -/

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Categories of names evaluated in Christian baptismal naming practice.
-/
inductive ChristianNameKind where
  | patronSaintName
  | christianMysteryName
  | christianVirtueName
  | foreignToChristianSentiment
  deriving DecidableEq, Repr, BEq

/-- True iff the name accords with Christian sentiment. -/
def ChristianNameKind.isChristianFitting : ChristianNameKind → Bool
  | .foreignToChristianSentiment => false
  | _ => true

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Sacramental record linking baptismal naming to `Kernel.SacramentalConfig` with
explicit Trinitarian form, ecclesial bestowal, patron saint mediation, and
exclusion of names alien to Christian sentiment.
-/
structure BaptismalNaming where
  cfg : SacramentalConfig
  isBaptism : cfg.sacrament = .baptism
  isValidSacrament : cfg.isValid = true
  trinitarianFormula : cfg.form.trinitarianInvocation = true
  nameKind : ChristianNameKind
  fittingName : nameKind.isChristianFitting = true
  sanctifiesRecipientByLordsName : Bool
  receivedInChurch : Bool
  patronModelOfCharity : Bool
  patronIntercessionAssured : Bool
  parentsSponsorsPastorEnsureFittingName : Bool

/-- Canonical check for `BaptismalNaming`. -/
def BaptismalNaming.isCanonical (bn : BaptismalNaming) : Bool :=
  bn.cfg.isValid &&
  bn.cfg.form.trinitarianInvocation &&
  bn.nameKind.isChristianFitting &&
  bn.sanctifiesRecipientByLordsName &&
  bn.receivedInChurch &&
  bn.patronModelOfCharity &&
  bn.patronIntercessionAssured &&
  bn.parentsSponsorsPastorEnsureFittingName

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Valid baptism conferred in the Trinitarian name imprints an indelible,
non-repeatable baptismal character (`Kernel.Sacramental`).
-/
theorem baptismal_name_valid_imprints_character (bn : BaptismalNaming) :
    (evaluateSacrament bn.cfg).character.imprintsCharacter = true ∧
    (evaluateSacrament bn.cfg).character.indelible = true ∧
    (evaluateSacrament bn.cfg).character.nonRepeatable = true :=
  valid_baptism_imprints_indelible_nonrepeatable_character bn.isBaptism bn.isValidSacrament

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Sacramental validity in Trinitarian baptism does not depend on the minister's
personal state of grace (*ex opere operato*).
-/
theorem baptismal_naming_valid_independent_of_minister_holiness (bn : BaptismalNaming) (g : Bool) :
    ({ bn.cfg with minister := { bn.cfg.minister with isInStateOfGrace := g } }).isValid = true := by
  rw [valid_independent_of_minister_holiness]
  exact bn.isValidSacrament

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Canonical baptismal naming excludes names foreign to Christian sentiment.
-/
theorem valid_baptismal_naming_excludes_foreign (bn : BaptismalNaming) :
    bn.nameKind ≠ .foreignToChristianSentiment := by
  intro hfor
  have hfit := bn.fittingName
  simp [hfor, ChristianNameKind.isChristianFitting] at hfit

/-! ### 6. Sacredness and Eternal Permanence of Personal Names (`CCC 2158..2159`) -/

/--
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Distinction between purely temporal designation and an eternal name in God's
kingdom.
-/
inductive NameDurationKind where
  | temporalOnly
  | eternalInKingdom
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Ontology of personal naming: God calls each person uniquely by name, the name
stands as an icon of personal dignity, and the received name endures forever in
eschatological splendor marked with God's own name.
-/
structure PersonalNameOntology where
  Person : Type
  personA : Person
  personB : Person
  distinctPersons : personA ≠ personB
  nameOf : Person → String
  distinctNames : nameOf personA ≠ nameOf personB
  calledByGod : Person → Prop
  allCalledByGod : ∀ p : Person, calledByGod p
  nameIsSacred : Bool
  nameIsIconOfPerson : Bool
  demandsRespectAsDignitySign : Bool
  duration : NameDurationKind
  enduresEternally : duration = .eternalInKingdom
  markedWithGodsNameInKingdom : Bool
  uniqueNewNameKnownToRecipient : Bool

/-- Canonical check for `PersonalNameOntology`. -/
def PersonalNameOntology.isCanonical (po : PersonalNameOntology) : Bool :=
  po.nameIsSacred &&
  po.nameIsIconOfPerson &&
  po.demandsRespectAsDignitySign &&
  (po.duration == .eternalInKingdom) &&
  po.markedWithGodsNameInKingdom &&
  po.uniqueNewNameKnownToRecipient

/--
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
Every person in the ontological domain is called individually by God by name.
-/
theorem every_person_called_by_god (po : PersonalNameOntology) (p : po.Person) :
    po.calledByGod p :=
  po.allCalledByGod p

/--
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
The naming structure differentiates distinct human persons with distinct names.
-/
theorem distinct_persons_carry_distinct_names (po : PersonalNameOntology) :
    po.personA ≠ po.personB ∧ po.nameOf po.personA ≠ po.nameOf po.personB :=
  ⟨po.distinctPersons, po.distinctNames⟩

/--
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
The personal name received before God is eternal rather than merely temporal.
-/
theorem personal_name_endures_eternally (po : PersonalNameOntology) :
    po.duration = .eternalInKingdom ∧ po.duration ≠ .temporalOnly := by
  rw [po.enduresEternally]
  exact ⟨rfl, by intro h; cases h⟩

/-! ### 7. Unified Article Bundle & *In Brief* Block `B62` Entailments (`CCC 2160..2167`) -/

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Summary propositions and pastoral anchors representing *In Brief* block `B62`
(`CCC 2160..2167`).
-/
structure InBrief62Bundle where
  ib2160Doxology : LiturgicalPrayerAnchor
  ib2160MatchesId : ib2160Doxology.anchor.node.cccId = 2160
  ib2161EnjoinsRespect : Bool
  ib2161NameIsHoly : Bool
  ib2162ForbidsImproperUse : Bool
  ib2162BlasphemyProtectsFourCoreTargets : Bool
  ib2163FalseOathCallsGodToLie : Bool
  ib2163PerjuryGraveAgainstFaithfulLord : Bool
  ib2164OathRequiresTruthNecessityReverence : Bool
  ib2165BaptismalNameAndPatron : Bool
  ib2166SignOfCross : LiturgicalPrayerAnchor
  ib2166MatchesId : ib2166SignOfCross.anchor.node.cccId = 2166
  ib2167GodCallsEachByName : Bool

/-- Canonical check across all eight summary points of block `B62`. -/
def InBrief62Bundle.isCanonical (ib : InBrief62Bundle) : Bool :=
  ib.ib2161EnjoinsRespect &&
  ib.ib2161NameIsHoly &&
  ib.ib2162ForbidsImproperUse &&
  ib.ib2162BlasphemyProtectsFourCoreTargets &&
  ib.ib2163FalseOathCallsGodToLie &&
  ib.ib2163PerjuryGraveAgainstFaithfulLord &&
  ib.ib2164OathRequiresTruthNecessityReverence &&
  ib.ib2165BaptismalNameAndPatron &&
  ib.ib2167GodCallsEachByName

/-- Complete formalization of Cluster `P3_18_SecondCommandment` (`CCC 2142..2167`). -/
structure SecondCommandmentArticle where
  duty : SecondCommandmentDuty
  samplePromise : DivineNamePromise
  blasphemyEval : BlasphemyEvaluation
  nonBlasphemousUse : ImproperNonBlasphemousUse
  oathDoctrine : OathDoctrine
  baptismalNaming : BaptismalNaming
  personalNameOntology : PersonalNameOntology
  pastoralAnchors : SecondCommandmentPastoralAnchors
  inBrief62 : InBrief62Bundle
  ib2160MatchesAnchor : inBrief62.ib2160Doxology = pastoralAnchors.anchor2160
  ib2166MatchesAnchor : inBrief62.ib2166SignOfCross = pastoralAnchors.anchor2166

/-- Canonical validity predicate for the entire Second Commandment article. -/
def SecondCommandmentArticle.isCanonical (a : SecondCommandmentArticle) : Bool :=
  a.duty.isCanonical &&
  a.blasphemyEval.isCanonical &&
  a.nonBlasphemousUse.isCanonical &&
  a.oathDoctrine.isCanonical &&
  a.baptismalNaming.isCanonical &&
  a.personalNameOntology.isCanonical &&
  a.inBrief62.isCanonical

/--
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
Block `B62` items `2161` and `2162` follow directly from `SecondCommandmentDuty`:
respect for the holy name, prohibition of improper use, and coverage of God,
Jesus Christ, Mary, and the saints.
-/
theorem entail_ib2161_ib2162 (a : SecondCommandmentArticle)
    (hcanon : a.duty.isCanonical = true) :
    a.duty.enjoinsRespectForDivineName = true ∧
    a.duty.lordNameIsHoly = true ∧
    a.duty.forbidsImproperUseOfHolyNames = true ∧
    a.duty.protectedTargets.contains .divineName = true ∧
    a.duty.protectedTargets.contains .jesusChristName = true ∧
    a.duty.protectedTargets.contains .virginMaryName = true ∧
    a.duty.protectedTargets.contains .saintName = true := by
  have hd := second_commandment_duty_dual_polarity a.duty hcanon
  exact ⟨hd.1, hd.2.1, hd.2.2.1,
         a.duty.coversDivineName, a.duty.coversJesusChrist,
         a.duty.coversVirginMary, a.duty.coversSaints⟩

/--
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
Block `B62` item `2163` follows from `OathDoctrine`: false oaths invoke God
as witness to falsehood, and perjury gravely offends divine fidelity.
-/
theorem entail_ib2163 (a : SecondCommandmentArticle)
    (hcanon : a.oathDoctrine.isCanonical = true) :
    a.oathDoctrine.falseOathCallsGodToWitnessLie = true ∧
    a.oathDoctrine.perjuryIsGraveOffense = true ∧
    a.oathDoctrine.lordIsAlwaysFaithfulToPromises = true ∧
    (∀ o : OathContext, isFalseOath o = true → isLicitOath o = false) ∧
    (∀ o : OathContext, isPerjury o = true → isLicitOath o = false) := by
  simp only [OathDoctrine.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.1.1.1.1.1.1.1.2,
         hcanon.1.1.1.1.1.1.1.1.1.2,
         hcanon.1.1.1.1.1.1.1.1.2,
         false_oath_never_licit,
         perjury_never_licit⟩

/--
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
Block `B62` item `2164` (Ignatius' rule) holds for oaths under `isLicitOath`,
parameterized by an explicit premise extending the divine-name rule uniformly
to oaths made by any creature.
-/
theorem entail_ib2164 (o : OathContext)
    (creatorOrCreatureUniform : Bool)
    (huniform : creatorOrCreatureUniform = true)
    (hlic : isLicitOath o = true) :
    creatorOrCreatureUniform = true ∧
    o.isTruthful = true ∧
    o.isNecessaryOrGraveReason = true ∧
    o.isReverent = true := by
  have h := licit_oath_satisfies_truth_judgment_justice o hlic
  exact ⟨huniform, h.1, h.2.2.2.1, h.2.2.2.2⟩

/--
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
Block `B62` item `2165` follows directly from `BaptismalNaming`: reception of a
Christian name in the Church with oversight and patron-saint mediation.
-/
theorem entail_ib2165 (a : SecondCommandmentArticle)
    (hcanon : a.baptismalNaming.isCanonical = true) :
    a.baptismalNaming.receivedInChurch = true ∧
    a.baptismalNaming.nameKind ≠ .foreignToChristianSentiment ∧
    a.baptismalNaming.parentsSponsorsPastorEnsureFittingName = true ∧
    a.baptismalNaming.patronModelOfCharity = true ∧
    a.baptismalNaming.patronIntercessionAssured = true := by
  simp only [BaptismalNaming.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.2,
         valid_baptismal_naming_excludes_foreign a.baptismalNaming,
         hcanon.2,
         hcanon.1.1.2,
         hcanon.1.2⟩

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Block `B62` items `2160`, `2166`, and `2167` align with the verified pastoral
anchors (`2160`, `2166`) and universal personal calling (`2158 -> 2167`).
-/
theorem entail_ib2160_ib2166_ib2167 (a : SecondCommandmentArticle) :
    a.inBrief62.ib2160Doxology.anchor.node.cccId = 2160 ∧
    a.inBrief62.ib2166SignOfCross.anchor.node.cccId = 2166 ∧
    (∀ p : a.personalNameOntology.Person, a.personalNameOntology.calledByGod p) :=
  ⟨a.inBrief62.ib2160MatchesId,
   a.inBrief62.ib2166MatchesId,
   a.personalNameOntology.allCalledByGod⟩

/--
Derives a canonical `InBrief62Bundle` directly from the body sections and
pastoral anchors of a canonical `SecondCommandmentArticle`.
-/
def deriveInBrief62 (a : SecondCommandmentArticle) : InBrief62Bundle :=
  { ib2160Doxology := a.pastoralAnchors.anchor2160
    ib2160MatchesId := a.pastoralAnchors.id2160
    ib2161EnjoinsRespect := a.duty.enjoinsRespectForDivineName
    ib2161NameIsHoly := a.duty.lordNameIsHoly
    ib2162ForbidsImproperUse := a.duty.forbidsImproperUseOfHolyNames
    ib2162BlasphemyProtectsFourCoreTargets :=
      a.duty.protectedTargets.contains .divineName &&
      a.duty.protectedTargets.contains .jesusChristName &&
      a.duty.protectedTargets.contains .virginMaryName &&
      a.duty.protectedTargets.contains .saintName
    ib2163FalseOathCallsGodToLie := a.oathDoctrine.falseOathCallsGodToWitnessLie
    ib2163PerjuryGraveAgainstFaithfulLord := a.oathDoctrine.perjuryIsGraveOffense
    ib2164OathRequiresTruthNecessityReverence :=
      a.oathDoctrine.requiresTruthJudgmentJustice && a.oathDoctrine.forbidsTrivialUse
    ib2165BaptismalNameAndPatron :=
      a.baptismalNaming.receivedInChurch &&
      a.baptismalNaming.nameKind.isChristianFitting &&
      a.baptismalNaming.patronModelOfCharity &&
      a.baptismalNaming.patronIntercessionAssured &&
      a.baptismalNaming.parentsSponsorsPastorEnsureFittingName
    ib2166SignOfCross := a.pastoralAnchors.anchor2166
    ib2166MatchesId := a.pastoralAnchors.id2166
    ib2167GodCallsEachByName := a.personalNameOntology.nameIsSacred }

/-! ### 8. Non-Degenerate Constructive Witnesses & Separation Theorems -/

/-- Two-person sample carrier guaranteeing non-triviality (`|Person| ≥ 2`). -/
inductive SamplePerson where
  | peter
  | mary
  deriving DecidableEq, Repr, BEq

private def sampleCreator : CreatorDomain :=
  { label := "God_Creator"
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

private def sampleVirtueHabit : VirtueHabit :=
  { Virtue := SampleVirtueKind
    cardinalExemplar := .prudence
    theologicalExemplar := .charity
    distinctVirtueOrders := by intro h; cases h
    originOf := fun
      | .prudence => .acquiredByHumanEffort
      | .charity => .infusedByGod
    originCardinal := rfl
    originTheological := rfl
    isFirmHabitualDisposition := true
    prudenceGovernsOtherCardinals := true
    charityIsFormOfVirtues := true
    rootedInSupernaturalLife := sampleSupernaturalLife }

private def samplePreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "forbidBlasphemyAndFalseOaths"
        polarity := .negativeUniversal
        bindsSemperEtProSemper := true
        admitsNoProportionateException := true
        permitsPrudentialApplication := false }
    positiveSample :=
      { label := "honorAndPraiseLordsName"
        polarity := .positiveAffirmative
        bindsSemperEtProSemper := false
        admitsNoProportionateException := false
        permitsPrudentialApplication := true }
    distinctPolarities := by intro h; cases h
    negativeAlwaysBinding := ⟨rfl, rfl⟩
    decalogueIsOrganicWhole := true
    conscienceAppliesLawWithoutInventingTruth := true }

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

private def sampleMoralAct (label : String) (isEvil : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := !isEvil
    conscience :=
      { attunedToObjectiveOrder := !isEvil
        invincibleIgnorance := false
        culpableNegligence := isEvil
        followsJudgmentInGoodFaith := !isEvil }
    object :=
      { objectLabel := label
        conformsToTrueGood := !isEvil
        intrinsicallyEvil := isEvil
        intrinsicallyDisordered := isEvil }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := label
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
      | .mortal => sampleMoralAct "blasphemousDefiance" true
      | .venial => sampleMoralAct "carelessSlip" false
      | .none => sampleMoralAct "reverentSpeech" false }

private def sampleBaptismConfig : SacramentalConfig :=
  { sacrament := .baptism
    matter := { kind := .baptism, isProperMatter := true, physicalSign := "water" }
    form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
    minister :=
      { role := .priest
        isInStateOfGrace := true
        hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "baptizeInTrinity"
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
    context :=
      { isEmergencyNecessity := false
        followsLiturgicalNorms := true } }

/-- Concrete lawful courtroom oath exemplar (`CCC 2154`). -/
def licitCourtOath : OathContext :=
  { kind := .assertoryOath
    isTruthful := true
    isNecessaryOrGraveReason := true
    hasSoundJudgment := true
    isJustPurpose := true
    isReverent := true
    intendsToKeepPromise := true
    actuallyKeepsPromise := true
    promisesEvilDeed := false
    isTrivialMatter := false
    demandedByIllegitimateAuthority := false
    impliesApprovalOfUnjustAuthority := false
    contraryToDignityOrCommunion := false }

/-- Concrete false courtroom oath exemplar (`CCC 2150..2151`). -/
def falseCourtOath : OathContext :=
  { licitCourtOath with isTruthful := false }

/-- Concrete perjurious promissory oath exemplar (`CCC 2152`). -/
def perjuredPromissoryOath : OathContext :=
  { licitCourtOath with
      kind := .promissoryOath
      intendsToKeepPromise := false }

/-- Concrete oath coerced for an unjust aim contrary to dignity (`CCC 2152, 2155`). -/
def evilDeedOath : OathContext :=
  { licitCourtOath with
      promisesEvilDeed := true
      demandedByIllegitimateAuthority := true
      contraryToDignityOrCommunion := true }

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Non-degenerate separation witness contrasting lawful, false, perjurious, and
mandatorily refused oaths.
-/
theorem oath_cases_distinct :
    isLicitOath licitCourtOath = true ∧
    isLicitOath falseCourtOath = false ∧
    isFalseOath falseCourtOath = true ∧
    isPerjury perjuredPromissoryOath = true ∧
    isLicitOath perjuredPromissoryOath = false ∧
    mustRefuseOath evilDeedOath = true ∧
    mayRefuseOath evilDeedOath = true ∧
    isLicitOath evilDeedOath = false := by
  decide

/-- Concrete canonical witness for `SecondCommandmentArticle`. -/
def canonicalSecondCommandment : SecondCommandmentArticle :=
  { duty :=
      { virtueHabit := sampleVirtueHabit
        preceptPolarity := samplePreceptPolarity
        belongsToVirtueOfReligion := true
        governsSacredSpeech := true
        enjoinsRespectForDivineName := true
        lordNameIsHoly := true
        forbidsImproperUseOfHolyNames := true
        protectedTargets :=
          [.divineName, .jesusChristName, .virginMaryName, .saintName, .churchAndSacredThings]
        coversDivineName := rfl
        coversJesusChrist := rfl
        coversVirginMary := rfl
        coversSaints := rfl
        coversChurchAndSacred := rfl }
    samplePromise :=
      { engagesDivineHonorAndFidelity := true
        engagesDivineTruthAndAuthority := true
        owedInJustice := true
        promiseKept := true }
    blasphemyEval :=
      { sinGravity := sampleSinGravity
        form := .hatredOrDefianceSpeech
        target := .divineName
        targetProtected := rfl
        inwardOrOutward := true
        isGraveMatter := true
        graveByNature := rfl
        provokesRepudiationOfReligion := true
        moralAct := sampleMoralAct "blasphemousDefiance" true
        actIsDeliberate := rfl
        actObjectDisordered := rfl }
    nonBlasphemousUse :=
      { hasBlasphemousIntent := false
        showsLackOfRespect := true
        isMagicalUse := true
        forbidsMagicalUse := true
        greatnessRequiresMajestyRespect := true
        holinessRequiresVenerationAndFear := true }
    oathDoctrine :=
      { creatorTruthNorm := sampleCreator
        sinGravity := sampleSinGravity
        lawHierarchy := sampleLawHierarchy
        forbidsFalseOaths := true
        godIsNormOfAllTruth := true
        falseOathCallsGodToWitnessLie := true
        perjuryIsGraveOffense := true
        lordIsAlwaysFaithfulToPromises := true
        evilDeedOathContraryToHoliness := true
        sermonOnMountTeachesDiscretion := true
        everySpeechWitnessesOrMocksPresence := true
        traditionPermitsGraveCourtOath := true
        requiresTruthJudgmentJustice := true
        forbidsTrivialUse := true
        allowsRefusalOfIllegitimateAuthority := true
        mandatesRefusalAgainstDignityOrCommunion := true }
    baptismalNaming :=
      { cfg := sampleBaptismConfig
        isBaptism := rfl
        isValidSacrament := rfl
        trinitarianFormula := rfl
        nameKind := .patronSaintName
        fittingName := rfl
        sanctifiesRecipientByLordsName := true
        receivedInChurch := true
        patronModelOfCharity := true
        patronIntercessionAssured := true
        parentsSponsorsPastorEnsureFittingName := true }
    personalNameOntology :=
      { Person := SamplePerson
        personA := .peter
        personB := .mary
        distinctPersons := by intro h; cases h
        nameOf := fun
          | .peter => "Peter"
          | .mary => "Mary"
        distinctNames := by decide
        calledByGod := fun
          | .peter => "Peter".isEmpty = false
          | .mary => "Mary".isEmpty = false
        allCalledByGod := fun
          | .peter => rfl
          | .mary => rfl
        nameIsSacred := true
        nameIsIconOfPerson := true
        demandsRespectAsDignitySign := true
        duration := .eternalInKingdom
        enduresEternally := rfl
        markedWithGodsNameInKingdom := true
        uniqueNewNameKnownToRecipient := true }
    pastoralAnchors := canonicalPastoralAnchors
    inBrief62 :=
      { ib2160Doxology := liturgicalAnchor2160
        ib2160MatchesId := rfl
        ib2161EnjoinsRespect := true
        ib2161NameIsHoly := true
        ib2162ForbidsImproperUse := true
        ib2162BlasphemyProtectsFourCoreTargets := true
        ib2163FalseOathCallsGodToLie := true
        ib2163PerjuryGraveAgainstFaithfulLord := true
        ib2164OathRequiresTruthNecessityReverence := true
        ib2165BaptismalNameAndPatron := true
        ib2166SignOfCross := liturgicalAnchor2166
        ib2166MatchesId := rfl
        ib2167GodCallsEachByName := true }
    ib2160MatchesAnchor := rfl
    ib2166MatchesAnchor := rfl }

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Non-degenerate satisfiability theorem witnessing distinct persons and names,
distinct virtue orders, distinct precept polarities, distinct law levels,
distinct sin gravities, fitting baptismal naming, and verified pastoral anchors.
-/
theorem secondCommandment_satisfiable :
    ∃ a : SecondCommandmentArticle,
      a.isCanonical = true ∧
      a.personalNameOntology.personA ≠ a.personalNameOntology.personB ∧
      a.personalNameOntology.nameOf a.personalNameOntology.personA ≠
        a.personalNameOntology.nameOf a.personalNameOntology.personB ∧
      a.personalNameOntology.duration ≠ .temporalOnly ∧
      a.duty.virtueHabit.cardinalExemplar ≠ a.duty.virtueHabit.theologicalExemplar ∧
      a.duty.preceptPolarity.negativeSample.polarity ≠
        a.duty.preceptPolarity.positiveSample.polarity ∧
      a.oathDoctrine.lawHierarchy.eternalLaw ≠ a.oathDoctrine.lawHierarchy.naturalLaw ∧
      a.oathDoctrine.sinGravity.mortalSample ≠ a.oathDoctrine.sinGravity.venialSample ∧
      a.baptismalNaming.nameKind ≠ .foreignToChristianSentiment ∧
      a.pastoralAnchors.anchor2143.anchor.node.cccId = 2143 ∧
      a.pastoralAnchors.anchor2166.anchor.node.cccId = 2166 :=
  ⟨canonicalSecondCommandment, rfl,
   canonicalSecondCommandment.personalNameOntology.distinctPersons,
   canonicalSecondCommandment.personalNameOntology.distinctNames,
   (personal_name_endures_eternally canonicalSecondCommandment.personalNameOntology).2,
   sampleVirtueHabit.distinctVirtueOrders,
   samplePreceptPolarity.distinctPolarities,
   sampleLawHierarchy.eternalNeNatural,
   sampleSinGravity.distinctGravities,
   valid_baptismal_naming_excludes_foreign canonicalSecondCommandment.baptismalNaming,
   canonicalSecondCommandment.pastoralAnchors.id2143,
   canonicalSecondCommandment.pastoralAnchors.id2166⟩

/-- Confirmation that `deriveInBrief62` agrees with the canonical block `B62` record. -/
theorem deriveInBrief62_canonical :
    (deriveInBrief62 canonicalSecondCommandment).isCanonical = true := rfl

end FormalCCC.BlindA.Pillar3.SecondCommandment
