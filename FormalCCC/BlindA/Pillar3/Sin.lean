import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3

/-!
Blind Autoformalizer A (`Track A`) formalization of Pillar 3 Cluster
`P3_09_Sin` (`CCC 1846..1876`, Chapter 1, Article 8: Sin):
- Mercy proclamation & pastoral epigraph (`R4_PASTORAL`): `CCC 1846`, `CCC 1870`
- Mercy, confession, and the light of grace (`1847..1848`)
- Nature, Godward offense, and Paschal revelation of sin (`1849..1851`)
- Variety, taxonomy, and root of sin (`1852..1853`)
- Mortal vs. venial gravity, three conditions, modifiers, and final impenitence (`1854..1864`)
- Vice proliferation, seven capital sins, grave social cries, cooperation, and social structures (`1865..1869`)
- *In Brief* summary block `B53` (`1870..1876`) with explicit entailment bridges

Epistemically isolated Track A formalization grounded solely in
`FormalCCC.Kernel.{Core,Ontology,Deontic,MoralLawExt,Pastoral}` and `FormalCCC.Structure.Pillar3`.
-/

namespace FormalCCC.BlindA.Pillar3.Sin

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Pastoral Anchors (`CCC 1846`, `CCC 1870`) -/

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
Structural paragraph node for `CCC 1846` projected from `FormalCCC.Structure.p3Chunk03`.
-/
def node1846 : ParagraphNode := p3Chunk03[5]'(by decide)

/--
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
Structural paragraph node for *In Brief* epigraph `CCC 1870` projected from `p3Chunk03`.
-/
def node1870 : ParagraphNode := p3Chunk03[29]'(by decide)

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding `CCC 1846` (kerygmatic Gospel mercy and Eucharistic
forgiveness opening Article 8) to its verified structural metadata and byte bounds.
-/
def pastoralAnchor1846 : PastoralAnchor :=
  { node := node1846
    span := { cccId := 1846, spanStart := 0, spanEnd := 338, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
Scriptural anchor refining `pastoralAnchor1846` via its verified Gospel citations.
-/
def mercyProclamationAnchor1846 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1846
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
Non-vacuous `PastoralAnchor` binding *In Brief* `CCC 1870` (universal divine mercy epigraph)
to its verified structural metadata and byte bounds.
-/
def pastoralAnchor1870 : PastoralAnchor :=
  { node := node1870
    span := { cccId := 1870, spanStart := 0, spanEnd := 89, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/--
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
Scriptural anchor refining `pastoralAnchor1870` via its Romans citation.
-/
def mercyEpigraphAnchor1870 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1870
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
Verified structural bridge linking Article 8's opening mercy proclamation (`1846`)
and its *In Brief* mercy epigraph (`1870`) through cross-reference metadata.
-/
structure MercyPastoralBridge where
  openingAnchor : PastoralAnchor
  epigraphAnchor : PastoralAnchor
  openingIs1846 : openingAnchor.node.cccId = 1846
  epigraphIs1870 : epigraphAnchor.node.cccId = 1870
  openingNotInBrief : openingAnchor.node.isInBrief = false
  epigraphInBrief : epigraphAnchor.node.isInBrief = true
  summarizesOpening : 1846 ∈ epigraphAnchor.node.summarizesBodyIds
  listedInOpeningSummary : 1870 ∈ openingAnchor.node.summarizedByInBriefIds
  openingLinksEucharist : 1365 ∈ openingAnchor.node.marginCrossRefs
  openingLinksHolyName : 430 ∈ openingAnchor.node.marginCrossRefs

/-- Concrete verified bridge joining `pastoralAnchor1846` and `pastoralAnchor1870`. -/
def verifiedMercyPastoralBridge : MercyPastoralBridge :=
  { openingAnchor := pastoralAnchor1846
    epigraphAnchor := pastoralAnchor1870
    openingIs1846 := rfl
    epigraphIs1870 := rfl
    openingNotInBrief := rfl
    epigraphInBrief := rfl
    summarizesOpening := by decide
    listedInOpeningSummary := by decide
    openingLinksEucharist := by decide
    openingLinksHolyName := by decide }

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
Both pastoral nodes lie in valid bounds, remain distinct, and preserve span containment.
-/
theorem pastoral_anchors_valid_and_distinct :
    pastoralAnchor1846.node.cccId ≠ pastoralAnchor1870.node.cccId ∧
    (1 ≤ pastoralAnchor1846.node.cccId ∧ pastoralAnchor1846.node.cccId ≤ 2865) ∧
    (1 ≤ pastoralAnchor1870.node.cccId ∧ pastoralAnchor1870.node.cccId ≤ 2865) ∧
    pastoralAnchor1846.span.spanEnd = 338 ∧
    pastoralAnchor1870.span.spanEnd = 89 := by
  refine ⟨by decide, pastoralAnchor1846.cccId_in_bounds,
    pastoralAnchor1870.cccId_in_bounds, rfl, rfl⟩

/-! ### 2. Enumerations for Sin Taxonomy, Modalities, Vices, and Cooperation -/

/--
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
Expression modality of a sinful act (thought/desire, utterance/word, deed, or omission).
-/
inductive SinExpressionMode where
  | thoughtOrDesire
  | utterance
  | deed
  | omission
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
Classification axes used to organize human sins.
-/
inductive SinClassificationAxis where
  | byObject
  | byOpposedVirtue
  | byCommandment
  | byRecipient
  | bySpiritualOrCarnal
  | byExpressionMode
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
Primary relational recipient affected by a sinful act.
-/
inductive SinRecipient where
  | god
  | neighbor
  | self
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
Pauline contrast between flesh-driven disordered works and Spirit-borne fruits.
-/
inductive MoralDispositionOrigin where
  | worksOfTheFlesh
  | fruitOfTheSpirit
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
Relative victim-relation tier affecting gravity of offenses of the same species.
-/
inductive WrongedPartyTier where
  | stranger
  | parentOrFilial
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
Epistemic posture of the acting subject toward an act's moral disorder.
-/
inductive KnowledgePosture where
  | fullAwareness
  | unintentionalIgnorance
  | feignedIgnorance
  | hardnessOfHeart
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
Factors diminishing or negating subjective imputability without changing objective species.
-/
inductive ImputabilityModifier where
  | none
  | unintentionalIgnorance
  | passionPrompting
  | externalPressure
  | pathologicalDisorder
  | deliberateMalice
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
Seven traditional root ("capital") vices engendering secondary sins and vices.
-/
inductive CapitalSin where
  | pride
  | avarice
  | envy
  | wrath
  | lust
  | gluttony
  | slothAcedia
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
Five traditional offenses singled out as crying to heaven for divine justice.
-/
inductive CryingSinKind where
  | willfulMurder
  | sodomy
  | oppressionOfPeople
  | oppressionOfVulnerable
  | wageInjustice
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
Four modes of moral cooperation entailing co-responsibility for another's sin.
-/
inductive CooperationMode where
  | directVoluntaryParticipation
  | orderingAdvisingPraisingApproving
  | failureToDiscloseOrHinderWhenObligated
  | protectingEvildoers
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Detailed act profile extending `Kernel.SinEvaluationInput` with object-level, epistemic,
volitional, malice, and victim-relation parameters.
-/
structure SinActProfile where
  evalInput : SinEvaluationInput
  mode : SinExpressionMode
  recipient : SinRecipient
  knowledgePosture : KnowledgePosture
  imputabilityModifier : ImputabilityModifier
  hasGraveObject : Bool
  incompatibleWithCharity : Bool
  involvesMoralDisorder : Bool
  opposedToReason : Bool
  opposedToEternalLaw : Bool
  rootedInFreeWillHeart : Bool
  wrongedParty : WrongedPartyTier
  objWeight : Nat
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Profile satisfies all three conditions for mortal gravity via `Kernel.classifySinGravity`.
-/
def SinActProfile.gravity (p : SinActProfile) : SinGravityKind :=
  classifySinGravity p.evalInput

/--
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Predicate capturing the disjunctive definition of venial sin: light matter disorder OR
grave matter committed without full knowledge or without complete consent.
-/
def isVenialByDefinition (s : SinEvaluationInput) : Bool :=
  s.isMoralDefect &&
  ((!s.graveMatter) || (s.graveMatter && (!s.fullKnowledge || !s.deliberateConsent)))

/--
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Exact equivalence: `classifySinGravity` yields `.venial` iff `isVenialByDefinition` holds.
-/
theorem venial_iff_light_or_missing_condition (s : SinEvaluationInput) :
    classifySinGravity s = .venial ↔ isVenialByDefinition s = true := by
  unfold classifySinGravity isVenialByDefinition
  cases hg : s.graveMatter <;> cases hk : s.fullKnowledge <;>
    cases hc : s.deliberateConsent <;> cases hd : s.isMoralDefect <;> simp

/--
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
Comparative severity index combining base object weight and victim-relation aggravation.
-/
def SinActProfile.comparativeSeverity (p : SinActProfile) : Nat :=
  match p.wrongedParty with
  | .stranger => p.objWeight
  | .parentOrFilial => p.objWeight + 1

/--
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
Same grave object directed against a parent strictly exceeds the same act against a stranger.
-/
theorem filial_offense_strictly_graver (p : SinActProfile)
    (hp : p.wrongedParty = .parentOrFilial) :
    p.comparativeSeverity > ({ p with wrongedParty := .stranger } : SinActProfile).comparativeSeverity := by
  simp [SinActProfile.comparativeSeverity, hp]

/--
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
Feigned ignorance and hardness of heart augment rather than reduce voluntariness.
-/
def augmentsVoluntariness : KnowledgePosture → Bool
  | .feignedIgnorance => true
  | .hardnessOfHeart => true
  | .fullAwareness => false
  | .unintentionalIgnorance => false

/--
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
Only unintentional ignorance, passions, external pressures, or pathological conditions may
mitigate imputability; feigned ignorance and deliberate malice never mitigate.
-/
def mayMitigateImputability : ImputabilityModifier → Bool
  | .unintentionalIgnorance => true
  | .passionPrompting => true
  | .externalPressure => true
  | .pathologicalDisorder => true
  | .none => false
  | .deliberateMalice => false

/--
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
Feigned ignorance and hardness of heart never qualify as mitigating postures.
-/
theorem feigned_ignorance_does_not_mitigate :
    augmentsVoluntariness .feignedIgnorance = true ∧
    augmentsVoluntariness .hardnessOfHeart = true ∧
    augmentsVoluntariness .unintentionalIgnorance = false := by
  exact ⟨rfl, rfl, rfl⟩

/--
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
Deliberate malice never reduces subjective culpability.
-/
theorem malice_never_mitigates :
    mayMitigateImputability .deliberateMalice = false := rfl

/-! ### 3. Core Doctrinal Structures (`CCC 1847..1869`) -/

/--
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
@provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY
Structure encoding mercy reception through repentance/confession (`1847`) and the
superabundant grace-convicting double gift of the Spirit (`1848`).
-/
structure MercyAndConvictionDoctrine where
  Agent : Type
  admitsFaults : Agent → Prop
  receivesMercy : Agent → Prop
  hasConscienceTruthGift : Agent → Prop
  hasRedemptionCertaintyGift : Agent → Prop
  graceSuperaboundsOverSin : Bool
  creationWithoutCooperation : Bool
  salvationRequiresCooperation : Bool
  mercyRequiresAcknowledgment : ∀ a, receivesMercy a → admitsFaults a
  repentantReceivesMercy : ∀ a, admitsFaults a → receivesMercy a
  graceUncoversSinForConversion : ∀ a, admitsFaults a →
    hasConscienceTruthGift a ∧ hasRedemptionCertaintyGift a
  spiritOfTruthIsConsoler : Bool

/--
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
@provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY
Definition of sin as disorder against reason/truth/conscience/eternal law (`1849`),
offense and disobedience against God opposed to Christ's obedience (`1850`),
and Paschal manifestation transforming the hour of darkness into forgiveness (`1851`).
-/
structure SinNatureAndPaschalDoctrine where
  Act : Type
  isSin : Act → Prop
  contraryToReason : Act → Prop
  contraryToTruth : Act → Prop
  contraryToRightConscience : Act → Prop
  failsLoveOfGodAndNeighbor : Act → Prop
  perverseAttachmentToGoods : Act → Prop
  woundsHumanNature : Act → Prop
  injuresHumanSolidarity : Act → Prop
  contraryToEternalLaw : Act → Prop
  modeOf : Act → SinExpressionMode
  offendsGod : Act → Prop
  opposesGodsLove : Act → Prop
  isDisobedience : Act → Prop
  selfLoveToContemptOfGod : Act → Prop
  opposedToChristsObedience : Act → Prop
  sinDefinition : ∀ a, isSin a →
    contraryToReason a ∧ contraryToTruth a ∧ contraryToRightConscience a ∧
    failsLoveOfGodAndNeighbor a ∧ perverseAttachmentToGoods a ∧
    woundsHumanNature a ∧ injuresHumanSolidarity a ∧ contraryToEternalLaw a
  sinIsOffenseAgainstGod : ∀ a, isSin a →
    offendsGod a ∧ opposesGodsLove a ∧ isDisobedience a ∧
    selfLoveToContemptOfGod a ∧ opposedToChristsObedience a
  passionManifestsSinViolence : Bool
  passionBecomesSourceOfForgiveness : Bool
  paschalMercyVanquishesSin : Bool

/--
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
Taxonomy of sins contrasting flesh-works and Spirit-fruit (`1852`), multiple classification
axes, and common rootedness in the human heart / free will alongside charity (`1853`).
-/
structure SinTaxonomyDoctrine where
  Act : Type
  isSin : Act → Prop
  originOf : Act → MoralDispositionOrigin
  excludesFromKingdom : Act → Prop
  worksOfFleshExclude : ∀ a, originOf a = .worksOfTheFlesh → excludesFromKingdom a
  fruitOfSpiritDoesNotExclude : ∀ a, originOf a = .fruitOfTheSpirit → ¬ excludesFromKingdom a
  supportedAxes : List SinClassificationAxis
  allSixAxesSupported : ∀ ax : SinClassificationAxis, ax ∈ supportedAxes
  rootedInHumanHeart : Act → Prop
  sinRootedInHeart : ∀ a, isSin a → rootedInHumanHeart a
  charityResidesInHeart : Bool
  sinWoundsCharityInHeart : Bool
  objectOf : Act → MoralObject
  modeOf : Act → SinExpressionMode
  recipientOf : Act → SinRecipient
  opposesVirtue : Act → Prop

/--
@provenance ccc_id=1854 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1856 span=0..770 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
Unified gravity doctrine linking `Kernel.SinGravity` to Decalogue matter grading (`1858`),
knowledge/consent/imputability (`1859..1860`), eternal consequences vs. judgment of persons
(`1861`), venial reparability (`1862..1863`), and final impenitence (`1864`).
-/
structure SinGravityDoctrine where
  kernelSinGravity : SinGravity
  kernelCanonical : kernelSinGravity.isCanonical = true
  Agent : Type
  State : Type
  stateOf : Agent → State
  hasCharity : State → Prop
  hasSanctifyingGrace : State → Prop
  inCovenantWithGod : State → Prop
  excludedFromKingdom : State → Prop
  repented : Agent → Prop
  deliberatelyRefusesMercy : Agent → Prop
  commitsMortal : Agent → SinActProfile → Prop
  commitsVenial : Agent → SinActProfile → Prop
  knowsMoralPrinciplesInConscience : Agent → Prop
  everyAgentKnowsNaturalLawPrinciples : ∀ ag, knowsMoralPrinciplesInConscience ag
  mortalDestroysCharityAndGrace : ∀ ag p,
    commitsMortal ag p → p.gravity = .mortal →
    ¬ hasCharity (stateOf ag) ∧ ¬ hasSanctifyingGrace (stateOf ag)
  mortalTurnsFromUltimateEnd : Bool
  unrepentedMortalExcludes : ∀ ag p,
    commitsMortal ag p → ¬ repented ag → excludedFromKingdom (stateOf ag)
  personJudgmentReservedToGod : Bool
  venialAllowsCharityAndGrace : ∀ ag p,
    commitsVenial ag p → p.gravity = .venial →
    hasCharity (stateOf ag) ∧ hasSanctifyingGrace (stateOf ag) ∧ inCovenantWithGod (stateOf ag)
  venialWeakensCharityAndMeritsTemporalPenalty : Bool
  venialReparableWithGraceAndConfession : Bool
  venialIsReparable : venialReparableWithGraceAndConfession = true
  unrepentedVenialDisposesTowardMortal : Bool
  mercyUnlimitedIfRepented : ∀ ag, repented ag → ¬ deliberatelyRefusesMercy ag →
    ¬ excludedFromKingdom (stateOf ag)
  refusalOfMercyCanLeadToEternalLoss : ∀ ag, deliberatelyRefusesMercy ag →
    ¬ repented ag → excludedFromKingdom (stateOf ag)
  reconciliationRequiredOrdinarilyForMortal : Bool

/--
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Proliferation of sin into vice (`1865`), seven capital sins (`1866`), five crying sins
(`1867`), four modes of cooperation (`1868`), and analogous social structures of sin (`1869`).
-/
structure SinProliferationAndSocialDoctrine where
  Agent : Type
  Act : Type
  Vice : Type
  SocialStructure : Type
  isVenialSin : Act → Prop
  repeatsAct : Agent → Act → Prop
  engendersVice : Agent → Vice → Prop
  cloudsConscience : Agent → Prop
  corruptsConcreteJudgment : Agent → Prop
  destroysMoralSenseAtRoot : Agent → Prop
  repetitionEngendersVice : ∀ ag a, repeatsAct ag a →
    (∃ v, engendersVice ag v) ∧ cloudsConscience ag ∧ corruptsConcreteJudgment ag
  moralSenseNeverDestroyedAtRoot : ∀ ag, ¬ destroysMoralSenseAtRoot ag
  capitalSinOf : CapitalSin → Vice
  allCapitalSinsPresent : ∀ c : CapitalSin, ∃ v, capitalSinOf c = v
  capitalSinsEngenderOthers : Bool
  cryingSinPresent : CryingSinKind → Prop
  allCryingSinsRecognized : ∀ cs : CryingSinKind, cryingSinPresent cs
  isPersonalAct : Act → Prop
  cooperatesInSin : Agent → CooperationMode → Act → Prop
  coResponsibleForSin : Agent → Act → Prop
  cooperationEntailsResponsibility : ∀ ag m a,
    cooperatesInSin ag m a → coResponsibleForSin ag a
  arisesFromPersonalSins : SocialStructure → Prop
  inducesVictimsToEvil : SocialStructure → Prop
  isAnalogousSocialSin : SocialStructure → Prop
  structuresAreSocialSinAnalogously : ∀ st,
    arisesFromPersonalSins st → inducesVictimsToEvil st → isAnalogousSocialSin st
  causesConcupiscenceViolenceInjustice : Bool

/--
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
@provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
@provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
@provenance ccc_id=1854 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1856 span=0..770 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Complete doctrinal package for Article 8 (`CCC 1846..1869`).
-/
structure SinDoctrineSystem where
  pastoralBridge : MercyPastoralBridge
  mercyConviction : MercyAndConvictionDoctrine
  naturePaschal : SinNatureAndPaschalDoctrine
  taxonomy : SinTaxonomyDoctrine
  gravity : SinGravityDoctrine
  proliferation : SinProliferationAndSocialDoctrine

/-! ### 4. Core Doctrinal Theorems -/

/--
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
@provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY
Receiving divine mercy implies both prior fault acknowledgment and the Spirit's double gift.
-/
theorem mercy_entails_confession_and_double_gift (sys : SinDoctrineSystem)
    (a : sys.mercyConviction.Agent) (hmerc : sys.mercyConviction.receivesMercy a) :
    sys.mercyConviction.admitsFaults a ∧
    sys.mercyConviction.hasConscienceTruthGift a ∧
    sys.mercyConviction.hasRedemptionCertaintyGift a := by
  have hadm := sys.mercyConviction.mercyRequiresAcknowledgment a hmerc
  have hg := sys.mercyConviction.graceUncoversSinForConversion a hadm
  exact ⟨hadm, hg.1, hg.2⟩

/--
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
Direct delegation to `Kernel.mortal_iff_three_conditions` for `SinActProfile`.
-/
theorem profile_mortal_iff_three_conditions (p : SinActProfile) :
    p.gravity = .mortal ↔
      p.evalInput.graveMatter = true ∧
      p.evalInput.fullKnowledge = true ∧
      p.evalInput.deliberateConsent = true :=
  mortal_iff_three_conditions p.evalInput

/--
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
Grave matter missing either full knowledge or deliberate consent drops to venial sin
rather than mortal sin.
-/
theorem grave_matter_without_knowledge_or_consent_is_venial (p : SinActProfile)
    (hdef : p.evalInput.isMoralDefect = true)
    (hmiss : p.evalInput.fullKnowledge = false ∨ p.evalInput.deliberateConsent = false) :
    p.gravity ≠ .mortal ∧ p.gravity = .venial := by
  have hnotm : p.gravity ≠ .mortal := by
    apply missing_any_condition_not_mortal p.evalInput
    rcases hmiss with hk | hc
    · right; left; exact hk
    · right; right; exact hc
  have hven : p.gravity = .venial := by
    unfold SinActProfile.gravity
    rw [venial_iff_light_or_missing_condition]
    unfold isVenialByDefinition
    cases hg : p.evalInput.graveMatter with
    | false => simp [hdef]
    | true =>
      rcases hmiss with hk | hc
      · simp [hdef, hk]
      · simp [hdef, hc]
  exact ⟨hnotm, hven⟩

/--
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
A single agent state cannot simultaneously be the result of mortal sin (charity lost)
and venial sin (charity preserved), and the kernel forbids collapsing mortal into venial.
-/
theorem mortal_vs_venial_state_incompatibility (sys : SinDoctrineSystem)
    (ag : sys.gravity.Agent) (pm pv : SinActProfile)
    (hpm : pm.gravity = .mortal) (hpv : pv.gravity = .venial) :
    ¬ (sys.gravity.commitsMortal ag pm ∧ sys.gravity.commitsVenial ag pv) ∧
    sys.gravity.kernelSinGravity.gravityOf sys.gravity.kernelSinGravity.mortalSample ≠ .venial := by
  refine ⟨?_, (sinGravity_blocks_laxism_and_rigorism sys.gravity.kernelSinGravity
    sys.gravity.kernelCanonical).1⟩
  rintro ⟨hm, hv⟩
  have hloss := (sys.gravity.mortalDestroysCharityAndGrace ag pm hm hpm).1
  have hkeep := (sys.gravity.venialAllowsCharityAndGrace ag pv hv hpv).1
  exact hloss hkeep

/--
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
Final impenitence vs. repentance dichotomy: unrepented refusal excludes while repentance
without refusal avoids exclusion.
-/
theorem repentance_vs_final_impenitence (sys : SinDoctrineSystem)
    (ag : sys.gravity.Agent) :
    (sys.gravity.repented ag → ¬ sys.gravity.deliberatelyRefusesMercy ag →
      ¬ sys.gravity.excludedFromKingdom (sys.gravity.stateOf ag)) ∧
    (sys.gravity.deliberatelyRefusesMercy ag → ¬ sys.gravity.repented ag →
      sys.gravity.excludedFromKingdom (sys.gravity.stateOf ag)) :=
  ⟨sys.gravity.mercyUnlimitedIfRepented ag, sys.gravity.refusalOfMercyCanLeadToEternalLoss ag⟩

/--
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
Repeated sin clouds conscience without erasing the moral sense at its root, while cooperation
creates co-responsibility and personal sins propagate into analogous structures of sin.
-/
theorem proliferation_preserves_moral_root_and_tracks_complicity (sys : SinDoctrineSystem)
    (ag : sys.proliferation.Agent) (a : sys.proliferation.Act)
    (cm : CooperationMode) (st : sys.proliferation.SocialStructure)
    (hrep : sys.proliferation.repeatsAct ag a)
    (hcoop : sys.proliferation.cooperatesInSin ag cm a)
    (hpers : sys.proliferation.arisesFromPersonalSins st)
    (hind : sys.proliferation.inducesVictimsToEvil st) :
    (∃ v, sys.proliferation.engendersVice ag v) ∧
    ¬ sys.proliferation.destroysMoralSenseAtRoot ag ∧
    sys.proliferation.coResponsibleForSin ag a ∧
    sys.proliferation.isAnalogousSocialSin st :=
  ⟨(sys.proliferation.repetitionEngendersVice ag a hrep).1,
    sys.proliferation.moralSenseNeverDestroyedAtRoot ag,
    sys.proliferation.cooperationEntailsResponsibility ag cm a hcoop,
    sys.proliferation.structuresAreSocialSinAnalogously st hpers hind⟩

/-! ### 5. *In Brief* Block `B53` (`CCC 1870..1876`) Entailments with Explicit Bridge Hypotheses -/

/--
@provenance ccc_id=1871 span=0..215 register=R3_DEONTIC
*In Brief* `CCC 1871` summary obligation: utterance/deed/desire against eternal law,
offense against God, and disobedience opposite Christ's obedience.
-/
def InBrief1871 (D : SinNatureAndPaschalDoctrine) (a : D.Act) : Prop :=
  (D.modeOf a = .utterance ∨ D.modeOf a = .deed ∨ D.modeOf a = .thoughtOrDesire) →
  D.contraryToEternalLaw a ∧ D.offendsGod a ∧ D.isDisobedience a ∧ D.opposedToChristsObedience a

/--
@provenance ccc_id=1871 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
Entailment of `InBrief1871` directly from `CCC 1849` and `CCC 1850`.
-/
theorem inBrief1871_entailed (sys : SinDoctrineSystem)
    (a : sys.naturePaschal.Act) (hsin : sys.naturePaschal.isSin a) :
    InBrief1871 sys.naturePaschal a := by
  intro _
  have hdef := sys.naturePaschal.sinDefinition a hsin
  have hgod := sys.naturePaschal.sinIsOffenseAgainstGod a hsin
  exact ⟨hdef.2.2.2.2.2.2.2, hgod.1, hgod.2.2.1, hgod.2.2.2.2⟩

/--
@provenance ccc_id=1872 span=0..86 register=R3_DEONTIC
*In Brief* `CCC 1872` summary obligation: contrary to reason, wounding nature, injuring solidarity.
-/
def InBrief1872 (D : SinNatureAndPaschalDoctrine) (a : D.Act) : Prop :=
  D.contraryToReason a ∧ D.woundsHumanNature a ∧ D.injuresHumanSolidarity a

/--
@provenance ccc_id=1872 span=0..86 register=R3_DEONTIC
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
Direct entailment of `InBrief1872` from `CCC 1849`.
-/
theorem inBrief1872_entailed (sys : SinDoctrineSystem)
    (a : sys.naturePaschal.Act) (hsin : sys.naturePaschal.isSin a) :
    InBrief1872 sys.naturePaschal a := by
  have hdef := sys.naturePaschal.sinDefinition a hsin
  exact ⟨hdef.1, hdef.2.2.2.2.2.1, hdef.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1873 span=0..120 register=R3_DEONTIC
Explicit bridge premise for `CCC 1873`: object-level disorder determines grave matter.
-/
structure InBrief1873Bridge (sys : SinDoctrineSystem) : Prop where
  gravityPrincipallyByObject :
    ∀ p : SinActProfile, p.hasGraveObject = true → p.evalInput.graveMatter = true

/--
@provenance ccc_id=1873 span=0..120 register=R3_DEONTIC
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
@provenance ccc_id=1854 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1856 span=0..770 register=R3_DEONTIC
Entailment of `InBrief1873` from `CCC 1853`, `1854`, `1856` plus explicit object-to-gravity bridge.
-/
theorem inBrief1873_entailed (sys : SinDoctrineSystem)
    (hbridge : InBrief1873Bridge sys)
    (a : sys.taxonomy.Act) (hsin : sys.taxonomy.isSin a)
    (p : SinActProfile) (hobj : p.hasGraveObject = true) :
    sys.taxonomy.rootedInHumanHeart a ∧
    SinClassificationAxis.byObject ∈ sys.taxonomy.supportedAxes ∧
    p.evalInput.graveMatter = true :=
  ⟨sys.taxonomy.sinRootedInHeart a hsin,
    sys.taxonomy.allSixAxesSupported .byObject,
    hbridge.gravityPrincipallyByObject p hobj⟩

/--
@provenance ccc_id=1874 span=0..285 register=R3_DEONTIC
Explicit bridge premise for `CCC 1874`: without charity, eternal beatitude is impossible.
-/
structure InBrief1874Bridge (sys : SinDoctrineSystem) : Prop where
  beatitudeRequiresCharity :
    ∀ st : sys.gravity.State, ¬ sys.gravity.hasCharity st → sys.gravity.excludedFromKingdom st

/--
@provenance ccc_id=1874 span=0..285 register=R3_DEONTIC
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
Entailment of `InBrief1874` from `1855`, `1857`, `1859`, `1861` and `InBrief1874Bridge`.
-/
theorem inBrief1874_entailed (sys : SinDoctrineSystem)
    (hbridge : InBrief1874Bridge sys)
    (ag : sys.gravity.Agent) (p : SinActProfile)
    (hgrav : p.evalInput.graveMatter = true)
    (hknow : p.evalInput.fullKnowledge = true)
    (hcons : p.evalInput.deliberateConsent = true)
    (hcom : sys.gravity.commitsMortal ag p)
    (hunrep : ¬ sys.gravity.repented ag) :
    p.gravity = .mortal ∧
    ¬ sys.gravity.hasCharity (sys.gravity.stateOf ag) ∧
    sys.gravity.excludedFromKingdom (sys.gravity.stateOf ag) := by
  have hm : p.gravity = .mortal :=
    (profile_mortal_iff_three_conditions p).mpr ⟨hgrav, hknow, hcons⟩
  have hnch : ¬ sys.gravity.hasCharity (sys.gravity.stateOf ag) :=
    (sys.gravity.mortalDestroysCharityAndGrace ag p hcom hm).1
  have hexcl : sys.gravity.excludedFromKingdom (sys.gravity.stateOf ag) :=
    hbridge.beatitudeRequiresCharity (sys.gravity.stateOf ag) hnch
  have _ := sys.gravity.unrepentedMortalExcludes ag p hcom hunrep
  exact ⟨hm, hnch, hexcl⟩

/--
@provenance ccc_id=1875 span=0..103 register=R3_DEONTIC
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
Entailment of `InBrief1875`: venial sin preserves charity and remains reparable with grace.
-/
theorem inBrief1875_entailed (sys : SinDoctrineSystem)
    (ag : sys.gravity.Agent) (p : SinActProfile)
    (hcom : sys.gravity.commitsVenial ag p)
    (hven : p.gravity = .venial) :
    sys.gravity.hasCharity (sys.gravity.stateOf ag) ∧
    sys.gravity.inCovenantWithGod (sys.gravity.stateOf ag) ∧
    sys.gravity.venialReparableWithGraceAndConfession = true := by
  have hkeep := sys.gravity.venialAllowsCharityAndGrace ag p hcom hven
  exact ⟨hkeep.1, hkeep.2.2, sys.gravity.venialIsReparable⟩

/--
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
Explicit bridge premise for `CCC 1876`: the repetition-to-vice mechanism of `1865` applies
even to repeated *venial* sins, linking them into the capital-sin taxonomy (`1866`).
-/
structure InBrief1876Bridge (sys : SinDoctrineSystem) : Prop where
  venialRepetitionCountsAsRepetition :
    ∀ (ag : sys.proliferation.Agent) (a : sys.proliferation.Act),
      sys.proliferation.isVenialSin a →
      sys.proliferation.repeatsAct ag a →
      ∃ c : CapitalSin, sys.proliferation.engendersVice ag (sys.proliferation.capitalSinOf c)

/--
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
Entailment of `InBrief1876` from `CCC 1865`, `1866`, and `InBrief1876Bridge`.
-/
theorem inBrief1876_entailed (sys : SinDoctrineSystem)
    (hbridge : InBrief1876Bridge sys)
    (ag : sys.proliferation.Agent) (a : sys.proliferation.Act)
    (hven : sys.proliferation.isVenialSin a)
    (hrep : sys.proliferation.repeatsAct ag a) :
    (∃ v, sys.proliferation.engendersVice ag v) ∧
    (∃ c : CapitalSin, sys.proliferation.engendersVice ag (sys.proliferation.capitalSinOf c)) ∧
    ¬ sys.proliferation.destroysMoralSenseAtRoot ag :=
  ⟨(sys.proliferation.repetitionEngendersVice ag a hrep).1,
    hbridge.venialRepetitionCountsAsRepetition ag a hven hrep,
    sys.proliferation.moralSenseNeverDestroyedAtRoot ag⟩

/-! ### 6. Constructive Non-Degenerate Witness (Track A Sanity Check) -/

private inductive SampleSinAct where
  | graveInjustice
  | minorImperfection
  | charitableAct
  deriving DecidableEq, Repr, BEq

private inductive SampleAgent where
  | penitent
  | impenitent
  | venialStruggler
  deriving DecidableEq, Repr, BEq

private inductive SampleState where
  | inGrace
  | lostGrace
  deriving DecidableEq, Repr, BEq

private inductive SampleVice where
  | vicePride
  | viceAvarice
  | viceEnvy
  | viceWrath
  | viceLust
  | viceGluttony
  | viceSloth
  deriving DecidableEq, Repr, BEq

private def sampleCapitalMap : CapitalSin → SampleVice
  | .pride => .vicePride
  | .avarice => .viceAvarice
  | .envy => .viceEnvy
  | .wrath => .viceWrath
  | .lust => .viceLust
  | .gluttony => .viceGluttony
  | .slothAcedia => .viceSloth

private def sampleMoralAct (isEvil : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := !isEvil
    conscience :=
      { attunedToObjectiveOrder := !isEvil
        invincibleIgnorance := false
        culpableNegligence := isEvil
        followsJudgmentInGoodFaith := !isEvil }
    object :=
      { objectLabel := if isEvil then "graveWrong" else "lightDefect"
        conformsToTrueGood := !isEvil
        intrinsicallyEvil := isEvil
        intrinsicallyDisordered := isEvil }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := if isEvil then "unjustGain" else "hastyWord"
                conformsToTrueGood := !isEvil
                orderedToUltimateEnd := !isEvil
                isIntrinsicallyEvil := isEvil }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

private def sampleKernelSinGravity : SinGravity :=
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

private def sampleMortalProfile : SinActProfile :=
  { evalInput :=
      { graveMatter := true
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := true }
    mode := .deed
    recipient := .neighbor
    knowledgePosture := .fullAwareness
    imputabilityModifier := .none
    hasGraveObject := true
    incompatibleWithCharity := true
    involvesMoralDisorder := true
    opposedToReason := true
    opposedToEternalLaw := true
    rootedInFreeWillHeart := true
    wrongedParty := .stranger
    objWeight := 10 }

private def sampleVenialProfile : SinActProfile :=
  { evalInput :=
      { graveMatter := false
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := false }
    mode := .utterance
    recipient := .neighbor
    knowledgePosture := .fullAwareness
    imputabilityModifier := .none
    hasGraveObject := false
    incompatibleWithCharity := false
    involvesMoralDisorder := true
    opposedToReason := true
    opposedToEternalLaw := true
    rootedInFreeWillHeart := true
    wrongedParty := .stranger
    objWeight := 1 }

private def sampleSinSystem : SinDoctrineSystem :=
  { pastoralBridge := verifiedMercyPastoralBridge
    mercyConviction :=
      { Agent := SampleAgent
        admitsFaults := fun a => a = .penitent ∨ a = .venialStruggler
        receivesMercy := fun a => a = .penitent ∨ a = .venialStruggler
        hasConscienceTruthGift := fun a => a = .penitent ∨ a = .venialStruggler
        hasRedemptionCertaintyGift := fun a => a = .penitent ∨ a = .venialStruggler
        graceSuperaboundsOverSin := true
        creationWithoutCooperation := true
        salvationRequiresCooperation := true
        mercyRequiresAcknowledgment := fun _ h => h
        repentantReceivesMercy := fun _ h => h
        graceUncoversSinForConversion := fun _ h => ⟨h, h⟩
        spiritOfTruthIsConsoler := true }
    naturePaschal :=
      { Act := SampleSinAct
        isSin := fun a => a ≠ .charitableAct
        contraryToReason := fun a => a ≠ .charitableAct
        contraryToTruth := fun a => a ≠ .charitableAct
        contraryToRightConscience := fun a => a ≠ .charitableAct
        failsLoveOfGodAndNeighbor := fun a => a ≠ .charitableAct
        perverseAttachmentToGoods := fun a => a ≠ .charitableAct
        woundsHumanNature := fun a => a ≠ .charitableAct
        injuresHumanSolidarity := fun a => a ≠ .charitableAct
        contraryToEternalLaw := fun a => a ≠ .charitableAct
        modeOf := fun
          | .graveInjustice => .deed
          | .minorImperfection => .utterance
          | .charitableAct => .deed
        offendsGod := fun a => a ≠ .charitableAct
        opposesGodsLove := fun a => a ≠ .charitableAct
        isDisobedience := fun a => a ≠ .charitableAct
        selfLoveToContemptOfGod := fun a => a ≠ .charitableAct
        opposedToChristsObedience := fun a => a ≠ .charitableAct
        sinDefinition := fun _ h => ⟨h, h, h, h, h, h, h, h⟩
        sinIsOffenseAgainstGod := fun _ h => ⟨h, h, h, h, h⟩
        passionManifestsSinViolence := true
        passionBecomesSourceOfForgiveness := true
        paschalMercyVanquishesSin := true }
    taxonomy :=
      { Act := SampleSinAct
        isSin := fun a => a ≠ .charitableAct
        originOf := fun
          | .charitableAct => .fruitOfTheSpirit
          | _ => .worksOfTheFlesh
        excludesFromKingdom := fun a => a ≠ .charitableAct
        worksOfFleshExclude := fun a h => by
          cases a
          · intro hc; cases hc
          · intro hc; cases hc
          · cases h
        fruitOfSpiritDoesNotExclude := fun a h he => by
          cases a
          · cases h
          · cases h
          · exact he rfl
        supportedAxes :=
          [.byObject, .byOpposedVirtue, .byCommandment,
           .byRecipient, .bySpiritualOrCarnal, .byExpressionMode]
        allSixAxesSupported := fun ax => by cases ax <;> simp
        rootedInHumanHeart := fun a => a ≠ .charitableAct
        sinRootedInHeart := fun _ h => h
        charityResidesInHeart := true
        sinWoundsCharityInHeart := true
        objectOf := fun
          | .graveInjustice => (sampleMoralAct true).object
          | .minorImperfection => (sampleMoralAct false).object
          | .charitableAct => (sampleMoralAct false).object
        modeOf := fun
          | .graveInjustice => .deed
          | .minorImperfection => .utterance
          | .charitableAct => .deed
        recipientOf := fun _ => .neighbor
        opposesVirtue := fun a => a ≠ .charitableAct }
    gravity :=
      { kernelSinGravity := sampleKernelSinGravity
        kernelCanonical := rfl
        Agent := SampleAgent
        State := SampleState
        stateOf := fun
          | .impenitent => .lostGrace
          | _ => .inGrace
        hasCharity := fun s => s = .inGrace
        hasSanctifyingGrace := fun s => s = .inGrace
        inCovenantWithGod := fun s => s = .inGrace
        excludedFromKingdom := fun s => s = .lostGrace
        repented := fun a => a = .penitent ∨ a = .venialStruggler
        deliberatelyRefusesMercy := fun a => a = .impenitent
        commitsMortal := fun a p => a = .impenitent ∧ p.gravity = .mortal
        commitsVenial := fun a p => a = .venialStruggler ∧ p.gravity = .venial
        knowsMoralPrinciplesInConscience := fun ag => ag = ag
        everyAgentKnowsNaturalLawPrinciples := fun _ => rfl
        mortalDestroysCharityAndGrace := fun ag _ hm _ => by
          have ha : ag = .impenitent := hm.1
          subst ha
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        mortalTurnsFromUltimateEnd := true
        unrepentedMortalExcludes := fun ag _ hm _ => by
          have ha : ag = .impenitent := hm.1
          subst ha; rfl
        personJudgmentReservedToGod := true
        venialAllowsCharityAndGrace := fun ag _ hv _ => by
          have ha : ag = .venialStruggler := hv.1
          subst ha
          exact ⟨rfl, rfl, rfl⟩
        venialWeakensCharityAndMeritsTemporalPenalty := true
        venialReparableWithGraceAndConfession := true
        venialIsReparable := rfl
        unrepentedVenialDisposesTowardMortal := true
        mercyUnlimitedIfRepented := fun ag hr _ => by
          rcases hr with h | h <;> subst h <;> (intro hc; cases hc)
        refusalOfMercyCanLeadToEternalLoss := fun ag hdef _ => by
          subst hdef; rfl
        reconciliationRequiredOrdinarilyForMortal := true }
    proliferation :=
      { Agent := SampleAgent
        Act := SampleSinAct
        Vice := SampleVice
        SocialStructure := Bool
        isVenialSin := fun a => a = .minorImperfection
        repeatsAct := fun ag a => ag = .venialStruggler ∧ a = .minorImperfection
        engendersVice := fun ag v => ag = .venialStruggler ∧ v = .vicePride
        cloudsConscience := fun ag => ag = .venialStruggler
        corruptsConcreteJudgment := fun ag => ag = .venialStruggler
        destroysMoralSenseAtRoot := fun _ => False
        repetitionEngendersVice := fun ag _ h => by
          exact ⟨⟨.vicePride, h.1, rfl⟩, h.1, h.1⟩
        moralSenseNeverDestroyedAtRoot := fun _ h => h
        capitalSinOf := sampleCapitalMap
        allCapitalSinsPresent := fun c => ⟨sampleCapitalMap c, rfl⟩
        capitalSinsEngenderOthers := true
        cryingSinPresent := fun cs => cs = cs
        allCryingSinsRecognized := fun _ => rfl
        isPersonalAct := fun a => a ≠ .charitableAct
        cooperatesInSin := fun ag _ a => ag = .impenitent ∧ a = .graveInjustice
        coResponsibleForSin := fun ag a => ag = .impenitent ∧ a = .graveInjustice
        cooperationEntailsResponsibility := fun _ _ _ h => h
        arisesFromPersonalSins := fun b => b = true
        inducesVictimsToEvil := fun b => b = true
        isAnalogousSocialSin := fun b => b = true
        structuresAreSocialSinAnalogously := fun _ h _ => h
        causesConcupiscenceViolenceInjustice := true } }

/-- Constructive multi-element witness proving the Article 8 system and enumerations
are inhabited, satisfiable, and non-degenerate. -/
theorem sin_system_satisfiable_and_non_degenerate :
    (sampleMortalProfile.gravity = .mortal) ∧
    (sampleVenialProfile.gravity = .venial) ∧
    (sampleMortalProfile ≠ sampleVenialProfile) ∧
    (CapitalSin.pride ≠ CapitalSin.slothAcedia) ∧
    (CryingSinKind.willfulMurder ≠ CryingSinKind.wageInjustice) ∧
    (CooperationMode.directVoluntaryParticipation ≠ CooperationMode.protectingEvildoers) ∧
    (sampleSinSystem.naturePaschal.isSin .graveInjustice) ∧
    (¬ sampleSinSystem.naturePaschal.isSin .charitableAct) := by
  refine ⟨rfl, rfl, by decide, (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), (fun h => h rfl)⟩

end FormalCCC.BlindA.Pillar3.Sin
