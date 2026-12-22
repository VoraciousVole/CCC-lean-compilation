import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3

/-!
Blind Track B independent autoformalization for Pillar 3, Chapter 1, Article 8:
Sin (`CCC 1846..1876`, cluster `P3_09_Sin`, *In Brief* block `B53`: `1870..1876`
summarizing body paragraphs `1846..1869`).

Register breakdown from `structural_index.json`:
- `R4_PASTORAL` (2 paragraphs): `1846` (body, footnote 113 scriptural) and
  `1870` (*In Brief*, footnote 1 scriptural), anchored via
  `Kernel.PastoralAnchor` and `Kernel.LiturgicalPrayerAnchor`.
- `R1_ONTOLOGY` (2 paragraphs): `1848` (grace uncovering fault, double gift of
  conscience-truth and redemptive certainty) and `1851` (manifestation of fault
  and inexhaustible forgiveness in the Passion).
- `R3_DEONTIC` (27 paragraphs): `1847`, `1849`, `1850`, `1852..1869`, and
  `1871..1876`.

All doc-comments use concise original paraphrases. Every background link needed
to close an *In Brief* entailment is surfaced explicitly as a bridge hypothesis
parameter on the corresponding theorem.
-/

namespace FormalCCC.BlindB.Pillar3.Sin

open FormalCCC.Structure
open FormalCCC.Kernel

/-! ### 1. Structural Index Helpers & Pastoral Anchors (`1846`, `1870`, `B53`) -/

/-- Index lookup helper for `p3Chunk03` (`CCC 1841..1890`, 50 entries). -/
private def p3Chunk03At (offset : Nat) (h : offset < 50) : ParagraphNode :=
  p3Chunk03[offset]'(by rw [p3Chunk03_len]; exact h)

private theorem p3Chunk03At_valid (offset : Nat) (h : offset < 50) :
    nodeValid (p3Chunk03At offset h) = true :=
  (List.all_eq_true.mp p3Chunk03_valid) (p3Chunk03At offset h) (List.getElem_mem _)

/-!
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
-/
/-- Structural node for `CCC 1846` (offset 5 in `p3Chunk03`). -/
def node1846 : ParagraphNode := p3Chunk03At 5 (by omega)

/-!
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
-/
theorem node1846_metadata :
    node1846.cccId = 1846 ∧
    node1846.isInBrief = false ∧
    node1846.charLength = 338 ∧
    node1846.primaryRegister = .R4_PASTORAL ∧
    node1846.secondaryRegisters = [.R2_SACRAMENTAL] ∧
    node1846.marginCrossRefs = [1365, 430] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
-/
/-- Full span record linking `CCC 1846` to its pastoral register entry. -/
def span1846 : ProvenanceSpan :=
  { cccId := 1846, spanStart := 0, spanEnd := 338, register := .R4_PASTORAL }

/-!
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral anchor for `CCC 1846`. -/
def pastoralAnchor1846 : PastoralAnchor :=
  { node := node1846
    span := span1846
    isPastoral := rfl
    validNode := p3Chunk03At_valid 5 (by omega)
    validSpan := rfl }

/-!
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
-/
/-- Scripturally backed anchor for `CCC 1846` (Gospel mercy & Eucharist link). -/
def scripturalAnchor1846 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1846
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-!
@provenance ccc_id=1846 span=0..338 register=R4_PASTORAL
-/
theorem anchor1846_bounds_and_id :
    pastoralAnchor1846.span.cccId = pastoralAnchor1846.node.cccId ∧
    1 ≤ pastoralAnchor1846.node.cccId ∧
    pastoralAnchor1846.node.cccId ≤ 2865 ∧
    pastoralAnchor1846.span.spanStart ≤ pastoralAnchor1846.span.spanEnd ∧
    pastoralAnchor1846.span.spanEnd ≤ pastoralAnchor1846.node.charLength :=
  ⟨pastoralAnchor1846.matches_node_id,
   pastoralAnchor1846.cccId_in_bounds.1,
   pastoralAnchor1846.cccId_in_bounds.2,
   pastoralAnchor1846.span_bounded.1,
   pastoralAnchor1846.span_bounded.2⟩

/-!
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
-/
/-- Structural node for `CCC 1870` (offset 29 in `p3Chunk03`, *In Brief* `B53`). -/
def node1870 : ParagraphNode := p3Chunk03At 29 (by omega)

/-!
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
-/
theorem node1870_metadata :
    node1870.cccId = 1870 ∧
    node1870.isInBrief = true ∧
    node1870.charLength = 89 ∧
    node1870.primaryRegister = .R4_PASTORAL ∧
    node1870.secondaryRegisters = [.R1_ONTOLOGY] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-!
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
-/
/-- Full span record linking `CCC 1870` to its pastoral register entry. -/
def span1870 : ProvenanceSpan :=
  { cccId := 1870, spanStart := 0, spanEnd := 89, register := .R4_PASTORAL }

/-!
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
-/
/-- Non-vacuous pastoral anchor for `CCC 1870`. -/
def pastoralAnchor1870 : PastoralAnchor :=
  { node := node1870
    span := span1870
    isPastoral := rfl
    validNode := p3Chunk03At_valid 29 (by omega)
    validSpan := rfl }

/-!
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
-/
/-- Scripturally backed anchor for `CCC 1870` (*In Brief* opening mercy theme). -/
def scripturalAnchor1870 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor1870
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

/-!
@provenance ccc_id=1870 span=0..89 register=R4_PASTORAL
-/
theorem anchor1870_in_block_B53 :
    inBriefBlock_53.blockId = "B53" ∧
    blockValid inBriefBlock_53 = true ∧
    1870 ∈ inBriefBlock_53.inBriefIds ∧
    1846 ∈ inBriefBlock_53.bodyIds := by
  refine ⟨rfl, inBriefBlock_53_valid, ?_, ?_⟩ <;> decide

/-! ### 2. Mercy, Confession, and Grace Revealing Fault (`1847..1848`) -/

/-!
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
-/
/-- Disposition of a sinner confronting divine mercy (`CCC 1847`). -/
structure MercyReceptionState where
  createdWithoutAgentConsent : Bool
  savingRequiresFreeCooperation : Bool
  admitsAndConfessesFaults : Bool
  deniesPossessingSin : Bool
  receivesForgivenessAndCleansing : Bool
  selfDeceivedWithoutTruth : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
-/
/-- Admitting personal faults opens the agent to cleansing mercy; denial yields self-deception. -/
def MercyReceptionRules (m : MercyReceptionState) : Prop :=
  m.createdWithoutAgentConsent = true ∧
  m.savingRequiresFreeCooperation = true ∧
  (m.receivesForgivenessAndCleansing = true ↔ m.admitsAndConfessesFaults = true) ∧
  (m.deniesPossessingSin = true → m.selfDeceivedWithoutTruth = true ∧ m.admitsAndConfessesFaults = false)

/-!
@provenance ccc_id=1847 span=0..313 register=R3_DEONTIC
-/
theorem denying_sin_blocks_forgiveness {m : MercyReceptionState}
    (hr : MercyReceptionRules m) (hden : m.deniesPossessingSin = true) :
    m.selfDeceivedWithoutTruth = true ∧ m.receivesForgivenessAndCleansing = false := by
  have ⟨hdec, hno⟩ := hr.2.2.2 hden
  refine ⟨hdec, ?_⟩
  cases hrec : m.receivesForgivenessAndCleansing with
  | false => rfl
  | true =>
    have hadm := hr.2.2.1.mp hrec
    rw [hno] at hadm
    contradiction

/-!
@provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY
-/
/-- Ontological dynamic of superabundant grace uncovering fault (`CCC 1848`). -/
structure GraceConvictionProfile where
  graceSuperaboundsOverSin : Bool
  graceUncoversWoundBeforeHealing : Bool
  conscienceJudgesInternally : Bool
  spiritOfTruthActsAsConsoler : Bool
  giftTruthOfConscience : Bool
  giftCertaintyOfRedemption : Bool
  confersNewGraceAndLove : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY
-/
/-- Double gift structure conferred when the Spirit convinces the heart concerning sin. -/
def GraceConvictionInvariant (g : GraceConvictionProfile) : Prop :=
  g.graceSuperaboundsOverSin = true ∧
  g.graceUncoversWoundBeforeHealing = true ∧
  (g.conscienceJudgesInternally = true ∧ g.spiritOfTruthActsAsConsoler = true →
    g.giftTruthOfConscience = true ∧
    g.giftCertaintyOfRedemption = true ∧
    g.confersNewGraceAndLove = true)

/-!
@provenance ccc_id=1848 span=0..799 register=R1_ONTOLOGY
-/
theorem conviction_yields_double_gift {g : GraceConvictionProfile}
    (hinv : GraceConvictionInvariant g)
    (hcon : g.conscienceJudgesInternally = true)
    (hsp : g.spiritOfTruthActsAsConsoler = true) :
    g.giftTruthOfConscience = true ∧ g.giftCertaintyOfRedemption = true := by
  have h := hinv.2.2 ⟨hcon, hsp⟩
  exact ⟨h.1, h.2.1⟩

/-! ### 3. Definition, Theological Dimension, and Passion Manifestation (`1849..1851`) -/

/-!
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
-/
/-- Modes through which a sinful act occurs against the eternal law (`CCC 1849`). -/
inductive SinExpressionMode where
  | utterance
  | deed
  | desire
  | omission
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
-/
/-- Essential profile of sin as disordered act against reason, law, nature, and solidarity. -/
structure SinDefinitionProfile where
  mode : SinExpressionMode
  offendsReason : Bool
  offendsTruth : Bool
  offendsRightConscience : Bool
  failsGenuineLoveGodAndNeighbor : Bool
  causedByPerverseAttachment : Bool
  woundsHumanNature : Bool
  injuresHumanSolidarity : Bool
  contraryToEternalLaw : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
-/
/-- Predicate characterizing a canonical sinful act per `CCC 1849`. -/
def isCanonicalSinDefinition (d : SinDefinitionProfile) : Prop :=
  d.offendsReason = true ∧
  d.offendsTruth = true ∧
  d.offendsRightConscience = true ∧
  d.failsGenuineLoveGodAndNeighbor = true ∧
  d.causedByPerverseAttachment = true ∧
  d.woundsHumanNature = true ∧
  d.injuresHumanSolidarity = true ∧
  d.contraryToEternalLaw = true

/-!
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
-/
theorem canonical_sin_wounds_reason_nature_solidarity {d : SinDefinitionProfile}
    (h : isCanonicalSinDefinition d) :
    d.offendsReason = true ∧
    d.woundsHumanNature = true ∧
    d.injuresHumanSolidarity = true ∧
    d.contraryToEternalLaw = true :=
  ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-!
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
-/
/-- Theological dimension: sin as offense against God and revolt against Christ's obedience. -/
structure SinTheologicalDimension where
  offenseAgainstGod : Bool
  setsItselfAgainstGodsLove : Bool
  disobedienceLikeFirstSin : Bool
  proudSelfExaltationOverGod : Bool
  selfLoveUntoContemptOfGod : Bool
  opposedToChristsObedience : Bool
  christsObedienceSaves : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
-/
/-- Canonical theological characterization of sin (`CCC 1850`). -/
def isTheologicalOffense (t : SinTheologicalDimension) : Prop :=
  t.offenseAgainstGod = true ∧
  t.setsItselfAgainstGodsLove = true ∧
  t.disobedienceLikeFirstSin = true ∧
  t.proudSelfExaltationOverGod = true ∧
  t.selfLoveUntoContemptOfGod = true ∧
  t.opposedToChristsObedience = true ∧
  t.christsObedienceSaves = true

/-!
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
-/
theorem sin_opposes_god_and_christ_obedience {t : SinTheologicalDimension}
    (ht : isTheologicalOffense t) :
    t.offenseAgainstGod = true ∧
    t.disobedienceLikeFirstSin = true ∧
    t.opposedToChristsObedience = true :=
  ⟨ht.1, ht.2.2.1, ht.2.2.2.2.2.1⟩

/-!
@provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY
-/
/-- Concrete forms of hostility and weakness exposed during Christ's Passion (`CCC 1851`). -/
inductive PassionSinManifestation where
  | unbelief
  | murderousHatred
  | mockeryAndRejection
  | cowardiceOfJudge
  | crueltyOfSoldiers
  | betrayalByJudas
  | denialByPeter
  | flightOfDisciples
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY
-/
/-- Christ's Passion simultaneously exposes sin's violence and unleashes inexhaustible pardon. -/
structure PassionMercyParadox where
  manifestations : List PassionSinManifestation
  exposesSinViolenceClearly : Bool
  mercyVanquishesSin : Bool
  sacrificeBecomesInexhaustibleSourceOfPardon : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY
-/
def PassionMercyRules (p : PassionMercyParadox) : Prop :=
  p.manifestations.length > 0 ∧
  p.exposesSinViolenceClearly = true ∧
  p.mercyVanquishesSin = true ∧
  p.sacrificeBecomesInexhaustibleSourceOfPardon = true

/-!
@provenance ccc_id=1851 span=0..557 register=R1_ONTOLOGY
-/
theorem passion_both_reveals_and_forgives {p : PassionMercyParadox}
    (hp : PassionMercyRules p) :
    p.exposesSinViolenceClearly = true ∧
    p.sacrificeBecomesInexhaustibleSourceOfPardon = true :=
  ⟨hp.2.1, hp.2.2.2⟩

/-! ### 4. Variety and Taxonomy of Sins (`1852..1853`) -/

/-!
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
-/
/-- Representative Pauline categories contrasting fleshly works with spiritual fruit (`CCC 1852`). -/
inductive PaulineSinCategory where
  | impurityAndLicentiousness
  | idolatryAndSorcery
  | enmityStrifeAndAnger
  | selfishnessAndFactions
  | envyAndJealousy
  | drunkennessAndCarousing
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
-/
/-- Pauline list profile pairing a fleshly work category with kingdom exclusion warning. -/
structure PaulineVarietyProfile where
  category : PaulineSinCategory
  contrastsWithFruitOfSpirit : Bool
  excludesFromKingdomIfPracticed : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
-/
def PaulineVarietyInvariant (v : PaulineVarietyProfile) : Prop :=
  v.contrastsWithFruitOfSpirit = true ∧ v.excludesFromKingdomIfPracticed = true

/-!
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
-/
theorem pauline_flesh_work_excludes_kingdom {v : PaulineVarietyProfile}
    (hv : PaulineVarietyInvariant v) :
    v.excludesFromKingdomIfPracticed = true :=
  hv.2

/-!
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
-/
/-- Taxonomic target relation of a sinful act (`CCC 1853`). -/
inductive SinTargetRelation where
  | againstGod
  | againstNeighbor
  | againstSelf
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
-/
/-- Spiritual versus carnal classification (`CCC 1853`). -/
inductive SinSpiritCarnalAxis where
  | spiritual
  | carnal
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
-/
/-- Multi-axis taxonomy locating sin's root in human free will / heart (`CCC 1853`). -/
structure SinTaxonomyEntry where
  object : MoralObject
  opposedVirtueLabel : String
  violatedByExcess : Bool
  violatedCommandmentNum : Nat
  target : SinTargetRelation
  axis : SinSpiritCarnalAxis
  mode : SinExpressionMode
  rootInHumanHeartAndFreeWill : Bool
  charityAlsoResidesInHeart : Bool
  sinWoundsCharityInHeart : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
-/
/-- Canonical taxonomy invariant requiring heart-rooted agency and charity locus. -/
def SinTaxonomyInvariant (e : SinTaxonomyEntry) : Prop :=
  e.rootInHumanHeartAndFreeWill = true ∧
  e.charityAlsoResidesInHeart = true ∧
  e.sinWoundsCharityInHeart = true ∧
  1 ≤ e.violatedCommandmentNum ∧
  e.violatedCommandmentNum ≤ 10

/-!
@provenance ccc_id=1853 span=0..705 register=R3_DEONTIC
-/
theorem taxonomy_sin_root_and_charity_locus {e : SinTaxonomyEntry}
    (he : SinTaxonomyInvariant e) :
    e.rootInHumanHeartAndFreeWill = true ∧ e.sinWoundsCharityInHeart = true :=
  ⟨he.1, he.2.2.1⟩

/-! ### 5. Gravity: Mortal vs. Venial Sin (`1854..1864`) -/

/-!
@provenance ccc_id=1854 span=0..215 register=R3_DEONTIC
-/
/-- Epistemic grounding of the mortal/venial gravity distinction (`CCC 1854`). -/
structure GravityDistinctionBasis where
  evidentInScripture : Bool
  partOfChurchTradition : Bool
  corroboratedByHumanExperience : Bool
  mortalVenialDistinct : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1854 span=0..215 register=R3_DEONTIC
-/
def GravityBasisEstablished (b : GravityDistinctionBasis) : Prop :=
  b.evidentInScripture = true ∧
  b.partOfChurchTradition = true ∧
  b.corroboratedByHumanExperience = true ∧
  b.mortalVenialDistinct = true

/-!
@provenance ccc_id=1854 span=0..215 register=R3_DEONTIC
-/
theorem gravity_distinction_grounded {b : GravityDistinctionBasis}
    (hb : GravityBasisEstablished b) :
    b.mortalVenialDistinct = true ∧ b.partOfChurchTradition = true :=
  ⟨hb.2.2.2, hb.2.1⟩

/-!
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
-/
/-- Differential effect of sin gravity upon charity and orientation to beatitude (`CCC 1855`). -/
structure CharityImpactEffect where
  gravity : SinGravityKind
  destroysCharity : Bool
  turnsFromUltimateEndToInferiorGood : Bool
  allowsCharityToSubsist : Bool
  offendsAndWoundsCharity : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
-/
/-- Exact effect laws contrasting mortal destruction with venial wounding of charity. -/
def CharityImpactInvariant (c : CharityImpactEffect) : Prop :=
  match c.gravity with
  | .mortal =>
    c.destroysCharity = true ∧
    c.turnsFromUltimateEndToInferiorGood = true ∧
    c.allowsCharityToSubsist = false
  | .venial =>
    c.destroysCharity = false ∧
    c.allowsCharityToSubsist = true ∧
    c.offendsAndWoundsCharity = true
  | .none =>
    c.destroysCharity = false ∧
    c.allowsCharityToSubsist = true ∧
    c.offendsAndWoundsCharity = false

/-!
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
-/
theorem mortal_destroys_venial_preserves_charity
    {cm cv : CharityImpactEffect}
    (hm : cm.gravity = .mortal) (hv : cv.gravity = .venial)
    (him : CharityImpactInvariant cm) (hiv : CharityImpactInvariant cv) :
    cm.destroysCharity = true ∧
    cm.turnsFromUltimateEndToInferiorGood = true ∧
    cv.destroysCharity = false ∧
    cv.allowsCharityToSubsist = true ∧
    cv.offendsAndWoundsCharity = true := by
  simp only [CharityImpactInvariant, hm, hv] at him hiv
  exact ⟨him.1, him.2.1, hiv.1, hiv.2.1, hiv.2.2⟩

/-!
@provenance ccc_id=1856 span=0..770 register=R3_DEONTIC
-/
/-- Object-level compatibility with charity and ordinary sacramental remedy (`CCC 1856`). -/
structure ObjectCharityCompatibility where
  gravity : SinGravityKind
  objectIncompatibleWithCharity : Bool
  contradictsLoveOfGodOrNeighbor : Bool
  requiresNewMercyInitiative : Bool
  normallyRestoredViaReconciliation : Bool
  involvesNonOpposingDisorder : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1856 span=0..770 register=R3_DEONTIC
-/
def ObjectCharityRules (o : ObjectCharityCompatibility) : Prop :=
  (o.objectIncompatibleWithCharity = true →
    o.contradictsLoveOfGodOrNeighbor = true ∧
    o.requiresNewMercyInitiative = true ∧
    o.normallyRestoredViaReconciliation = true) ∧
  (o.gravity = .venial →
    o.objectIncompatibleWithCharity = false ∧
    o.involvesNonOpposingDisorder = true)

/-!
@provenance ccc_id=1856 span=0..770 register=R3_DEONTIC
-/
theorem mortal_object_requires_reconciliation {o : ObjectCharityCompatibility}
    (hr : ObjectCharityRules o) (hincomp : o.objectIncompatibleWithCharity = true) :
    o.normallyRestoredViaReconciliation = true ∧ o.requiresNewMercyInitiative = true := by
  have h := hr.1 hincomp
  exact ⟨h.2.2, h.2.1⟩

/-!
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
-/
/-- Direct re-export of the Kernel three-condition mortal-sin biconditional (`CCC 1857`). -/
theorem mortal_requires_all_three_conditions (s : SinEvaluationInput) :
    classifySinGravity s = .mortal ↔
      s.graveMatter = true ∧ s.fullKnowledge = true ∧ s.deliberateConsent = true :=
  mortal_iff_three_conditions s

/-!
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
-/
theorem mortal_excluded_if_any_condition_fails (s : SinEvaluationInput)
    (hmiss : s.graveMatter = false ∨ s.fullKnowledge = false ∨ s.deliberateConsent = false) :
    classifySinGravity s ≠ .mortal :=
  missing_any_condition_not_mortal s hmiss

/-!
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
-/
/-- Victim relationship affecting comparative gravity of offenses (`CCC 1858`). -/
inductive WrongedPartyKind where
  | stranger
  | parentOrKin
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
-/
/-- Decalogue-specified grave matter record with comparative ranking (`CCC 1858`). -/
structure GraveMatterSpec where
  decalogueCommandment : Nat
  objectRank : Nat
  victim : WrongedPartyKind
  isGraveByDecalogue : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
-/
/-- Aggravation score elevating violence against parents above violence against strangers. -/
def victimAggravationBonus : WrongedPartyKind → Nat
  | .stranger => 0
  | .parentOrKin => 1

/-!
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
-/
def effectiveGravityScore (g : GraveMatterSpec) : Nat :=
  g.objectRank + victimAggravationBonus g.victim

/-!
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
-/
theorem same_act_against_parent_graver_than_stranger (cmd rank : Nat) :
    effectiveGravityScore ⟨cmd, rank, .parentOrKin, true⟩ >
    effectiveGravityScore ⟨cmd, rank, .stranger, true⟩ := by
  simp [effectiveGravityScore, victimAggravationBonus]

/-!
@provenance ccc_id=1858 span=0..440 register=R3_DEONTIC
-/
theorem higher_object_rank_is_graver (cmd rLow rHigh : Nat) (v : WrongedPartyKind)
    (hlt : rLow < rHigh) :
    effectiveGravityScore ⟨cmd, rLow, v, true⟩ <
    effectiveGravityScore ⟨cmd, rHigh, v, true⟩ := by
  simp only [effectiveGravityScore]
  omega

/-!
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
-/
/-- Knowledge and deliberateness factors for personal mortal choice (`CCC 1859`). -/
structure KnowledgeConsentProfile where
  knowsSinfulCharacter : Bool
  knowsOppositionToGodsLaw : Bool
  consentSufficientlyDeliberate : Bool
  feignedIgnorance : Bool
  hardnessOfHeart : Bool
  voluntarinessHeightened : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
-/
/-- Full knowledge entails awareness of sinfulness and law opposition; feigned ignorance heightens guilt. -/
def KnowledgeConsentRules (k : KnowledgeConsentProfile) : Prop :=
  ((k.knowsSinfulCharacter = true ∧ k.knowsOppositionToGodsLaw = true) ↔
    k.knowsSinfulCharacter && k.knowsOppositionToGodsLaw = true) ∧
  (k.feignedIgnorance = true ∨ k.hardnessOfHeart = true →
    k.voluntarinessHeightened = true)

/-!
@provenance ccc_id=1859 span=0..336 register=R3_DEONTIC
-/
theorem feigned_ignorance_or_hardness_heightens_voluntariness
    {k : KnowledgeConsentProfile} (hr : KnowledgeConsentRules k)
    (h : k.feignedIgnorance = true ∨ k.hardnessOfHeart = true) :
    k.voluntarinessHeightened = true :=
  hr.2 h

/-!
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
-/
/-- Factors modifying imputability without erasing basic moral-law conscience (`CCC 1860`). -/
structure ImputabilityFactors where
  unintentionalIgnorance : Bool
  ignorantOfCoreMoralPrinciples : Bool
  passionsOrFeelingsPressure : Bool
  externalDuress : Bool
  pathologicalDisorder : Bool
  deliberateMalice : Bool
  modifier : ResponsibilityModifier
  gravestCulpability : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
-/
/-- Basic moral principles remain written in conscience; malice marks gravest culpability. -/
def ImputabilityRules (f : ImputabilityFactors) : Prop :=
  f.ignorantOfCoreMoralPrinciples = false ∧
  (f.unintentionalIgnorance = true →
    f.modifier = .diminished ∨ f.modifier = .negated) ∧
  ((f.passionsOrFeelingsPressure = true ∨ f.externalDuress = true ∨ f.pathologicalDisorder = true) →
    f.deliberateMalice = false → f.modifier ≠ .none) ∧
  (f.deliberateMalice = true → f.gravestCulpability = true)

/-!
@provenance ccc_id=1860 span=0..446 register=R3_DEONTIC
-/
theorem core_principles_known_and_malice_gravest {f : ImputabilityFactors}
    (hr : ImputabilityRules f) (hmal : f.deliberateMalice = true) :
    f.ignorantOfCoreMoralPrinciples = false ∧ f.gravestCulpability = true :=
  ⟨hr.1, hr.2.2.2 hmal⟩

/-!
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
-/
/-- Consequences of unrepented mortal sin and limits of human judgment (`CCC 1861`). -/
structure MortalConsequenceState where
  isRadicalPossibilityOfFreedom : Bool
  losesCharity : Bool
  deprivedOfSanctifyingGrace : Bool
  isRepentedAndForgiven : Bool
  excludedFromKingdom : Bool
  eternalDeathRisk : Bool
  canJudgeActObjectivelyGrave : Bool
  entrustsPersonJudgmentToGod : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
-/
def MortalConsequenceRules (m : MortalConsequenceState) : Prop :=
  m.isRadicalPossibilityOfFreedom = true ∧
  m.losesCharity = true ∧
  m.deprivedOfSanctifyingGrace = true ∧
  (m.isRepentedAndForgiven = false → m.excludedFromKingdom = true ∧ m.eternalDeathRisk = true) ∧
  m.canJudgeActObjectivelyGrave = true ∧
  m.entrustsPersonJudgmentToGod = true

/-!
@provenance ccc_id=1861 span=0..530 register=R3_DEONTIC
-/
theorem unrepented_mortal_excludes_kingdom_and_reserves_person_judgment
    {m : MortalConsequenceState} (hr : MortalConsequenceRules m)
    (hunrep : m.isRepentedAndForgiven = false) :
    m.losesCharity = true ∧
    m.deprivedOfSanctifyingGrace = true ∧
    m.excludedFromKingdom = true ∧
    m.eternalDeathRisk = true ∧
    m.entrustsPersonJudgmentToGod = true := by
  have h := hr.2.2.2.1 hunrep
  exact ⟨hr.2.1, hr.2.2.1, h.1, h.2, hr.2.2.2.2.2⟩

/-!
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
-/
/-- Exact two-disjunct definition of venial sin matching `Kernel.classifySinGravity` (`CCC 1862`). -/
theorem venial_iff_light_matter_or_incomplete_mortal_conditions (s : SinEvaluationInput)
    (hdef : s.isMoralDefect = true) :
    classifySinGravity s = .venial ↔
      s.graveMatter = false ∨ s.fullKnowledge = false ∨ s.deliberateConsent = false := by
  unfold classifySinGravity
  cases hg : s.graveMatter <;> cases hk : s.fullKnowledge <;> cases hc : s.deliberateConsent <;>
    simp [hdef]

/-!
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
-/
/-- Effects, non-rupture of covenant, accumulation danger, and remedy of venial sin (`CCC 1863`). -/
structure VenialEffectsProfile where
  weakensCharity : Bool
  disorderedAffectionForCreatedGoods : Bool
  impedesVirtueProgress : Bool
  meritsTemporalPunishment : Bool
  deliberateUnrepentedCount : Nat
  disposesTowardMortalSin : Bool
  breaksCovenantWithGod : Bool
  deprivesSanctifyingGraceOrFriendship : Bool
  humanlyReparableWithGrace : Bool
  remedyViaConfession : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
-/
def VenialEffectsRules (v : VenialEffectsProfile) : Prop :=
  v.weakensCharity = true ∧
  v.disorderedAffectionForCreatedGoods = true ∧
  v.impedesVirtueProgress = true ∧
  v.meritsTemporalPunishment = true ∧
  v.breaksCovenantWithGod = false ∧
  v.deprivesSanctifyingGraceOrFriendship = false ∧
  v.humanlyReparableWithGrace = true ∧
  v.remedyViaConfession = true ∧
  (v.deliberateUnrepentedCount > 0 → v.disposesTowardMortalSin = true)

/-!
@provenance ccc_id=1863 span=0..892 register=R3_DEONTIC
-/
theorem venial_preserves_covenant_yet_accumulation_risks_mortal
    {v : VenialEffectsProfile} (hr : VenialEffectsRules v)
    (hcnt : v.deliberateUnrepentedCount > 0) :
    v.breaksCovenantWithGod = false ∧
    v.deprivesSanctifyingGraceOrFriendship = false ∧
    v.humanlyReparableWithGrace = true ∧
    v.disposesTowardMortalSin = true ∧
    v.remedyViaConfession = true :=
  ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2 hcnt, hr.2.2.2.2.2.2.2.1⟩

/-!
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
-/
/-- Unbounded divine mercy contrasted with deliberate final refusal to repent (`CCC 1864`). -/
structure MercyVsImpenitenceState where
  godMercyHasNoLimit : Bool
  deliberatelyRefusesMercyByRepenting : Bool
  rejectsSpiritSalvationAndPardon : Bool
  hardnessLeadsToFinalImpenitence : Bool
  eternalLossPossible : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
-/
def MercyVsImpenitenceRules (m : MercyVsImpenitenceState) : Prop :=
  m.godMercyHasNoLimit = true ∧
  (m.deliberatelyRefusesMercyByRepenting = true →
    m.rejectsSpiritSalvationAndPardon = true ∧
    m.hardnessLeadsToFinalImpenitence = true ∧
    m.eternalLossPossible = true) ∧
  (m.deliberatelyRefusesMercyByRepenting = false →
    m.rejectsSpiritSalvationAndPardon = false)

/-!
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
-/
theorem unforgivable_sin_stems_only_from_deliberate_refusal
    {m : MercyVsImpenitenceState} (hr : MercyVsImpenitenceRules m) :
    m.godMercyHasNoLimit = true ∧
    (m.rejectsSpiritSalvationAndPardon = true → m.deliberatelyRefusesMercyByRepenting = true) := by
  refine ⟨hr.1, ?_⟩
  intro hrej
  cases href : m.deliberatelyRefusesMercyByRepenting with
  | true => rfl
  | false =>
    have hno := hr.2.2 href
    rw [hno] at hrej
    contradiction

/-! ### 6. Proliferation, Vices, Capital Sins, and Social Sin (`1865..1869`) -/

/-!
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
-/
/-- Feedback loop of repeated sin engendering vice without erasing moral root (`CCC 1865`). -/
structure ViceProliferationState where
  repeatedSinActs : Nat
  createsProclivityAndVice : Bool
  cloudsConscience : Bool
  corruptsConcreteJudgment : Bool
  destroysMoralSenseAtRoot : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
-/
def ViceProliferationRules (v : ViceProliferationState) : Prop :=
  (v.repeatedSinActs ≥ 2 →
    v.createsProclivityAndVice = true ∧
    v.cloudsConscience = true ∧
    v.corruptsConcreteJudgment = true) ∧
  v.destroysMoralSenseAtRoot = false

/-!
@provenance ccc_id=1865 span=0..303 register=R3_DEONTIC
-/
theorem repeated_sin_engenders_vice_never_erases_root
    {v : ViceProliferationState} (hr : ViceProliferationRules v)
    (hrep : v.repeatedSinActs ≥ 2) :
    v.createsProclivityAndVice = true ∧
    v.cloudsConscience = true ∧
    v.destroysMoralSenseAtRoot = false := by
  have h := hr.1 hrep
  exact ⟨h.1, h.2.1, hr.2⟩

/-!
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
-/
/-- The seven classical capital sins that engender further sins and vices (`CCC 1866`). -/
inductive CapitalSin where
  | pride
  | avarice
  | envy
  | wrath
  | lust
  | gluttony
  | slothAcedia
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
-/
def allCapitalSins : List CapitalSin :=
  [.pride, .avarice, .envy, .wrath, .lust, .gluttony, .slothAcedia]

/-!
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
-/
theorem seven_capital_sins_complete :
    allCapitalSins.length = 7 ∧
    ∀ c : CapitalSin, c ∈ allCapitalSins := by
  refine ⟨rfl, ?_⟩
  intro c
  cases c <;> simp [allCapitalSins]

/-!
@provenance ccc_id=1866 span=0..347 register=R3_DEONTIC
-/
/-- Classification descriptor linking a vice to its opposed virtue and capital root. -/
structure ViceClassification where
  capitalRoot : CapitalSin
  opposedVirtueLabel : String
  engendersFurtherSinsAndVices : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
-/
/-- Traditional offenses regarded as crying out to heaven (`CCC 1867`). -/
inductive SinCryingToHeaven where
  | fratricideBloodOfAbel
  | sodomiteSin
  | oppressionOfPeoples
  | wrongingForeignerWidowOrphan
  | wageInjustice
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
-/
def allSinsCryingToHeaven : List SinCryingToHeaven :=
  [.fratricideBloodOfAbel, .sodomiteSin, .oppressionOfPeoples,
   .wrongingForeignerWidowOrphan, .wageInjustice]

/-!
@provenance ccc_id=1867 span=0..251 register=R3_DEONTIC
-/
theorem five_sins_crying_to_heaven_complete :
    allSinsCryingToHeaven.length = 5 ∧
    ∀ s : SinCryingToHeaven, s ∈ allSinsCryingToHeaven := by
  refine ⟨rfl, ?_⟩
  intro s
  cases s <;> simp [allSinsCryingToHeaven]

/-!
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
-/
/-- Four modes of culpable cooperation in another person's sin (`CCC 1868`). -/
inductive CooperationInSinMode where
  | directVoluntaryParticipation
  | orderingAdvisingPraisingOrApproving
  | omittingRequiredDisclosureOrPrevention
  | protectingEvildoers
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
-/
/-- Responsibility assessment combining personal-act character and cooperative guilt. -/
structure SinCooperationAssessment where
  isPersonalAct : Bool
  hasObligationToPreventOrDisclose : Bool
  cooperationModes : List CooperationInSinMode
  responsibleForOthersSin : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
-/
def isCulpableCooperator (a : SinCooperationAssessment) : Bool :=
  a.cooperationModes.any fun
    | .directVoluntaryParticipation => true
    | .orderingAdvisingPraisingOrApproving => true
    | .omittingRequiredDisclosureOrPrevention => a.hasObligationToPreventOrDisclose
    | .protectingEvildoers => true

/-!
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
-/
theorem omission_culpable_only_when_obligated (hasOblig : Bool) :
    isCulpableCooperator
      ⟨true, hasOblig, [.omittingRequiredDisclosureOrPrevention], hasOblig⟩ = hasOblig := by
  simp [isCulpableCooperator]

/-!
@provenance ccc_id=1868 span=0..334 register=R3_DEONTIC
-/
theorem direct_participation_always_culpable (hasOblig : Bool) (r : Bool) :
    isCulpableCooperator
      ⟨true, hasOblig, [.directVoluntaryParticipation], r⟩ = true := by
  simp [isCulpableCooperator]

/-!
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
-/
/-- Structural sin mechanism linking personal offenses to unjust institutions (`CCC 1869`). -/
structure SocialSinStructure where
  fostersComplicity : Bool
  spreadsConcupiscenceViolenceInjustice : Bool
  originatesFromPersonalSins : Bool
  generatesInstitutionsContraryToGood : Bool
  inducesVictimsTowardEvil : Bool
  socialSinIsAnalogousNotReplacingPersonal : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
-/
def SocialSinInvariant (s : SocialSinStructure) : Prop :=
  s.fostersComplicity = true ∧
  s.spreadsConcupiscenceViolenceInjustice = true ∧
  s.originatesFromPersonalSins = true ∧
  s.generatesInstitutionsContraryToGood = true ∧
  s.inducesVictimsTowardEvil = true ∧
  s.socialSinIsAnalogousNotReplacingPersonal = true

/-!
@provenance ccc_id=1869 span=0..384 register=R3_DEONTIC
-/
theorem social_sin_rooted_in_personal_sin {s : SocialSinStructure}
    (hs : SocialSinInvariant s) :
    s.originatesFromPersonalSins = true ∧
    s.socialSinIsAnalogousNotReplacingPersonal = true ∧
    s.generatesInstitutionsContraryToGood = true :=
  ⟨hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.1⟩

/-! ### 7. *In Brief* Block `B53` Entailments (`1871..1876`) with Explicit Bridges -/

/-!
@provenance ccc_id=1871 span=0..215 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1871` target summary combining eternal-law definition and disobedience. -/
structure Summary1871 where
  contraryToEternalLaw : Bool
  isOffenseAgainstGod : Bool
  isDisobedienceOppositeChrist : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1871 span=0..215 register=R3_DEONTIC
-/
theorem inBrief_1871_entailed
    (d : SinDefinitionProfile) (t : SinTheologicalDimension)
    (hd : isCanonicalSinDefinition d) (ht : isTheologicalOffense t)
    (bridgeLawMode : d.mode = .utterance ∨ d.mode = .deed ∨ d.mode = .desire)
    (out : Summary1871)
    (h1 : out.contraryToEternalLaw = d.contraryToEternalLaw)
    (h2 : out.isOffenseAgainstGod = t.offenseAgainstGod)
    (h3 : out.isDisobedienceOppositeChrist = t.opposedToChristsObedience) :
    (d.mode = .utterance ∨ d.mode = .deed ∨ d.mode = .desire) ∧
    out.contraryToEternalLaw = true ∧
    out.isOffenseAgainstGod = true ∧
    out.isDisobedienceOppositeChrist = true := by
  refine ⟨bridgeLawMode, ?_, ?_, ?_⟩
  · rw [h1]; exact hd.2.2.2.2.2.2.2
  · rw [h2]; exact ht.1
  · rw [h3]; exact ht.2.2.2.2.2.1

/-!
@provenance ccc_id=1872 span=0..86 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1872` entailed directly from `CCC 1849`. -/
theorem inBrief_1872_entailed (d : SinDefinitionProfile) (hd : isCanonicalSinDefinition d) :
    d.offendsReason = true ∧ d.woundsHumanNature = true ∧ d.injuresHumanSolidarity = true :=
  ⟨hd.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩

/-!
@provenance ccc_id=1873 span=0..120 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1873` target summary: heart root and object-determined species/gravity. -/
structure Summary1873 where
  rootInHeart : Bool
  kindsPrincipallyByObject : Bool
  gravityPrincipallyByObject : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1873 span=0..120 register=R3_DEONTIC
-/
theorem inBrief_1873_entailed
    (e : SinTaxonomyEntry) (he : SinTaxonomyInvariant e)
    (out : Summary1873)
    (bridgeHeart : out.rootInHeart = e.rootInHumanHeartAndFreeWill)
    (bridgeObjectPrincipal :
      e.object.isIntrinsicallyDisordered = true ∨ e.object.isGood = true →
        out.kindsPrincipallyByObject = true ∧ out.gravityPrincipallyByObject = true)
    (hObjClassified : e.object.isIntrinsicallyDisordered = true ∨ e.object.isGood = true) :
    out.rootInHeart = true ∧
    out.kindsPrincipallyByObject = true ∧
    out.gravityPrincipallyByObject = true := by
  have hobj := bridgeObjectPrincipal hObjClassified
  refine ⟨?_, hobj.1, hobj.2⟩
  rw [bridgeHeart]
  exact he.1

/-!
@provenance ccc_id=1874 span=0..285 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1874` target summary for mortal sin and eternal beatitude loss. -/
structure Summary1874 where
  classifiedMortal : Bool
  destroysCharity : Bool
  eternalBeatitudeImpossibleWithoutCharity : Bool
  unrepentedBringsEternalDeath : Bool
  deriving DecidableEq, Repr, BEq

/-!
@provenance ccc_id=1874 span=0..285 register=R3_DEONTIC
-/
theorem inBrief_1874_entailed
    (s : SinEvaluationInput)
    (ci : CharityImpactEffect)
    (mc : MortalConsequenceState)
    (hgrave : s.graveMatter = true)
    (hknow : s.fullKnowledge = true)
    (hcons : s.deliberateConsent = true)
    (hciMort : ci.gravity = .mortal)
    (hciInv : CharityImpactInvariant ci)
    (hmcRules : MortalConsequenceRules mc)
    (hunrep : mc.isRepentedAndForgiven = false)
    (out : Summary1874)
    (bridgeBeatitudeNeedsCharity : ci.destroysCharity = true →
      out.eternalBeatitudeImpossibleWithoutCharity = true)
    (hCls : out.classifiedMortal = (classifySinGravity s == .mortal))
    (hDes : out.destroysCharity = ci.destroysCharity)
    (hDeath : out.unrepentedBringsEternalDeath = mc.eternalDeathRisk) :
    classifySinGravity s = .mortal ∧
    out.classifiedMortal = true ∧
    out.destroysCharity = true ∧
    out.eternalBeatitudeImpossibleWithoutCharity = true ∧
    out.unrepentedBringsEternalDeath = true := by
  have hmort : classifySinGravity s = .mortal :=
    (mortal_iff_three_conditions s).mpr ⟨hgrave, hknow, hcons⟩
  simp only [CharityImpactInvariant, hciMort] at hciInv
  have hmc := unrepented_mortal_excludes_kingdom_and_reserves_person_judgment hmcRules hunrep
  refine ⟨hmort, ?_, ?_, bridgeBeatitudeNeedsCharity hciInv.1, ?_⟩
  · rw [hCls, hmort]; rfl
  · rw [hDes]; exact hciInv.1
  · rw [hDeath]; exact hmc.2.2.2.1

/-!
@provenance ccc_id=1875 span=0..103 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1875` entailed from `CCC 1855` and `CCC 1863`. -/
theorem inBrief_1875_entailed
    (ci : CharityImpactEffect) (ve : VenialEffectsProfile)
    (hven : ci.gravity = .venial)
    (hciInv : CharityImpactInvariant ci)
    (hveRules : VenialEffectsRules ve) :
    ci.allowsCharityToSubsist = true ∧
    ci.destroysCharity = false ∧
    ve.humanlyReparableWithGrace = true := by
  simp only [CharityImpactInvariant, hven] at hciInv
  exact ⟨hciInv.2.1, hciInv.1, hveRules.2.2.2.2.2.2.1⟩

/-!
@provenance ccc_id=1876 span=0..94 register=R3_DEONTIC
-/
/-- *In Brief* `CCC 1876` entailed from `CCC 1865` and `CCC 1866` with explicit venial bridge. -/
theorem inBrief_1876_entailed
    (vp : ViceProliferationState) (vc : ViceClassification)
    (hvpRules : ViceProliferationRules vp)
    (venialRepeated : Nat)
    (hVenRep : venialRepeated ≥ 2)
    (bridgeVenialCountsAsRepeatedSin : vp.repeatedSinActs ≥ venialRepeated) :
    vp.createsProclivityAndVice = true ∧
    vp.cloudsConscience = true ∧
    vp.destroysMoralSenseAtRoot = false ∧
    vc.capitalRoot ∈ allCapitalSins := by
  have hrep : vp.repeatedSinActs ≥ 2 := Nat.le_trans hVenRep bridgeVenialCountsAsRepeatedSin
  have hv := repeated_sin_engenders_vice_never_erases_root hvpRules hrep
  exact ⟨hv.1, hv.2.1, hv.2.2, seven_capital_sins_complete.2 vc.capitalRoot⟩

/-! ### 8. Kernel `SinGravity` Instantiation & Anti-Collapse Separation -/

/-!
@provenance ccc_id=1855 span=0..269 register=R3_DEONTIC
@provenance ccc_id=1857 span=0..183 register=R3_DEONTIC
@provenance ccc_id=1862 span=0..225 register=R3_DEONTIC
@provenance ccc_id=1864 span=0..392 register=R3_DEONTIC
-/
/-- Constructive Blind B check pairing `SinGravity` anti-laxism/rigorism with three-condition inputs. -/
theorem blindB_sinGravity_anti_collapse (sg : SinGravity) (hcanon : sg.isCanonical = true)
    (mortalIn venialIn : SinEvaluationInput)
    (hm : mortalIn.graveMatter = true ∧ mortalIn.fullKnowledge = true ∧ mortalIn.deliberateConsent = true)
    (hvDef : venialIn.isMoralDefect = true)
    (hvMiss : venialIn.graveMatter = false ∨ venialIn.fullKnowledge = false ∨ venialIn.deliberateConsent = false) :
    classifySinGravity mortalIn = .mortal ∧
    classifySinGravity venialIn = .venial ∧
    classifySinGravity mortalIn ≠ classifySinGravity venialIn ∧
    sg.gravityOf sg.mortalSample ≠ .venial ∧
    sg.mortalDestroysSanctifyingGrace = true ∧
    sg.venialWoundsNotDestroysCharity = true ∧
    sg.noSinBeyondGodsMercyIfRepented = true := by
  have hmCls : classifySinGravity mortalIn = .mortal := (mortal_iff_three_conditions mortalIn).mpr hm
  have hvCls : classifySinGravity venialIn = .venial :=
    (venial_iff_light_matter_or_incomplete_mortal_conditions venialIn hvDef).mpr hvMiss
  have hanti := sinGravity_blocks_laxism_and_rigorism sg hcanon
  refine ⟨hmCls, hvCls, ?_, hanti.1, hanti.2.1, hanti.2.2.1, hanti.2.2.2⟩
  rw [hmCls, hvCls]
  intro h
  cases h

end FormalCCC.BlindB.Pillar3.Sin
