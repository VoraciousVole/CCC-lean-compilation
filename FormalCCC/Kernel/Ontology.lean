import FormalCCC.Kernel.Core

/-!
Metaphysical and dogmatic ontology foundations for `FormalCCC.Kernel`:
1. Trinitarian Essence (`Ousia`) vs. Person / Subsistent Relation (`Hypostasis`)
   (`CCC 252..255, 258`), blocking flat equality transitivity collapse.
2. Analogical Predication (`CCC 41..43` / Lateran IV *DS* 806), separating
   `CreatorDomain` and `CreatureDomain` and blocking univocal finitude transfer.
3. Creation, Primary vs. Secondary Causality, and Grace-Free-Will cooperation
   (`CCC 290, 302, 308, 2001..2002`) for cross-pillar scaling.
-/

namespace FormalCCC.Kernel

/-!
@provenance ccc_id=252 span=0..377 register=R1_ONTOLOGY
@provenance ccc_id=253 span=0..513 register=R1_ONTOLOGY
@provenance ccc_id=254 span=0..548 register=R1_ONTOLOGY
@provenance ccc_id=255 span=0..741 register=R1_ONTOLOGY
@provenance ccc_id=258 span=0..722 register=R1_ONTOLOGY
Trinitarian Essence (`Ousia`) vs. Person (`Hypostasis`) and Subsistent Relations.
-/

/-- The four Trinitarian relations of origin (CCC 252, 254, 255). -/
inductive RelationOfOrigin where
  | paternity
  | filiation
  | activeSpiration
  | passiveSpiration
  deriving DecidableEq, Repr, BEq

/--
Opposition of relationship (*relatio oppositionis*, Florence DS 1330 / CCC 255):
real distinction obtains solely between mutually opposed origin relations
(paternity vs. filiation; active spiration vs. passive spiration).
-/
def hasOppositionOfRelation : RelationOfOrigin → RelationOfOrigin → Bool
  | .paternity, .filiation => true
  | .filiation, .paternity => true
  | .activeSpiration, .passiveSpiration => true
  | .passiveSpiration, .activeSpiration => true
  | _, _ => false

theorem hasOppositionOfRelation_symm (r1 r2 : RelationOfOrigin) :
    hasOppositionOfRelation r1 r2 = hasOppositionOfRelation r2 r1 := by
  cases r1 <;> cases r2 <;> rfl

theorem hasOppositionOfRelation_irrefl (r : RelationOfOrigin) :
    hasOppositionOfRelation r r = false := by
  cases r <;> rfl

/-- Canonical carrier for the numerically one indivisible divine Essence (`Ousia`). -/
inductive CanonicalDivineOusia where
  | oneGodhead
  deriving DecidableEq, Repr, BEq

/-- Canonical carrier for the three really distinct divine Persons (`Hypostasis`). -/
inductive CanonicalDivineHypostasis where
  | father
  | son
  | holySpirit
  deriving DecidableEq, Repr, BEq

/-- Projection from each distinct Person to the single indivisible divine Essence. -/
def CanonicalDivineHypostasis.ousiaOf : CanonicalDivineHypostasis → CanonicalDivineOusia
  | _ => .oneGodhead

/-- Personal propriety (origin relation) distinguishing each canonical Person. -/
def CanonicalDivineHypostasis.propriety : CanonicalDivineHypostasis → RelationOfOrigin
  | .father => .paternity
  | .son => .filiation
  | .holySpirit => .passiveSpiration

theorem canonicalHypostasis_distinct :
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.son ∧
    CanonicalDivineHypostasis.son ≠ CanonicalDivineHypostasis.holySpirit ∧
    CanonicalDivineHypostasis.father ≠ CanonicalDivineHypostasis.holySpirit := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

theorem canonicalHypostasis_same_ousia (h1 h2 : CanonicalDivineHypostasis) :
    h1.ousiaOf = h2.ousiaOf := by
  cases h1 <;> cases h2 <;> rfl

/--
Sorted Trinitarian ontology structure separating `DivineOusia` (cardinality 1)
from `DivineHypostasis` (cardinality 3) and relations of origin (`CCC 252..258`).
Packaged as a Lean `structure` (never bare doctrinal assertions) so non-triviality
and anti-collapse are verified constructively.
-/
structure TrinitarianOntology where
  DivineOusia : Type
  DivineHypostasis : Type
  OperationAdExtra : Type
  godOusia : DivineOusia
  father : DivineHypostasis
  son : DivineHypostasis
  holySpirit : DivineHypostasis
  ousiaOf : DivineHypostasis → DivineOusia
  oneIndivisibleOusia : ∀ o : DivineOusia, o = godOusia
  fatherIsGod : ousiaOf father = godOusia
  sonIsGod : ousiaOf son = godOusia
  spiritIsGod : ousiaOf holySpirit = godOusia
  threeDistinctHypostases : father ≠ son ∧ son ≠ holySpirit ∧ father ≠ holySpirit
  completeTriad : ∀ h : DivineHypostasis, h = father ∨ h = son ∨ h = holySpirit
  generates : DivineHypostasis → DivineHypostasis → Prop
  spirates : DivineHypostasis → DivineHypostasis → DivineHypostasis → Prop
  fatherGeneratesSon : generates father son
  generatesOnlyFatherToSon : ∀ a b, generates a b → a = father ∧ b = son
  onePrincipleSpiration : spirates father son holySpirit
  spiratesOnlyFatherSonToSpirit : ∀ a b c, spirates a b c → a = father ∧ b = son ∧ c = holySpirit
  opposedByOrigin : DivineHypostasis → DivineHypostasis → Prop
  everythingOneExceptOpposition :
    ∀ h1 h2 : DivineHypostasis,
      (h1 = h2 ∨ opposedByOrigin h1 h2) ∧ (opposedByOrigin h1 h2 → h1 ≠ h2)
  perichoresis : DivineHypostasis → DivineHypostasis → Prop
  perichoresisTotal : ∀ h1 h2 : DivineHypostasis, perichoresis h1 h2
  actsAdExtra : DivineHypostasis → OperationAdExtra → Prop
  inseparableOperationAdExtra :
    ∀ (h1 h2 : DivineHypostasis) (op : OperationAdExtra),
      actsAdExtra h1 op ↔ actsAdExtra h2 op
  personalPropriety : DivineHypostasis → RelationOfOrigin
  proprietiesMatch :
    personalPropriety father = .paternity ∧
    personalPropriety son = .filiation ∧
    personalPropriety holySpirit = .passiveSpiration
  personalAppropriation : DivineHypostasis → OperationAdExtra → RelationOfOrigin
  appropriationByPropriety : ∀ h op, personalAppropriation h op = personalPropriety h

/--
Anti-collapse lemma (`CCC 253..254`): sharing the exact same `DivineOusia`
does NOT collapse `DivineHypostasis` identity by flat transitivity.
-/
theorem ousia_identity_does_not_collapse_hypostases (T : TrinitarianOntology) :
    T.ousiaOf T.father = T.ousiaOf T.son ∧
    T.ousiaOf T.son = T.ousiaOf T.holySpirit ∧
    T.father ≠ T.son ∧
    T.son ≠ T.holySpirit ∧
    T.father ≠ T.holySpirit := by
  refine ⟨?_, ?_, T.threeDistinctHypostases.1, T.threeDistinctHypostases.2.1, T.threeDistinctHypostases.2.2⟩
  · rw [T.fatherIsGod, T.sonIsGod]
  · rw [T.sonIsGod, T.spiritIsGod]

/-- Anti-solitariness lemma (`CCC 254`): `DivineHypostasis` cannot collapse to a 1-element domain. -/
theorem no_hypostasis_one_element_collapse (T : TrinitarianOntology) :
    ¬ (∀ x y : T.DivineHypostasis, x = y) := by
  intro hcollapse
  exact T.threeDistinctHypostases.1 (hcollapse T.father T.son)

/-- Consubstantiality lemma (`CCC 253`): all Persons possess the identical `DivineOusia`. -/
theorem all_hypostases_consubstantial (T : TrinitarianOntology) :
    ∀ h1 h2 : T.DivineHypostasis, T.ousiaOf h1 = T.ousiaOf h2 := by
  intro h1 h2
  rw [T.oneIndivisibleOusia (T.ousiaOf h1), T.oneIndivisibleOusia (T.ousiaOf h2)]

/-- Asymmetry and irreflexivity of eternal generation (`CCC 240, 242, 254`). -/
theorem generation_irreflexive_and_asymmetric (T : TrinitarianOntology) :
    (∀ x, ¬ T.generates x x) ∧ (∀ x y, T.generates x y → ¬ T.generates y x) := by
  constructor
  · intro x hgen
    have h := T.generatesOnlyFatherToSon x x hgen
    exact T.threeDistinctHypostases.1 (h.1.symm.trans h.2)
  · intro x y hxy hyx
    have h1 := T.generatesOnlyFatherToSon x y hxy
    have h2 := T.generatesOnlyFatherToSon y x hyx
    have hfs : T.father = T.son := h1.1.symm.trans h2.2
    exact T.threeDistinctHypostases.1 hfs

/-!
@provenance ccc_id=41 span=0..431 register=R1_ONTOLOGY
@provenance ccc_id=42 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=43 span=0..468 register=R1_ONTOLOGY
Analogical Predication (`CCC 41..43` / Lateran IV *DS* 806).
Separates Creator and Creature domains so creaturely finitude, composition,
sex differentiation, and fallibility never transfer univocally to God.
-/

/-- Domain marker separating uncreated Creator from finite created order. -/
inductive OntologicalDomain where
  | creatorDivine
  | createdFinite
  deriving DecidableEq, Repr, BEq

/-- Transcendent Creator domain profile (`CCC 42..43`). -/
structure CreatorDomain where
  label : String
  isInfinite : Bool
  isSimple : Bool
  isEternal : Bool
  deriving DecidableEq, Repr, BEq

/-- Finite created domain profile (`CCC 41..42, 239`). -/
structure CreatureDomain where
  label : String
  isFinite : Bool
  isComposite : Bool
  isTemporal : Bool
  isSexDifferentiated : Bool
  isFallible : Bool
  deriving DecidableEq, Repr, BEq

/-- Tagged disjoint union ensuring Creator and Creature never inhabit a single untyped equality. -/
inductive DomainSubject where
  | divine (creator : CreatorDomain)
  | creature (created : CreatureDomain)
  deriving DecidableEq, Repr, BEq

theorem creator_ne_creature (d : CreatorDomain) (c : CreatureDomain) :
    DomainSubject.divine d ≠ DomainSubject.creature c := by
  intro h
  cases h

/-- Human composite mode of signifying (`modus significandi`, `CCC 43`). -/
structure ModusSignificandi where
  conceptualMode : String
  boundedByFinitude : Bool
  carriesComposition : Bool
  carriesCreaturelyDefect : Bool
  deriving DecidableEq, Repr, BEq

/-- Reality signified (`res significata`) genuinely attaining to God (`CCC 43`). -/
structure ResSignificata where
  perfectionName : String
  compatibleWithSimplicity : Bool
  viaAffirmationisGround : Bool
  viaNegationisPurified : Bool
  deriving DecidableEq, Repr, BEq

/--
Analogical predicate bundling *res significata*, *modus significandi*,
triplex via (*via affirmationis*, *via negationis*, *via eminentiae*),
and Lateran IV *maior dissimilitudo* (`CCC 41..43`).
-/
structure AnalogicalPredicate where
  res : ResSignificata
  creatureModus : ModusSignificandi
  viaAffirmationis : Bool
  viaNegationis : Bool
  viaEminentiae : Bool
  maiorDissimilitudo : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the predicate has been purified of creaturely finitude/defects before divine attribution. -/
def AnalogicalPredicate.isProperlyPurified (p : AnalogicalPredicate) : Bool :=
  p.viaAffirmationis &&
  p.viaNegationis &&
  p.viaEminentiae &&
  p.maiorDissimilitudo &&
  p.res.compatibleWithSimplicity &&
  p.res.viaNegationisPurified

/--
Analogical predication system encoding `CCC 41..43` domain separation:
perfection predicates hold across Creator and creatures analogically while
creaturely spatiotemporal finitude never holds of the Creator.
-/
structure AnalogicalPredicationSystem where
  Entity : Type
  isCreator : Entity → Prop
  isCreature : Entity → Prop
  analogicallyGood : Entity → Prop
  finiteSpatiotemporal : Entity → Prop
  creatorCreatureDisjoint : ∀ x, ¬ (isCreator x ∧ isCreature x)
  creatorNotFinite : ∀ x, isCreator x → ¬ finiteSpatiotemporal x
  creatureFiniteWhenGood : ∀ x, isCreature x → analogicallyGood x → finiteSpatiotemporal x
  maiorDissimilitudoHolds : ∀ g c, isCreator g → isCreature c → g ≠ c

/--
Univocity trap refutation (`CCC 42..43`): if God is analogically good and not
spatiotemporally finite, the univocal rule `∀ x, analogicallyGood x → finiteSpatiotemporal x`
is impossible.
-/
theorem analogical_blocks_univocal_leak (A : AnalogicalPredicationSystem)
    {g : A.Entity} (hg : A.isCreator g) (hgood : A.analogicallyGood g) :
    ¬ (∀ x : A.Entity, A.analogicallyGood x → A.finiteSpatiotemporal x) := by
  intro huniv
  exact A.creatorNotFinite g hg (huniv g hgood)

theorem analogical_separates_creator_and_creature (A : AnalogicalPredicationSystem)
    {g c : A.Entity} (hg : A.isCreator g) (hc : A.isCreature c) : g ≠ c := by
  exact A.maiorDissimilitudoHolds g c hg hc

/-- Generic domain-indexed analogical bridge preserving *res* while stripping creaturely limits. -/
structure AnalogicalBridge where
  predicate : AnalogicalPredicate
  creator : CreatorDomain
  creature : CreatureDomain
  divineAttributionValid : Bool
  purifiedFromFinitude :
    divineAttributionValid = true →
    predicate.isProperlyPurified = true ∧ creator.isInfinite = true ∧ creator.isSimple = true

/-!
@provenance ccc_id=302 span=0..268 register=R1_ONTOLOGY
@provenance ccc_id=308 span=0..326 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..471 register=R1_ONTOLOGY
Creation, Primary vs. Secondary Causality, and Grace-Free-Will Cooperation
prepared for Phase 3 and Phase 4 cross-pillar integration.
-/

/-- Transcendent primary divine causality creating and sustaining beings (CCC 290, 302, 308). -/
structure PrimaryCausality where
  creator : CreatorDomain
  exNihilo : Bool
  sustainsInBeing : Bool
  movesWithoutViolatingFreedom : Bool
  deriving DecidableEq, Repr, BEq

/-- Genuine created secondary causality sustained by, not competing with, Primary Causality (CCC 308). -/
structure SecondaryCausality where
  createdAgent : CreatureDomain
  sustainedByPrimary : Bool
  genuineCreatedEfficacy : Bool
  autonomousWithinCreatedOrder : Bool
  deriving DecidableEq, Repr, BEq

/-- Cross-pillar cooperation between gratuitous grace and free human consent (CCC 1996, 2001..2002). -/
structure GraceFreeWillCooperation where
  grace : GraceGift
  freedom : HumanFreedom
  precedingDivineInitiative : Bool
  meritOrderEstablished : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff supernatural merit obtains genuinely from both gratuitous grace and free consent. -/
def GraceFreeWillCooperation.isAuthenticMerit (c : GraceFreeWillCooperation) : Bool :=
  c.precedingDivineInitiative &&
  c.grace.gratuitouslyGiven &&
  (c.grace.sanctifyingGrace || c.grace.actualGrace) &&
  c.freedom.isAuthenticExercise &&
  c.freedom.cooperatingWithGrace &&
  c.meritOrderEstablished

theorem authentic_merit_requires_grace_and_freedom (c : GraceFreeWillCooperation)
    (h : c.isAuthenticMerit = true) :
    c.grace.gratuitouslyGiven = true ∧ c.freedom.freeConsent = true := by
  simp only [GraceFreeWillCooperation.isAuthenticMerit, HumanFreedom.isAuthenticExercise,
    Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.2.1.2⟩

end FormalCCC.Kernel
