import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral

/-!
Additive Pillar 4 Christian Prayer Foundations (`FormalCCC.Kernel.Prayer`):
1. Trinitarian prayer mediation: addressed to the Father, through Christ the sole
   Mediator, in the Holy Spirit (`CCC 2558..2565, 2655, 2664..2673`).
2. Prayer forms and expressions: five classic forms and three traditional
   expressions typed strictly without vacuous propositions (`CCC 2697..2724`).
3. Filial petition order: Lord's Prayer ordering of God's glory and Kingdom prior
   to creaturely needs, compatible with providence (`CCC 2777..2865`).
4. Prayer combat and perseverance bridge: links `Pastoral.LiturgicalPrayerAnchor`
   to `Sacramental.RecipientDisposition.openToGrace` and grace cooperation, feeding
   Phase 4 `GlobalCoherence.lean` (`CCC 2725..2758`).
5. Heresy/counterfeit violation classifiers supporting counterfeit-satisfiable
   Pillar 4 mutants (anti-Trinitarian mediation, magical coercion, Pelagian
   self-sufficiency, fatalistic quietism, inverted petition priority, unforgiving
   petition).

Strictly additive: zero edits to `Core`, `Ontology`, `Sacramental`, `Deontic`,
`Pastoral`, `CreedExt`, `SacramentsExt`, or `MoralLawExt`.
-/

namespace FormalCCC.Kernel

open FormalCCC.Structure

/-!
### 1. Trinitarian Prayer Mediation (`CCC 2558..2565, 2655, 2664..2673`)
@provenance ccc_id=2558 span=0..494 register=R1_ONTOLOGY
@provenance ccc_id=2559 span=0..459 register=R1_ONTOLOGY
@provenance ccc_id=2560 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2561 span=0..416 register=R1_ONTOLOGY
@provenance ccc_id=2562 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=2563 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2564 span=0..255 register=R1_ONTOLOGY
@provenance ccc_id=2565 span=0..663 register=R1_ONTOLOGY
@provenance ccc_id=2655 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
-/

/-- Candidate addressee of Christian prayer distinguishing divine Persons from creatures. -/
inductive PrayerAddressTarget where
  | toFather
  | toSonAsGod
  | toHolySpiritAsGod
  | toCreatureAsMediator
  | toIdolOrSelf
  deriving DecidableEq, Repr, BEq

/-- Structural mode characterizing how prayer relates the believer to God. -/
inductive PrayerMediationMode where
  | throughChristInSpirit
  | byHumanEffortAlone
  | antiTrinitarianAddress
  | mechanicalMagicFormula
  deriving DecidableEq, Repr, BEq

/--
Trinitarian prayer mediation structure linking a `TrinitarianOntology` and
`GraceGift` to the covenantal movement: to the Father, through Christ the
unique Mediator, and in the Holy Spirit.
-/
structure PrayerMediation where
  trinity : TrinitarianOntology
  grace : GraceGift
  primaryTarget : PrayerAddressTarget
  addresseePerson : trinity.DivineHypostasis
  mediatingPerson : trinity.DivineHypostasis
  indwellingPerson : trinity.DivineHypostasis
  mediationMode : PrayerMediationMode
  addressedToFather : Bool
  throughChristOneMediator : Bool
  inHolySpirit : Bool
  covenantRelationNotTransaction : Bool
  requiresGraceInitiative : Bool
  distinctHypostaticRoles :
    addresseePerson ≠ mediatingPerson ∧
    mediatingPerson ≠ indwellingPerson ∧
    addresseePerson ≠ indwellingPerson

/-- True iff `pm` satisfies orthodox Trinitarian prayer mediation. -/
def PrayerMediation.isCanonical (pm : PrayerMediation) : Bool :=
  (pm.primaryTarget == .toFather) &&
  (pm.mediationMode == .throughChristInSpirit) &&
  pm.addressedToFather &&
  pm.throughChristOneMediator &&
  pm.inHolySpirit &&
  pm.covenantRelationNotTransaction &&
  pm.requiresGraceInitiative &&
  pm.grace.gratuitouslyGiven &&
  pm.grace.indwellingTrinity

/-- Canonical mediation preserves three really distinct hypostatic roles. -/
theorem prayerMediation_distinct_persons (pm : PrayerMediation) :
    pm.addresseePerson ≠ pm.mediatingPerson ∧
    pm.mediatingPerson ≠ pm.indwellingPerson ∧
    pm.addresseePerson ≠ pm.indwellingPerson :=
  pm.distinctHypostaticRoles

/-- Canonical prayer mediation rejects anti-Trinitarian target replacement. -/
theorem prayerMediation_rejects_nonTrinitarian {pm : PrayerMediation}
    (h : pm.isCanonical = true) :
    pm.primaryTarget ≠ .toCreatureAsMediator ∧
    pm.primaryTarget ≠ .toIdolOrSelf ∧
    pm.mediationMode ≠ .antiTrinitarianAddress := by
  simp only [PrayerMediation.isCanonical, Bool.and_eq_true] at h
  have ht : pm.primaryTarget = .toFather := by
    have hbeq := h.1.1.1.1.1.1.1.1
    cases hpt : pm.primaryTarget <;> rw [hpt] at hbeq <;> first | rfl | cases hbeq
  have hm : pm.mediationMode = .throughChristInSpirit := by
    have hbeq := h.1.1.1.1.1.1.1.2
    cases hmd : pm.mediationMode <;> rw [hmd] at hbeq <;> first | rfl | cases hbeq
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]; intro heq; cases heq
  · rw [ht]; intro heq; cases heq
  · rw [hm]; intro heq; cases heq

/-- Canonical prayer mediation rejects mechanical magic and Pelagian self-sufficiency. -/
theorem prayerMediation_rejects_magic_or_pelagian {pm : PrayerMediation}
    (h : pm.isCanonical = true) :
    pm.mediationMode ≠ .mechanicalMagicFormula ∧
    pm.mediationMode ≠ .byHumanEffortAlone ∧
    pm.covenantRelationNotTransaction = true := by
  simp only [PrayerMediation.isCanonical, Bool.and_eq_true] at h
  have hm : pm.mediationMode = .throughChristInSpirit := by
    have hbeq := h.1.1.1.1.1.1.1.2
    cases hmd : pm.mediationMode <;> rw [hmd] at hbeq <;> first | rfl | cases hbeq
  refine ⟨?_, ?_, h.1.1.1.2⟩
  · rw [hm]; intro heq; cases heq
  · rw [hm]; intro heq; cases heq

/-- Canonical prayer mediation always depends on gratuitous divine grace initiative. -/
theorem prayerMediation_requires_grace {pm : PrayerMediation}
    (h : pm.isCanonical = true) :
    pm.requiresGraceInitiative = true ∧
    pm.grace.gratuitouslyGiven = true ∧
    pm.grace.indwellingTrinity = true := by
  simp only [PrayerMediation.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-!
### 2. Prayer Forms & Expressions (`CCC 2697..2724`)
@provenance ccc_id=2697 span=0..538 register=R4_PASTORAL
@provenance ccc_id=2700 span=0..292 register=R4_PASTORAL
@provenance ccc_id=2704 span=0..329 register=R4_PASTORAL
@provenance ccc_id=2709 span=0..571 register=R4_PASTORAL
@provenance ccc_id=2714 span=0..233 register=R4_PASTORAL
@provenance ccc_id=2720 span=0..144 register=R4_PASTORAL
-/

/-- The five classical forms of Christian prayer. -/
inductive PrayerForm where
  | blessingAndAdoration
  | petition
  | intercession
  | thanksgiving
  | praise
  deriving DecidableEq, Repr, BEq

/-- The three major traditional expressions of prayer. -/
inductive PrayerExpression where
  | vocalPrayer
  | meditation
  | contemplativePrayer
  deriving DecidableEq, Repr, BEq

/-- Typed descriptor pairing a prayer form and expression with heart-rooted interiority. -/
structure PrayerTaxonomy where
  form : PrayerForm
  expression : PrayerExpression
  rootedInHeart : Bool
  unitedToChrist : Bool
  openToChurchTradition : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the prayer expression/form remains interior, christological, and ecclesial. -/
def PrayerTaxonomy.isCanonical (pt : PrayerTaxonomy) : Bool :=
  pt.rootedInHeart && pt.unitedToChrist && pt.openToChurchTradition

/-- Purely external repetition unrooted in the heart fails canonical prayer integrity. -/
theorem prayerTaxonomy_requires_heart (pt : PrayerTaxonomy)
    (h : pt.isCanonical = true) :
    pt.rootedInHeart = true := by
  simp only [PrayerTaxonomy.isCanonical, Bool.and_eq_true] at h
  exact h.1.1

/-!
### 3. Filial Petition Order & Providence (`CCC 2777..2865`)
@provenance ccc_id=2777 span=0..944 register=R1_ONTOLOGY
@provenance ccc_id=2778 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=2779 span=0..1010 register=R1_ONTOLOGY
@provenance ccc_id=2780 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=2796 span=0..420 register=R1_ONTOLOGY
@provenance ccc_id=2797 span=0..116 register=R1_ONTOLOGY
@provenance ccc_id=2809 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=2814 span=0..929 register=R3_DEONTIC
@provenance ccc_id=2816 span=0..773 register=R1_ONTOLOGY
@provenance ccc_id=2819 span=0..467 register=R3_DEONTIC
@provenance ccc_id=2820 span=0..415 register=R3_DEONTIC
@provenance ccc_id=2822 span=0..330 register=R3_DEONTIC
@provenance ccc_id=2823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2824 span=0..583 register=R3_DEONTIC
@provenance ccc_id=2825 span=0..1187 register=R3_DEONTIC
@provenance ccc_id=2826 span=0..211 register=R3_DEONTIC
@provenance ccc_id=2827 span=0..628 register=R3_DEONTIC
@provenance ccc_id=2831 span=0..432 register=R3_DEONTIC
@provenance ccc_id=2838 span=0..490 register=R3_DEONTIC
@provenance ccc_id=2840 span=0..493 register=R3_DEONTIC
@provenance ccc_id=2842 span=0..716 register=R3_DEONTIC
@provenance ccc_id=2846 span=0..645 register=R3_DEONTIC
@provenance ccc_id=2851 span=0..239 register=R1_ONTOLOGY
@provenance ccc_id=2853 span=0..673 register=R1_ONTOLOGY
@provenance ccc_id=2855 span=0..652 register=R1_ONTOLOGY
@provenance ccc_id=2856 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2857 span=0..328 register=R1_ONTOLOGY
@provenance ccc_id=2858 span=0..185 register=R1_ONTOLOGY
@provenance ccc_id=2859 span=0..191 register=R1_ONTOLOGY
@provenance ccc_id=2860 span=0..143 register=R3_DEONTIC
@provenance ccc_id=2861 span=0..439 register=R1_ONTOLOGY
@provenance ccc_id=2862 span=0..175 register=R3_DEONTIC
@provenance ccc_id=2863 span=0..233 register=R3_DEONTIC
@provenance ccc_id=2864 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=2865 span=0..86 register=R1_ONTOLOGY
-/

/-- The seven ordered petitions of the Lord's Prayer. -/
inductive LordsPrayerPetition where
  | hallowedBeThyName
  | thyKingdomCome
  | thyWillBeDone
  | giveUsDailyBread
  | forgiveUsAsWeForgive
  | leadNotIntoTemptation
  | deliverUsFromEvil
  deriving DecidableEq, Repr, BEq

/-- Twofold structural division of the seven petitions. -/
inductive PetitionClass where
  | gloryAndWillOfGod
  | humanNeedAndSalvation
  deriving DecidableEq, Repr, BEq

/-- Canonical class assignment separating the first three from the last four petitions. -/
def LordsPrayerPetition.petitionClass : LordsPrayerPetition → PetitionClass
  | .hallowedBeThyName | .thyKingdomCome | .thyWillBeDone => .gloryAndWillOfGod
  | .giveUsDailyBread | .forgiveUsAsWeForgive
  | .leadNotIntoTemptation | .deliverUsFromEvil => .humanNeedAndSalvation

/-- Canonical numerical order (`0..6`) of the seven petitions. -/
def LordsPrayerPetition.rank : LordsPrayerPetition → Nat
  | .hallowedBeThyName => 0
  | .thyKingdomCome => 1
  | .thyWillBeDone => 2
  | .giveUsDailyBread => 3
  | .forgiveUsAsWeForgive => 4
  | .leadNotIntoTemptation => 5
  | .deliverUsFromEvil => 6

/-- Every divine-glory petition strictly precedes every creaturely-need petition. -/
theorem lordsPrayer_glory_precedes_need (g c : LordsPrayerPetition)
    (hg : g.petitionClass = .gloryAndWillOfGod)
    (hc : c.petitionClass = .humanNeedAndSalvation) :
    g.rank < c.rank := by
  cases g <;> cases c <;> simp [LordsPrayerPetition.petitionClass] at hg hc <;>
    simp [LordsPrayerPetition.rank]

/-- Violation modes undermining the canonical order of filial petition. -/
inductive PetitionOrderingViolation where
  | invertedPriority
  | magicalCoercionOfGod
  | fatalisticRejectionOfPetition
  | refusalToForgiveOthers
  | denialOfEschatologicalEnd
  deriving DecidableEq, Repr, BEq

/--
Structure encoding the filial ordering of the Lord's Prayer, compatibility
with divine primary causality and providence, and the forgiveness condition.
-/
structure FilialPetitionOrder where
  creator : CreatorDomain
  primaryCausality : PrimaryCausality
  petitionClassOf : LordsPrayerPetition → PetitionClass
  gloryPetitionsOrderedFirst : Bool
  compatibleWithProvidence : Bool
  respectsForgivenessCondition : Bool
  eschatologicalOrientation : Bool
  finalDoxologyAssertsGodsKingdom : Bool
  rejectsMagicalCoercion : Bool
  rejectsFatalisticQuietism : Bool

/-- True iff `fp` preserves filial ordering, providence compatibility, and doxology. -/
def FilialPetitionOrder.isCanonical (fp : FilialPetitionOrder) : Bool :=
  fp.gloryPetitionsOrderedFirst &&
  fp.compatibleWithProvidence &&
  fp.respectsForgivenessCondition &&
  fp.eschatologicalOrientation &&
  fp.finalDoxologyAssertsGodsKingdom &&
  fp.rejectsMagicalCoercion &&
  fp.rejectsFatalisticQuietism &&
  fp.primaryCausality.movesWithoutViolatingFreedom

/-- Boolean test detecting whether a `FilialPetitionOrder` commits a given violation. -/
def FilialPetitionOrder.hasViolation (fp : FilialPetitionOrder) :
    PetitionOrderingViolation → Bool
  | .invertedPriority => !fp.gloryPetitionsOrderedFirst
  | .magicalCoercionOfGod => !fp.rejectsMagicalCoercion
  | .fatalisticRejectionOfPetition => !fp.rejectsFatalisticQuietism
  | .refusalToForgiveOthers => !fp.respectsForgivenessCondition
  | .denialOfEschatologicalEnd => !fp.eschatologicalOrientation

/-- A canonical `FilialPetitionOrder` commits none of the five ordering violations. -/
theorem filialPetitionOrder_no_violations {fp : FilialPetitionOrder}
    (h : fp.isCanonical = true) (v : PetitionOrderingViolation) :
    fp.hasViolation v = false := by
  simp only [FilialPetitionOrder.isCanonical, Bool.and_eq_true] at h
  cases v <;> simp [FilialPetitionOrder.hasViolation,
    h.1.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.2, h.1.2]

/-- Canonical petition order respects primary causality without forcing human freedom. -/
theorem filialPetitionOrder_providence_compatible {fp : FilialPetitionOrder}
    (h : fp.isCanonical = true) :
    fp.compatibleWithProvidence = true ∧
    fp.primaryCausality.movesWithoutViolatingFreedom = true := by
  simp only [FilialPetitionOrder.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.2, h.2⟩

/-!
### 4. Prayer Combat & Perseverance Bridge (`CCC 2725..2758`)
@provenance ccc_id=2725 span=0..660 register=R3_DEONTIC
@provenance ccc_id=2727 span=0..794 register=R3_DEONTIC
@provenance ccc_id=2728 span=0..569 register=R3_DEONTIC
@provenance ccc_id=2729 span=0..642 register=R3_DEONTIC
@provenance ccc_id=2730 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2732 span=0..607 register=R3_DEONTIC
@provenance ccc_id=2733 span=0..473 register=R3_DEONTIC
@provenance ccc_id=2736 span=0..331 register=R3_DEONTIC
@provenance ccc_id=2737 span=0..753 register=R3_DEONTIC
@provenance ccc_id=2742 span=0..676 register=R3_DEONTIC
@provenance ccc_id=2743 span=0..343 register=R3_DEONTIC
@provenance ccc_id=2744 span=0..514 register=R3_DEONTIC
@provenance ccc_id=2745 span=0..631 register=R3_DEONTIC
@provenance ccc_id=2752 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2753 span=0..283 register=R3_DEONTIC
@provenance ccc_id=2754 span=0..143 register=R3_DEONTIC
@provenance ccc_id=2755 span=0..156 register=R3_DEONTIC
@provenance ccc_id=2757 span=0..137 register=R3_DEONTIC
-/

/-- Canonical spiritual obstacles and failure modes confronted in the battle of prayer. -/
inductive PrayerCombatFailure where
  | distractionUnchecked
  | drynessDespair
  | acediaSloth
  | presumptionSelfSufficiency
  | distrustOfFatherlyProvidence
  | unforgivingResentment
  deriving DecidableEq, Repr, BEq

/--
Bridges `Pastoral.LiturgicalPrayerAnchor` directly to
`Sacramental.RecipientDisposition` (`openToGrace`) and
`Core.GraceFreeWillCooperation`, grounding perseverance in the battle of prayer
and feeding Phase 4 `GlobalCoherence.lean`.
-/
structure PrayerPerseverance where
  liturgicalAnchor : LiturgicalPrayerAnchor
  disposition : RecipientDisposition
  cooperation : GraceFreeWillCooperation
  humilityPreserved : Bool
  filialTrustPreserved : Bool
  vigilanceAgainstDistraction : Bool
  perseveresThroughDryness : Bool
  resistsAcedia : Bool
  unitedWithHourOfJesus : Bool
  forgivesOffenders : Bool

/-- True iff perseverance links open receptive grace disposition to faithful prayer combat. -/
def PrayerPerseverance.isCanonical (pp : PrayerPerseverance) : Bool :=
  pp.liturgicalAnchor.disposesToOpenReception &&
  pp.disposition.openToGrace &&
  pp.disposition.freeOfMoralObstacle &&
  pp.cooperation.precedingDivineInitiative &&
  pp.cooperation.freedom.cooperatingWithGrace &&
  pp.humilityPreserved &&
  pp.filialTrustPreserved &&
  pp.vigilanceAgainstDistraction &&
  pp.perseveresThroughDryness &&
  pp.resistsAcedia &&
  pp.unitedWithHourOfJesus &&
  pp.forgivesOffenders

/-- Boolean test detecting whether a `PrayerPerseverance` profile exhibits a combat failure. -/
def PrayerPerseverance.hasCombatFailure (pp : PrayerPerseverance) :
    PrayerCombatFailure → Bool
  | .distractionUnchecked => !pp.vigilanceAgainstDistraction
  | .drynessDespair => !pp.perseveresThroughDryness
  | .acediaSloth => !pp.resistsAcedia
  | .presumptionSelfSufficiency => !pp.humilityPreserved
  | .distrustOfFatherlyProvidence => !pp.filialTrustPreserved
  | .unforgivingResentment => !pp.forgivesOffenders

/-- Canonical prayer perseverance directly implies `RecipientDisposition.openToGrace`. -/
theorem prayerPerseverance_entails_openToGrace {pp : PrayerPerseverance}
    (h : pp.isCanonical = true) :
    pp.disposition.openToGrace = true ∧
    pp.disposition.freeOfMoralObstacle = true := by
  simp only [PrayerPerseverance.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2⟩

/-- Canonical prayer perseverance preserves its verified `PastoralAnchor` paragraph bounds. -/
theorem prayerPerseverance_preserves_pastoral_anchor (pp : PrayerPerseverance) :
    1 ≤ pp.liturgicalAnchor.anchor.node.cccId ∧
    pp.liturgicalAnchor.anchor.node.cccId ≤ 2865 ∧
    pp.liturgicalAnchor.anchor.node.primaryRegister = LogicalRegister.R4_PASTORAL := by
  exact ⟨(pp.liturgicalAnchor.anchor.cccId_in_bounds).1,
         (pp.liturgicalAnchor.anchor.cccId_in_bounds).2,
         pp.liturgicalAnchor.anchor.isPastoral⟩

/-- Canonical prayer perseverance requires preceding divine grace initiative and cooperation. -/
theorem prayerPerseverance_requires_grace_initiative {pp : PrayerPerseverance}
    (h : pp.isCanonical = true) :
    pp.cooperation.precedingDivineInitiative = true ∧
    pp.cooperation.freedom.cooperatingWithGrace = true := by
  simp only [PrayerPerseverance.isCanonical, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩

/-- Canonical prayer perseverance eliminates all six spiritual combat failure modes. -/
theorem prayerPerseverance_blocks_combat_failure {pp : PrayerPerseverance}
    (h : pp.isCanonical = true) (f : PrayerCombatFailure) :
    pp.hasCombatFailure f = false := by
  simp only [PrayerPerseverance.isCanonical, Bool.and_eq_true] at h
  cases f <;> simp [PrayerPerseverance.hasCombatFailure,
    h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.2]

/-! ### 5. Cross-Pillar Prayer Heresy Classifier (Mutant Helpers) -/

/-- Counterfeit prayer distortions targeted by Pillar 4 refutation mutants. -/
inductive PrayerHeresyMode where
  | magicalManipulation
  | antiTrinitarianMediation
  | pelagianSelfSufficiency
  | fatalisticQuietism
  | invertedPetitionPriority
  | unforgivingPetition
  deriving DecidableEq, Repr, BEq

/-- Deterministic detector classifying whether a prayer triple exhibits a heresy distortion. -/
def evaluatePrayerHeresy (pm : PrayerMediation) (fp : FilialPetitionOrder)
    (pp : PrayerPerseverance) : Option PrayerHeresyMode :=
  if pm.mediationMode == .mechanicalMagicFormula || !fp.rejectsMagicalCoercion then
    some .magicalManipulation
  else if pm.mediationMode == .antiTrinitarianAddress ||
          pm.primaryTarget == .toCreatureAsMediator ||
          pm.primaryTarget == .toIdolOrSelf ||
          !pm.throughChristOneMediator ||
          !pm.inHolySpirit then
    some .antiTrinitarianMediation
  else if pm.mediationMode == .byHumanEffortAlone ||
          !pm.requiresGraceInitiative ||
          !pp.humilityPreserved ||
          !pp.cooperation.precedingDivineInitiative then
    some .pelagianSelfSufficiency
  else if !fp.rejectsFatalisticQuietism then
    some .fatalisticQuietism
  else if !fp.gloryPetitionsOrderedFirst then
    some .invertedPetitionPriority
  else if !fp.respectsForgivenessCondition || !pp.forgivesOffenders then
    some .unforgivingPetition
  else
    none

/-- Every canonical `(PrayerMediation, FilialPetitionOrder, PrayerPerseverance)` triple has zero heresy modes. -/
theorem canonical_prayer_has_no_heresy {pm : PrayerMediation}
    {fp : FilialPetitionOrder} {pp : PrayerPerseverance}
    (hpm : pm.isCanonical = true)
    (hfp : fp.isCanonical = true)
    (hpp : pp.isCanonical = true) :
    evaluatePrayerHeresy pm fp pp = none := by
  simp only [PrayerMediation.isCanonical, Bool.and_eq_true] at hpm
  simp only [FilialPetitionOrder.isCanonical, Bool.and_eq_true] at hfp
  simp only [PrayerPerseverance.isCanonical, Bool.and_eq_true] at hpp
  have ht : pm.primaryTarget = .toFather := by
    have hbeq := hpm.1.1.1.1.1.1.1.1
    cases hpt : pm.primaryTarget <;> rw [hpt] at hbeq <;> first | rfl | cases hbeq
  have hm : pm.mediationMode = .throughChristInSpirit := by
    have hbeq := hpm.1.1.1.1.1.1.1.2
    cases hmd : pm.mediationMode <;> rw [hmd] at hbeq <;> first | rfl | cases hbeq
  rw [evaluatePrayerHeresy, ht, hm]
  simp [hpm.1.1.1.1.1.2, hpm.1.1.1.1.2, hpm.1.1.2,
    hfp.1.1.1.1.1.1.1, hfp.1.1.1.1.1.2, hfp.1.1.2, hfp.1.2,
    hpp.1.1.1.1.1.1.1.1.2, hpp.1.1.1.1.1.1.2, hpp.2]
  decide

end FormalCCC.Kernel
