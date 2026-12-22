import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic

/-!
Additive Pillar 3 Moral Theology & Social Doctrine Foundations (`FormalCCC.Kernel.MoralLawExt`):
1. Beatitude teleology: ultimate end in divine vision vs. finite goods (`CCC 1716..1729`).
2. Virtue habits: cardinal vs. theological orders and infused vs. acquired origins (`CCC 1803..1845`).
3. Sin gravity: three-condition mortal classification, venial distinction, anti-laxism/rigorism (`CCC 1849..1876`).
4. Law hierarchy: eternal, natural, Old, and New Law ordering and human law limit (`CCC 1949..1986`).
5. Justification order: unmerited initiating grace, cooperation, and merit (`CCC 1987..2029`).
6. Moral precept polarity: negative universals vs. affirmative precepts (`CCC 1753..1761, 1786..1799, 2052..2080`).
7. Social justice principles: common good, subsidiarity, solidarity, property, defense, just wage (`CCC 1877..1948, 2263, 2267, 2402..2406, 2436`).

Strictly additive: zero edits to `Core`, `Ontology`, `Sacramental`, `Deontic`, `Pastoral`, `CreedExt`, or `SacramentsExt`.
-/

namespace FormalCCC.Kernel

/-!
### 1. Beatitude Teleology (`CCC 1716..1729`)
@provenance ccc_id=1716 span=0..974 register=R4_PASTORAL
@provenance ccc_id=1717 span=0..508 register=R4_PASTORAL
@provenance ccc_id=1718 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=1719 span=0..299 register=R1_ONTOLOGY
@provenance ccc_id=1720 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1721 span=0..254 register=R1_ONTOLOGY
@provenance ccc_id=1722 span=0..618 register=R1_ONTOLOGY
@provenance ccc_id=1723 span=0..946 register=R3_DEONTIC
@provenance ccc_id=1724 span=0..314 register=R3_DEONTIC
@provenance ccc_id=1725 span=0..189 register=R1_ONTOLOGY
@provenance ccc_id=1726 span=0..166 register=R1_ONTOLOGY
@provenance ccc_id=1727 span=0..115 register=R1_ONTOLOGY
@provenance ccc_id=1728 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1729 span=0..118 register=R3_DEONTIC
-/

/-- Candidate final ends contrasted in Catholic beatitude teleology. -/
inductive BeatitudeEndKind where
  | beatificVisionGod
  | finiteCreatedGood
  | falseIdolWealthPower
  deriving DecidableEq, Repr, BEq

/-- Teleological structure grounding human happiness strictly in God's beatific vision. -/
structure BeatitudeTeleology where
  creator : CreatorDomain
  ultimateEndKind : BeatitudeEndKind
  End : Type
  godUltimateEnd : End
  createdGoodEnd : End
  distinctEnds : godUltimateEnd ≠ createdGoodEnd
  satisfiesInfiniteDesire : End → Prop
  godAloneSatisfies : ∀ e, satisfiesInfiniteDesire e ↔ e = godUltimateEnd
  orderedToCharity : Bool
  transcendsEarthlyProsperity : Bool
  giftOfGraceNotSelfAchieved : Bool

/-- Canonical check for `BeatitudeTeleology`. -/
def BeatitudeTeleology.isCanonical (b : BeatitudeTeleology) : Bool :=
  (b.ultimateEndKind == .beatificVisionGod) &&
  b.orderedToCharity &&
  b.transcendsEarthlyProsperity &&
  b.giftOfGraceNotSelfAchieved

/-- Only the divine ultimate end fulfills infinite human longing. -/
theorem beatitude_god_alone_satisfies (b : BeatitudeTeleology) (e : b.End) :
    b.satisfiesInfiniteDesire e ↔ e = b.godUltimateEnd :=
  b.godAloneSatisfies e

/-- No finite created good can satisfy the infinite desire ordered to God. -/
theorem beatitude_blocks_secular_reduction (b : BeatitudeTeleology) :
    ¬ b.satisfiesInfiniteDesire b.createdGoodEnd := by
  intro hsat
  have heq : b.createdGoodEnd = b.godUltimateEnd := (b.godAloneSatisfies b.createdGoodEnd).mp hsat
  exact b.distinctEnds heq.symm

/-!
### 2. Virtue Habits (`CCC 1803..1845`)
@provenance ccc_id=1803 span=0..553 register=R3_DEONTIC
@provenance ccc_id=1804 span=0..506 register=R3_DEONTIC
@provenance ccc_id=1805 span=0..369 register=R3_DEONTIC
@provenance ccc_id=1806 span=0..830 register=R3_DEONTIC
@provenance ccc_id=1807 span=0..712 register=R3_DEONTIC
@provenance ccc_id=1808 span=0..522 register=R3_DEONTIC
@provenance ccc_id=1809 span=0..1082 register=R3_DEONTIC
@provenance ccc_id=1810 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1811 span=0..346 register=R4_PASTORAL
@provenance ccc_id=1812 span=0..320 register=R1_ONTOLOGY
@provenance ccc_id=1813 span=0..472 register=R3_DEONTIC
@provenance ccc_id=1814 span=0..378 register=R1_ONTOLOGY
@provenance ccc_id=1817 span=0..497 register=R3_DEONTIC
@provenance ccc_id=1822 span=0..140 register=R3_DEONTIC
@provenance ccc_id=1829 span=0..370 register=R3_DEONTIC
@provenance ccc_id=1833 span=0..53 register=R3_DEONTIC
@provenance ccc_id=1834 span=0..272 register=R3_DEONTIC
@provenance ccc_id=1835 span=0..135 register=R3_DEONTIC
@provenance ccc_id=1836 span=0..82 register=R3_DEONTIC
@provenance ccc_id=1837 span=0..84 register=R3_DEONTIC
@provenance ccc_id=1838 span=0..116 register=R3_DEONTIC
@provenance ccc_id=1840 span=0..217 register=R1_ONTOLOGY
@provenance ccc_id=1841 span=0..119 register=R3_DEONTIC
@provenance ccc_id=1842 span=0..116 register=R1_ONTOLOGY
@provenance ccc_id=1843 span=0..100 register=R3_DEONTIC
@provenance ccc_id=1844 span=0..184 register=R3_DEONTIC
-/

/-- Four cardinal human virtues governing moral practice. -/
inductive CardinalVirtueKind where
  | prudence
  | justice
  | fortitude
  | temperance
  deriving DecidableEq, Repr, BEq

/-- Three theological virtues infused for direct union with God. -/
inductive TheologicalVirtueKind where
  | faith
  | hope
  | charity
  deriving DecidableEq, Repr, BEq

/-- Source differentiating acquired human habits from divinely infused virtues. -/
inductive VirtueOriginKind where
  | acquiredByHumanEffort
  | infusedByGod
  deriving DecidableEq, Repr, BEq

/-- Minimal two-element carrier witnessing distinct cardinal and theological virtue exemplars. -/
inductive SampleVirtueKind where
  | prudence
  | charity
  deriving DecidableEq, Repr, BEq

/-- Virtue-habit structure distinguishing acquired cardinal and infused theological orders. -/
structure VirtueHabit where
  Virtue : Type
  cardinalExemplar : Virtue
  theologicalExemplar : Virtue
  distinctVirtueOrders : cardinalExemplar ≠ theologicalExemplar
  originOf : Virtue → VirtueOriginKind
  originCardinal : originOf cardinalExemplar = .acquiredByHumanEffort
  originTheological : originOf theologicalExemplar = .infusedByGod
  isFirmHabitualDisposition : Bool
  prudenceGovernsOtherCardinals : Bool
  charityIsFormOfVirtues : Bool
  rootedInSupernaturalLife : SupernaturalLife

/-- Canonical check for `VirtueHabit`. -/
def VirtueHabit.isCanonical (v : VirtueHabit) : Bool :=
  v.isFirmHabitualDisposition &&
  v.prudenceGovernsOtherCardinals &&
  v.charityIsFormOfVirtues &&
  v.rootedInSupernaturalLife.isActive

/-- Cardinal and theological exemplars remain strictly distinct by both identity and origin. -/
theorem virtue_cardinal_vs_theological_distinct (v : VirtueHabit) :
    v.cardinalExemplar ≠ v.theologicalExemplar ∧
    v.originOf v.cardinalExemplar ≠ v.originOf v.theologicalExemplar := by
  refine ⟨v.distinctVirtueOrders, ?_⟩
  rw [v.originCardinal, v.originTheological]
  intro h
  cases h

/-- Infused theological virtues cannot be reduced to purely self-acquired human habits. -/
theorem virtue_blocks_pelagian_infused_acquisition (v : VirtueHabit) :
    v.originOf v.theologicalExemplar ≠ .acquiredByHumanEffort := by
  rw [v.originTheological]
  intro h
  cases h

/-!
### 3. Sin Gravity (`CCC 1849..1876`)
@provenance ccc_id=1849 span=0..309 register=R3_DEONTIC
@provenance ccc_id=1850 span=0..503 register=R3_DEONTIC
@provenance ccc_id=1852 span=0..484 register=R3_DEONTIC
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
@provenance ccc_id=1871 span=0..215 register=R3_DEONTIC
@provenance ccc_id=1874 span=0..285 register=R3_DEONTIC
@provenance ccc_id=1875 span=0..103 register=R3_DEONTIC
-/

/-- Moral gravity tiers separating mortal sin, venial sin, and non-sinful acts. -/
inductive SinGravityKind where
  | mortal
  | venial
  | none
  deriving DecidableEq, Repr, BEq

/-- Input flags governing sin-gravity classification. -/
structure SinEvaluationInput where
  graveMatter : Bool
  fullKnowledge : Bool
  deliberateConsent : Bool
  isMoralDefect : Bool
  destroysCharity : Bool
  deriving DecidableEq, Repr, BEq

/-- Three-condition classifier distinguishing mortal sin, venial sin, and absence of sin. -/
def classifySinGravity (s : SinEvaluationInput) : SinGravityKind :=
  if s.graveMatter && s.fullKnowledge && s.deliberateConsent then .mortal
  else if s.isMoralDefect then .venial
  else .none

/-- An act counts as mortal sin iff grave matter, full knowledge, and deliberate consent coincide. -/
theorem mortal_iff_three_conditions (s : SinEvaluationInput) :
    classifySinGravity s = .mortal ↔
      s.graveMatter = true ∧ s.fullKnowledge = true ∧ s.deliberateConsent = true := by
  unfold classifySinGravity
  by_cases h : s.graveMatter && s.fullKnowledge && s.deliberateConsent
  · simp only [h, ite_true, true_iff]
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · simp only [h]
    constructor
    · intro hbad
      cases hd : s.isMoralDefect <;> simp [hd] at hbad
    · rintro ⟨hg, hk, hc⟩
      have htrue : (s.graveMatter && s.fullKnowledge && s.deliberateConsent) = true := by
        simp [hg, hk, hc]
      simp [htrue] at h

/-- Lacking any one of the three mortal-sin conditions prevents mortal classification. -/
theorem missing_any_condition_not_mortal (s : SinEvaluationInput)
    (hmiss : s.graveMatter = false ∨ s.fullKnowledge = false ∨ s.deliberateConsent = false) :
    classifySinGravity s ≠ .mortal := by
  intro hm
  have hcond := (mortal_iff_three_conditions s).mp hm
  rcases hmiss with h1 | h2 | h3
  · rw [h1] at hcond; exact Bool.false_ne_true hcond.1
  · rw [h2] at hcond; exact Bool.false_ne_true hcond.2.1
  · rw [h3] at hcond; exact Bool.false_ne_true hcond.2.2

/-- Structural specification separating mortal loss of grace from venial wounding of charity. -/
structure SinGravity where
  Act : Type
  mortalSample : Act
  venialSample : Act
  distinctGravities : mortalSample ≠ venialSample
  gravityOf : Act → SinGravityKind
  mortalCheck : gravityOf mortalSample = .mortal
  venialCheck : gravityOf venialSample = .venial
  mortalDestroysSanctifyingGrace : Bool
  venialWoundsNotDestroysCharity : Bool
  mortalRequiresPenanceForOrdinaryRestoration : Bool
  noSinBeyondGodsMercyIfRepented : Bool
  kernelEval : Act → MoralAct

/-- Canonical check for `SinGravity`. -/
def SinGravity.isCanonical (sg : SinGravity) : Bool :=
  sg.mortalDestroysSanctifyingGrace &&
  sg.venialWoundsNotDestroysCharity &&
  sg.mortalRequiresPenanceForOrdinaryRestoration &&
  sg.noSinBeyondGodsMercyIfRepented

/-- Rejects both laxism (collapsing mortal to venial) and rigorism (treating venial as grace-destroying). -/
theorem sinGravity_blocks_laxism_and_rigorism (sg : SinGravity)
    (hcanon : sg.isCanonical = true) :
    sg.gravityOf sg.mortalSample ≠ .venial ∧
    sg.mortalDestroysSanctifyingGrace = true ∧
    sg.venialWoundsNotDestroysCharity = true ∧
    sg.noSinBeyondGodsMercyIfRepented = true := by
  simp only [SinGravity.isCanonical, Bool.and_eq_true] at hcanon
  refine ⟨?_, hcanon.1.1.1, hcanon.1.1.2, hcanon.2⟩
  rw [sg.mortalCheck]
  intro h
  cases h

/-!
### 4. Law Hierarchy (`CCC 1949..1986`)
@provenance ccc_id=1949 span=0..309 register=R1_ONTOLOGY
@provenance ccc_id=1950 span=0..357 register=R3_DEONTIC
@provenance ccc_id=1951 span=0..802 register=R1_ONTOLOGY
@provenance ccc_id=1952 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1954 span=0..639 register=R1_ONTOLOGY
@provenance ccc_id=1955 span=0..1079 register=R1_ONTOLOGY
@provenance ccc_id=1956 span=0..589 register=R3_DEONTIC
@provenance ccc_id=1958 span=0..524 register=R1_ONTOLOGY
@provenance ccc_id=1959 span=0..443 register=R3_DEONTIC
@provenance ccc_id=1960 span=0..398 register=R3_DEONTIC
@provenance ccc_id=1961 span=0..283 register=R1_ONTOLOGY
@provenance ccc_id=1962 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1963 span=0..667 register=R1_ONTOLOGY
@provenance ccc_id=1964 span=0..1091 register=R4_PASTORAL
@provenance ccc_id=1965 span=0..474 register=R1_ONTOLOGY
@provenance ccc_id=1966 span=0..529 register=R1_ONTOLOGY
@provenance ccc_id=1970 span=0..381 register=R3_DEONTIC
@provenance ccc_id=1971 span=0..745 register=R3_DEONTIC
@provenance ccc_id=1972 span=0..635 register=R1_ONTOLOGY
@provenance ccc_id=1975 span=0..167 register=R3_DEONTIC
@provenance ccc_id=1976 span=0..148 register=R3_DEONTIC
@provenance ccc_id=1978 span=0..209 register=R1_ONTOLOGY
@provenance ccc_id=1980 span=0..110 register=R3_DEONTIC
@provenance ccc_id=1983 span=0..215 register=R1_ONTOLOGY
@provenance ccc_id=1984 span=0..214 register=R3_DEONTIC
@provenance ccc_id=1985 span=0..63 register=R1_ONTOLOGY
-/

/-- Four foundational strata in the moral law hierarchy. -/
inductive MoralLawLevel where
  | eternalLaw
  | naturalLaw
  | oldLaw
  | newLaw
  deriving DecidableEq, Repr, BEq

/-- Ordering relation: eternal > new > natural > old. -/
def MoralLawLevel.isHigherOrEqual : MoralLawLevel → MoralLawLevel → Bool
  | .eternalLaw, _ => true
  | .newLaw, .eternalLaw => false
  | .newLaw, _ => true
  | .naturalLaw, .naturalLaw => true
  | .naturalLaw, .oldLaw => true
  | .naturalLaw, _ => false
  | .oldLaw, .oldLaw => true
  | .oldLaw, _ => false

/-- Hierarchical moral law model linking eternal, natural, Old, New, and human positive law. -/
structure LawHierarchy where
  Law : Type
  eternalLaw : Law
  naturalLaw : Law
  oldLaw : Law
  newLaw : Law
  eternalNeNatural : eternalLaw ≠ naturalLaw
  naturalNeOld : naturalLaw ≠ oldLaw
  oldNeNew : oldLaw ≠ newLaw
  eternalNeOld : eternalLaw ≠ oldLaw
  eternalNeNew : eternalLaw ≠ newLaw
  naturalNeNew : naturalLaw ≠ newLaw
  naturalParticipatesInEternal : Bool
  naturalUniversalImmutable : Bool
  newLawFulfilsOldLaw : Bool
  newLawIsLawOfGraceAndCharity : Bool
  humanLawBindingIffConsistentWithNatural : Bool

/-- Canonical check for `LawHierarchy`. -/
def LawHierarchy.isCanonical (lh : LawHierarchy) : Bool :=
  lh.naturalParticipatesInEternal &&
  lh.naturalUniversalImmutable &&
  lh.newLawFulfilsOldLaw &&
  lh.newLawIsLawOfGraceAndCharity &&
  lh.humanLawBindingIffConsistentWithNatural

/-- All four strata of the moral law remain pairwise distinct. -/
theorem lawHierarchy_distinct_levels (lh : LawHierarchy) :
    lh.eternalLaw ≠ lh.naturalLaw ∧
    lh.naturalLaw ≠ lh.oldLaw ∧
    lh.oldLaw ≠ lh.newLaw ∧
    lh.eternalLaw ≠ lh.oldLaw ∧
    lh.eternalLaw ≠ lh.newLaw ∧
    lh.naturalLaw ≠ lh.newLaw :=
  ⟨lh.eternalNeNatural, lh.naturalNeOld, lh.oldNeNew,
   lh.eternalNeOld, lh.eternalNeNew, lh.naturalNeNew⟩

/-- A human statute violating natural law carries no binding moral obligation. -/
theorem unjust_human_law_not_morally_binding (lh : LawHierarchy)
    (hcanon : lh.isCanonical = true)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      lh.humanLawBindingIffConsistentWithNatural = true → consistentWithNatural = true)
    (hunjust : consistentWithNatural = false) :
    morallyBinding = false := by
  cases hm : morallyBinding with
  | false => rfl
  | true =>
    have hcons : consistentWithNatural = true := by
      apply hlink hm
      simp only [LawHierarchy.isCanonical, Bool.and_eq_true] at hcanon
      exact hcanon.2
    rw [hunjust] at hcons
    contradiction

/-!
### 5. Justification Order (`CCC 1987..2029`)
@provenance ccc_id=1987 span=0..560 register=R1_ONTOLOGY
@provenance ccc_id=1989 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=1990 span=0..259 register=R1_ONTOLOGY
@provenance ccc_id=1991 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=1992 span=0..1132 register=R1_ONTOLOGY
@provenance ccc_id=1996 span=0..226 register=R1_ONTOLOGY
@provenance ccc_id=1997 span=0..360 register=R1_ONTOLOGY
@provenance ccc_id=1998 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=1999 span=0..449 register=R1_ONTOLOGY
@provenance ccc_id=2000 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=2001 span=0..800 register=R1_ONTOLOGY
@provenance ccc_id=2002 span=0..704 register=R1_ONTOLOGY
@provenance ccc_id=2006 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=2007 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2008 span=0..528 register=R1_ONTOLOGY
@provenance ccc_id=2009 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=2010 span=0..583 register=R1_ONTOLOGY
@provenance ccc_id=2011 span=0..731 register=R1_ONTOLOGY
@provenance ccc_id=2017 span=0..186 register=R1_ONTOLOGY
@provenance ccc_id=2018 span=0..162 register=R1_ONTOLOGY
@provenance ccc_id=2019 span=0..95 register=R1_ONTOLOGY
@provenance ccc_id=2020 span=0..287 register=R1_ONTOLOGY
@provenance ccc_id=2021 span=0..147 register=R1_ONTOLOGY
@provenance ccc_id=2025 span=0..237 register=R1_ONTOLOGY
@provenance ccc_id=2026 span=0..202 register=R1_ONTOLOGY
@provenance ccc_id=2027 span=0..223 register=R1_ONTOLOGY
-/

/-- Two-element state carrier separating unjustified and justified conditions. -/
inductive JustificationStateKind where
  | unjustified
  | justified
  deriving DecidableEq, Repr, BEq

/-- Order of justification, grace primacy, human cooperation, and derived merit. -/
structure JustificationOrder where
  State : Type
  unjustifiedState : State
  justifiedState : State
  distinctStates : unjustifiedState ≠ justifiedState
  cooperation : GraceFreeWillCooperation
  life : SupernaturalLife
  firstGraceStrictlyUnmerited : Bool
  precedingGraceInitiatesConversion : Bool
  justificationRemitsSinAndSanctifies : Bool
  meritPossibleOnlyWithinGrace : Bool
  noStrictClaimOverGod : Bool
  freedomCooperatesWithoutPelagianSelfSalvation : Bool

/-- Canonical check for `JustificationOrder`. -/
def JustificationOrder.isCanonical (j : JustificationOrder) : Bool :=
  j.cooperation.isAuthenticMerit &&
  j.life.isActive &&
  j.firstGraceStrictlyUnmerited &&
  j.precedingGraceInitiatesConversion &&
  j.justificationRemitsSinAndSanctifies &&
  j.meritPossibleOnlyWithinGrace &&
  j.noStrictClaimOverGod &&
  j.freedomCooperatesWithoutPelagianSelfSalvation

/-- Excludes both self-salvation (Pelagianism) and unassisted initiation (Semi-Pelagianism). -/
theorem justification_blocks_pelagianism_and_semipelagianism (j : JustificationOrder)
    (hcanon : j.isCanonical = true) :
    j.firstGraceStrictlyUnmerited = true ∧
    j.precedingGraceInitiatesConversion = true ∧
    j.noStrictClaimOverGod = true ∧
    j.freedomCooperatesWithoutPelagianSelfSalvation = true := by
  simp only [JustificationOrder.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.1.1.1.1.2, hcanon.1.1.1.1.2, hcanon.1.2, hcanon.2⟩

/-- Authentic merit presupposes both gratuitous preceding grace and free human consent. -/
theorem merit_requires_preceding_grace_and_free_consent (j : JustificationOrder)
    (hcanon : j.isCanonical = true) :
    j.cooperation.precedingDivineInitiative = true ∧
    j.cooperation.grace.gratuitouslyGiven = true ∧
    j.cooperation.freedom.freeConsent = true := by
  simp only [JustificationOrder.isCanonical, Bool.and_eq_true] at hcanon
  have hmerit : j.cooperation.isAuthenticMerit = true := hcanon.1.1.1.1.1.1.1
  have hpair := authentic_merit_requires_grace_and_freedom j.cooperation hmerit
  simp only [GraceFreeWillCooperation.isAuthenticMerit, Bool.and_eq_true] at hmerit
  exact ⟨hmerit.1.1.1.1.1, hpair.1, hpair.2⟩

/-!
### 6. Moral Precept Polarity (`CCC 1753..1761, 1786..1799, 2052..2080`)
@provenance ccc_id=1753 span=0..442 register=R3_DEONTIC
@provenance ccc_id=1755 span=0..469 register=R3_DEONTIC
@provenance ccc_id=1756 span=0..470 register=R3_DEONTIC
@provenance ccc_id=1761 span=0..184 register=R3_DEONTIC
@provenance ccc_id=1786 span=0..182 register=R3_DEONTIC
@provenance ccc_id=1789 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1790 span=0..279 register=R3_DEONTIC
@provenance ccc_id=1793 span=0..298 register=R3_DEONTIC
@provenance ccc_id=1799 span=0..182 register=R3_DEONTIC
@provenance ccc_id=2052 span=0..629 register=R3_DEONTIC
@provenance ccc_id=2055 span=0..772 register=R3_DEONTIC
@provenance ccc_id=2067 span=0..381 register=R3_DEONTIC
@provenance ccc_id=2068 span=0..430 register=R3_DEONTIC
@provenance ccc_id=2070 span=0..466 register=R3_DEONTIC
@provenance ccc_id=2072 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2073 span=0..245 register=R3_DEONTIC
@provenance ccc_id=2075 span=0..120 register=R3_DEONTIC
@provenance ccc_id=2076 span=0..91 register=R3_DEONTIC
@provenance ccc_id=2077 span=0..172 register=R3_DEONTIC
@provenance ccc_id=2078 span=0..176 register=R3_DEONTIC
@provenance ccc_id=2079 span=0..193 register=R3_DEONTIC
@provenance ccc_id=2080 span=0..131 register=R3_DEONTIC
-/

/-- Distinction between exceptionless negative prohibitions and positive duties. -/
inductive PreceptPolarityKind where
  | negativeUniversal
  | positiveAffirmative
  deriving DecidableEq, Repr, BEq

/-- Descriptor of an individual moral precept with polarity and binding mode. -/
structure MoralPrecept where
  label : String
  polarity : PreceptPolarityKind
  bindsSemperEtProSemper : Bool
  admitsNoProportionateException : Bool
  permitsPrudentialApplication : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check enforcing polarity-specific binding rules. -/
def MoralPrecept.isCanonical (p : MoralPrecept) : Bool :=
  match p.polarity with
  | .negativeUniversal => p.bindsSemperEtProSemper && p.admitsNoProportionateException
  | .positiveAffirmative => p.permitsPrudentialApplication

/-- Structure pairing canonical negative and positive moral precepts. -/
structure MoralPreceptPolarity where
  negativeSample : MoralPrecept
  positiveSample : MoralPrecept
  distinctPolarities : negativeSample.polarity ≠ positiveSample.polarity
  negativeAlwaysBinding :
    negativeSample.bindsSemperEtProSemper = true ∧
    negativeSample.admitsNoProportionateException = true
  decalogueIsOrganicWhole : Bool
  conscienceAppliesLawWithoutInventingTruth : Bool

/-- Canonical check for `MoralPreceptPolarity`. -/
def MoralPreceptPolarity.isCanonical (mp : MoralPreceptPolarity) : Bool :=
  mp.negativeSample.isCanonical &&
  mp.positiveSample.isCanonical &&
  mp.decalogueIsOrganicWhole &&
  mp.conscienceAppliesLawWithoutInventingTruth

/-- Negative universal precepts forbid proportionalist overrides of intrinsic disorder. -/
theorem negative_universal_forbids_proportionalism (mp : MoralPreceptPolarity)
    (a : MoralAct) (hdelib : a.isDeliberate = true)
    (hdis : a.object.isIntrinsicallyDisordered = true) :
    mp.negativeSample.bindsSemperEtProSemper = true ∧
    mp.negativeSample.admitsNoProportionateException = true ∧
    a.evaluateObjective = .morallyEvil :=
  ⟨mp.negativeAlwaysBinding.1, mp.negativeAlwaysBinding.2,
    intrinsic_evil_object_never_good a hdelib hdis⟩

/-- Negative universal and positive affirmative exemplar precepts have distinct polarities. -/
theorem precept_polarities_distinct (mp : MoralPreceptPolarity) :
    mp.negativeSample.polarity ≠ mp.positiveSample.polarity :=
  mp.distinctPolarities

/-!
### 7. Social Justice Principles (`CCC 1877..1948, 2263, 2267, 2402..2406, 2436`)
@provenance ccc_id=1877 span=0..269 register=R1_ONTOLOGY
@provenance ccc_id=1878 span=0..251 register=R1_ONTOLOGY
@provenance ccc_id=1881 span=0..192 register=R3_DEONTIC
@provenance ccc_id=1882 span=0..772 register=R3_DEONTIC
@provenance ccc_id=1883 span=0..521 register=R3_DEONTIC
@provenance ccc_id=1884 span=0..464 register=R1_ONTOLOGY
@provenance ccc_id=1885 span=0..248 register=R3_DEONTIC
@provenance ccc_id=1886 span=0..1020 register=R3_DEONTIC
@provenance ccc_id=1888 span=0..518 register=R3_DEONTIC
@provenance ccc_id=1894 span=0..193 register=R3_DEONTIC
@provenance ccc_id=1895 span=0..118 register=R3_DEONTIC
@provenance ccc_id=1897 span=0..380 register=R3_DEONTIC
@provenance ccc_id=1905 span=0..332 register=R3_DEONTIC
@provenance ccc_id=1906 span=0..361 register=R3_DEONTIC
@provenance ccc_id=1907 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1908 span=0..474 register=R3_DEONTIC
@provenance ccc_id=1909 span=0..282 register=R3_DEONTIC
@provenance ccc_id=1910 span=0..288 register=R3_DEONTIC
@provenance ccc_id=1928 span=0..251 register=R3_DEONTIC
@provenance ccc_id=1929 span=0..376 register=R3_DEONTIC
@provenance ccc_id=1930 span=0..590 register=R3_DEONTIC
@provenance ccc_id=1931 span=0..517 register=R3_DEONTIC
@provenance ccc_id=1939 span=0..529 register=R3_DEONTIC
@provenance ccc_id=1940 span=0..255 register=R3_DEONTIC
@provenance ccc_id=1941 span=0..369 register=R3_DEONTIC
@provenance ccc_id=1942 span=0..778 register=R4_PASTORAL
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
@provenance ccc_id=2402 span=0..608 register=R3_DEONTIC
@provenance ccc_id=2403 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2404 span=0..379 register=R3_DEONTIC
@provenance ccc_id=2405 span=0..330 register=R3_DEONTIC
@provenance ccc_id=2406 span=0..137 register=R3_DEONTIC
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
-/

/-- Modes contrasting subordinated private property with unbounded absolutism or collectivism. -/
inductive EconomicOrderMode where
  | universalDestination
  | privatePropertySubordinated
  | absolutePropertyUnbounded
  deriving DecidableEq, Repr, BEq

/-- Core social-doctrine constraints linking common good, property, defense, and just wage. -/
structure SocialJusticePrinciples where
  commonGoodHasThreeElements : Bool
  subsidiarityProtectsLowerCommunities : Bool
  solidarityUnitesHumanFamily : Bool
  authorityDerivesFromMoralOrder : Bool
  propertyMode : EconomicOrderMode
  propertySubordinatedToUniversalDestination : propertyMode = .privatePropertySubordinated
  privatePropertyLegitimateYetNotAbsolute : Bool
  deathPenaltyInadmissibleInModernContext : Bool
  justWageOwedInJustice : Bool
  legitimateDefenseBoundedByDoubleEffect : DoubleEffectBoundary

/-- Canonical check for `SocialJusticePrinciples`. -/
def SocialJusticePrinciples.isCanonical (sj : SocialJusticePrinciples) : Bool :=
  sj.commonGoodHasThreeElements &&
  sj.subsidiarityProtectsLowerCommunities &&
  sj.solidarityUnitesHumanFamily &&
  sj.authorityDerivesFromMoralOrder &&
  (sj.propertyMode == .privatePropertySubordinated) &&
  sj.privatePropertyLegitimateYetNotAbsolute &&
  sj.deathPenaltyInadmissibleInModernContext &&
  sj.justWageOwedInJustice &&
  sj.legitimateDefenseBoundedByDoubleEffect.isAdmissible

/-- Subordinated private ownership rejects both unbounded property absolutism and pure collectivism. -/
theorem socialJustice_blocks_absolute_property_and_collectivism (sj : SocialJusticePrinciples) :
    sj.propertyMode ≠ .absolutePropertyUnbounded ∧
    sj.propertyMode ≠ .universalDestination := by
  rw [sj.propertySubordinatedToUniversalDestination]
  constructor <;> intro h <;> cases h

/-- Canonical social doctrine secures both just-wage obligations and subsidiarity protection. -/
theorem socialJustice_justWage_and_subsidiarity (sj : SocialJusticePrinciples)
    (hcanon : sj.isCanonical = true) :
    sj.justWageOwedInJustice = true ∧
    sj.subsidiarityProtectsLowerCommunities = true ∧
    sj.legitimateDefenseBoundedByDoubleEffect.isAdmissible = true := by
  simp only [SocialJusticePrinciples.isCanonical, Bool.and_eq_true] at hcanon
  exact ⟨hcanon.1.2, hcanon.1.1.1.1.1.1.1.2, hcanon.2⟩

/-! ### 8. Non-Degenerate Constructive Satisfiability Witnesses -/

private def sampleCreatorForMoralLaw : CreatorDomain :=
  { label := "God"
    isInfinite := true
    isSimple := true
    isEternal := true }

private def sampleGraceForMoralLaw : GraceGift :=
  { sanctifyingGrace := true
    actualGrace := true
    gratuitouslyGiven := true
    indwellingTrinity := true }

private def sampleSupernaturalLifeForMoralLaw : SupernaturalLife :=
  { grace := sampleGraceForMoralLaw
    faith := true
    hope := true
    charity := true
    adoptedFilialStatus := true }

private def sampleFreedomForMoralLaw : HumanFreedom :=
  { hasReasonAndWill := true
    freeConsent := true
    cooperatingWithGrace := true
    coercedOrCompelled := false }

private def sampleCooperationForMoralLaw : GraceFreeWillCooperation :=
  { grace := sampleGraceForMoralLaw
    freedom := sampleFreedomForMoralLaw
    precedingDivineInitiative := true
    meritOrderEstablished := true }

private def sampleMoralActForGravity (isEvil : Bool) : MoralAct :=
  { isDeliberate := true
    followedConscienceJudgment := !isEvil
    conscience :=
      { attunedToObjectiveOrder := !isEvil
        invincibleIgnorance := false
        culpableNegligence := isEvil
        followsJudgmentInGoodFaith := !isEvil }
    object :=
      { objectLabel := if isEvil then "graveInjustice" else "minorImperfection"
        conformsToTrueGood := !isEvil
        intrinsicallyEvil := isEvil
        intrinsicallyDisordered := isEvil }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := if isEvil then "harmNeighbor" else "carelessWord"
                conformsToTrueGood := !isEvil
                orderedToUltimateEnd := !isEvil
                isIntrinsicallyEvil := isEvil }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-- Non-degenerate satisfiability witness for `BeatitudeTeleology`. -/
theorem beatitudeTeleology_satisfiable :
    ∃ b : BeatitudeTeleology,
      b.isCanonical = true ∧
      b.godUltimateEnd ≠ b.createdGoodEnd ∧
      ¬ b.satisfiesInfiniteDesire b.createdGoodEnd := by
  let b : BeatitudeTeleology :=
    { creator := sampleCreatorForMoralLaw
      ultimateEndKind := .beatificVisionGod
      End := BeatitudeEndKind
      godUltimateEnd := .beatificVisionGod
      createdGoodEnd := .finiteCreatedGood
      distinctEnds := by intro h; cases h
      satisfiesInfiniteDesire := fun e => e = .beatificVisionGod
      godAloneSatisfies := fun _ => Iff.rfl
      orderedToCharity := true
      transcendsEarthlyProsperity := true
      giftOfGraceNotSelfAchieved := true }
  exact ⟨b, rfl, b.distinctEnds, beatitude_blocks_secular_reduction b⟩

/-- Non-degenerate satisfiability witness for `VirtueHabit`. -/
theorem virtueHabit_satisfiable :
    ∃ v : VirtueHabit,
      v.isCanonical = true ∧
      v.cardinalExemplar ≠ v.theologicalExemplar ∧
      v.originOf v.cardinalExemplar ≠ v.originOf v.theologicalExemplar := by
  let v : VirtueHabit :=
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
      rootedInSupernaturalLife := sampleSupernaturalLifeForMoralLaw }
  exact ⟨v, rfl, (virtue_cardinal_vs_theological_distinct v).1,
    (virtue_cardinal_vs_theological_distinct v).2⟩

/-- Non-degenerate satisfiability witness for `SinGravity`. -/
theorem sinGravity_satisfiable :
    ∃ sg : SinGravity,
      sg.isCanonical = true ∧
      sg.mortalSample ≠ sg.venialSample ∧
      sg.gravityOf sg.mortalSample = .mortal ∧
      sg.gravityOf sg.venialSample = .venial := by
  let sg : SinGravity :=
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
        | .mortal => sampleMoralActForGravity true
        | .venial => sampleMoralActForGravity false
        | .none => sampleMoralActForGravity false }
  exact ⟨sg, rfl, sg.distinctGravities, sg.mortalCheck, sg.venialCheck⟩

/-- Non-degenerate satisfiability witness for `LawHierarchy`. -/
theorem lawHierarchy_satisfiable :
    ∃ lh : LawHierarchy,
      lh.isCanonical = true ∧
      lh.eternalLaw ≠ lh.naturalLaw ∧
      lh.naturalLaw ≠ lh.oldLaw ∧
      lh.oldLaw ≠ lh.newLaw := by
  let lh : LawHierarchy :=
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
  exact ⟨lh, rfl, lh.eternalNeNatural, lh.naturalNeOld, lh.oldNeNew⟩

/-- Non-degenerate satisfiability witness for `JustificationOrder`. -/
theorem justificationOrder_satisfiable :
    ∃ j : JustificationOrder,
      j.isCanonical = true ∧
      j.unjustifiedState ≠ j.justifiedState ∧
      j.cooperation.precedingDivineInitiative = true ∧
      j.cooperation.freedom.freeConsent = true := by
  let j : JustificationOrder :=
    { State := JustificationStateKind
      unjustifiedState := .unjustified
      justifiedState := .justified
      distinctStates := by intro h; cases h
      cooperation := sampleCooperationForMoralLaw
      life := sampleSupernaturalLifeForMoralLaw
      firstGraceStrictlyUnmerited := true
      precedingGraceInitiatesConversion := true
      justificationRemitsSinAndSanctifies := true
      meritPossibleOnlyWithinGrace := true
      noStrictClaimOverGod := true
      freedomCooperatesWithoutPelagianSelfSalvation := true }
  have hmerit := merit_requires_preceding_grace_and_free_consent j rfl
  exact ⟨j, rfl, j.distinctStates, hmerit.1, hmerit.2.2⟩

/-- Non-degenerate satisfiability witness for `MoralPreceptPolarity`. -/
theorem moralPreceptPolarity_satisfiable :
    ∃ mp : MoralPreceptPolarity,
      mp.isCanonical = true ∧
      mp.negativeSample.polarity ≠ mp.positiveSample.polarity := by
  let neg : MoralPrecept :=
    { label := "doNotBearFalseWitness"
      polarity := .negativeUniversal
      bindsSemperEtProSemper := true
      admitsNoProportionateException := true
      permitsPrudentialApplication := false }
  let pos : MoralPrecept :=
    { label := "honorParentsAndCare"
      polarity := .positiveAffirmative
      bindsSemperEtProSemper := false
      admitsNoProportionateException := false
      permitsPrudentialApplication := true }
  let mp : MoralPreceptPolarity :=
    { negativeSample := neg
      positiveSample := pos
      distinctPolarities := by intro h; cases h
      negativeAlwaysBinding := ⟨rfl, rfl⟩
      decalogueIsOrganicWhole := true
      conscienceAppliesLawWithoutInventingTruth := true }
  exact ⟨mp, rfl, mp.distinctPolarities⟩

/-- Non-degenerate satisfiability witness for `SocialJusticePrinciples`. -/
theorem socialJusticePrinciples_satisfiable :
    ∃ sj : SocialJusticePrinciples,
      sj.isCanonical = true ∧
      sj.propertyMode ≠ .absolutePropertyUnbounded ∧
      sj.propertyMode ≠ .universalDestination := by
  let sj : SocialJusticePrinciples :=
    { commonGoodHasThreeElements := true
      subsidiarityProtectsLowerCommunities := true
      solidarityUnitesHumanFamily := true
      authorityDerivesFromMoralOrder := true
      propertyMode := .privatePropertySubordinated
      propertySubordinatedToUniversalDestination := rfl
      privatePropertyLegitimateYetNotAbsolute := true
      deathPenaltyInadmissibleInModernContext := true
      justWageOwedInJustice := true
      legitimateDefenseBoundedByDoubleEffect :=
        { chosenObjectGoodOrNeutral := true
          evilEffectUnintendedSideEffect := true
          goodEffectNotViaEvilMeans := true
          proportionatelyGraveReason := true } }
  have hblk := socialJustice_blocks_absolute_property_and_collectivism sj
  exact ⟨sj, rfl, hblk.1, hblk.2⟩

end FormalCCC.Kernel
