import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar2.LiturgyIntro
import FormalCCC.Adjudicated.Pillar2.LiturgyIntro
import FormalCCC.Models.CanonicalUniverse

/-!
Adversarial Red-Team Mutant Suite for Cluster `P2_01_LiturgyIntro`
(`CCC 1066..1076`, reserved `MUT-1660..MUT-1679`).

Every `Mutant_<Name>` satisfies **Upfront Counterfeit-Satisfiability** under
Tightened Option B:
1. `theorem counterfeit_<name>_sat : ∃ M_heretic : CanonicalLiturgyIntroModel, Mutant_<Name> M_heretic`
   (explicit witness constructed WITHOUT `CanonicalLiturgyIntroBody`).
2. `mutant id=MUT-<range> target=<Name> target_ccc=[...]`
   `theorem refutes_<name> (M : CanonicalLiturgyIntroModel) (hB : CanonicalLiturgyIntroBody M) : ¬ Mutant_<Name> M`.
-/

namespace FormalCCC.Mutants.Pillar2.LiturgyIntro

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar2.LiturgyIntro
  (CovenantStage LeitourgiaScope SalvationEra EcclesialActionCategory)
open FormalCCC.Adjudicated.Pillar2.LiturgyIntro
open FormalCCC.Models.CanonicalUniverse

private def baseModel : CanonicalLiturgyIntroModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  kernelLiturgy := Ω₀.liturgicalEconomy.trinitarian
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  sampleEucharistConfig := Ω₀.toSacramentalConfig .validEucharistWorthy
  primaryEconomyOp := CanonicalOperationAdExtra.creation
  secondaryEconomyOp := CanonicalOperationAdExtra.redemption
  coversAllCreation := true
  pursuesEnd := fun _ => true
  revealedInHistory := true
  fulfilledInChrist := true
  equivalentDesignation := fun _ _ => true
  creedalAndRevelationRefs := [236, 50]
  StageCarrier := CovenantStage
  oldCovenantEvent := .oldCovenantPrelude
  paschalEvent := .paschalFulfillment
  stageOf := id
  preludeOrderedToFulfillment := fun a b =>
    a = .oldCovenantPrelude ∧ b = .paschalFulfillment
  includesMoment := fun _ => true
  momentEffect := fun
    | .blessedPassionAndDeath => some .deathDestroyed
    | .resurrectionFromDead => some .lifeRestored
    | .gloriousAscension => none
  redeemsHumanity := true
  givesPerfectGloryToGod := true
  churchIssuedFromCrossSide := true
  churchIsWondrousSacrament := true
  liturgyPrimarilyCelebratesPaschal := true
  paschalCrossRefIds := [571]
  proclaimsMysteryInLiturgy := true
  celebratesMysteryInLiturgy := true
  faithfulLiveFromMystery := true
  faithfulBearWitnessInWorld := true
  isSupremeRedemptionLocus := fun
    | .eucharist => true
    | _ => false
  redemptionAccomplishedInLiturgy := true
  manifestsViaLiturgy := fun _ => true
  ScopeCarrier := LeitourgiaScope
  worshipAction := .divineWorship
  proclamationAction := .gospelProclamation
  charityAction := .activeCharity
  scopeOf := id
  sharesChristOffice := fun _ => true
  servesGodAndNeighbor := true
  christIsOneLeitourgos := true
  exerciseOfChristsPriestlyOffice := true
  signifiesSanctificationBySensibleSigns := true
  accomplishesPerSignAppropriateness := true
  performedBySubject := fun _ => true
  efficacyRank := fun
    | .liturgicalSacredAction => 3
    | .evangelizationAndCatechesis => 2
    | .pastoralGovernance => 1
    | .privateDevotion => 0
  sameTitleSameDegreeClaimed := true
  crossRefToTriaMunera := [783]
  EraCarrier := SalvationEra
  oldEra := .prePentecostPreparation
  churchAge := .ageOfTheChurch
  eschatonEra := .parousiaConsummation
  eraKind := id
  pentecostManifestsChurch := true
  spiritOutpouringUshersNewAge := true
  christActsInAge := fun _ => true
  christLivesAndActsInChurch := true
  actsThroughSacraments := true
  primaryTradition := Ω₀.liturgicalEconomy.diversity.primaryRite
  secondaryTradition := Ω₀.liturgicalEconomy.diversity.secondaryRite
  sharedSacramentalEconomy := fun _ => true
  dispensesPaschalFruits := true
  chapterOrderPrecedes := fun a b =>
    a = .chapterOneSacramentalDispensation ∧ b = .chapterTwoLiturgicalCelebration
  pentecostCrossRefIds := [739]
  faithfulInGrace := ⟨.infantCandidate, .baptizedInGrace⟩
  liturgicalCelebrationConfersGrace :=
    (evaluateSacrament (Ω₀.toSacramentalConfig .validEucharistWorthy)).isFruitful = true

/-! ## MUT-1660: Modalism or Unit-Economy Operation Collapse (`CCC 1066`) -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
Modalism / unit-economy mutant: collapses divine Hypostases, equates the two
economy operations, restricts the saving plan from covering all creation, or
denies divine glory as an end.
-/
def Mutant_ModalismOrUnitEconomyOp (M : CanonicalLiturgyIntroModel) : Prop :=
  M.trinity.father = M.trinity.son ∨
  M.trinity.son = M.trinity.holySpirit ∨
  M.primaryEconomyOp = M.secondaryEconomyOp ∨
  M.coversAllCreation = false ∨
  M.pursuesEnd .divineGlory = false

theorem counterfeit_modalism_or_unit_economy_op_sat :
    ∃ M_heretic : CanonicalLiturgyIntroModel, Mutant_ModalismOrUnitEconomyOp M_heretic :=
  ⟨{ baseModel with secondaryEconomyOp := CanonicalOperationAdExtra.creation },
   Or.inr (Or.inr (Or.inl rfl))⟩

/-- @mutant id=MUT-1660 target=ModalismOrUnitEconomyOp target_ccc=[1066] -/
theorem refutes_modalism_or_unit_economy_op
    (M : CanonicalLiturgyIntroModel) (hB : CanonicalLiturgyIntroBody M) :
    ¬ Mutant_ModalismOrUnitEconomyOp M := by
  intro hMut
  have ht := canonical_savingPlan_inseparable_trinity hB
  rcases hMut with hfs | hsh | hop | hcov | hgl
  · exact ht.1 hfs
  · exact ht.2.1 hsh
  · exact ht.2.2.2.2.1 hop
  · rw [ht.2.2.2.2.2.2.2.2.1] at hcov; cases hcov
  · rw [ht.2.2.2.2.2.2.2.2.2.2] at hgl; cases hgl

/-! ## MUT-1661: Paschal Prelude Collapse or Anti-Ecclesial Dualism (`CCC 1067`) -/

/--
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
Paschal mutant: identifies Old Covenant prelude with Paschal fulfillment, reverses
their ordering, denies the Church issuing from Christ's pierced side or her
sacramental signhood, or denies redemption and perfect divine glory.
-/
def Mutant_PaschalPreludeCollapseOrDualism (M : CanonicalLiturgyIntroModel) : Prop :=
  M.oldCovenantEvent = M.paschalEvent ∨
  M.preludeOrderedToFulfillment M.paschalEvent M.oldCovenantEvent ∨
  M.churchIssuedFromCrossSide = false ∨
  M.churchIsWondrousSacrament = false ∨
  M.redeemsHumanity = false ∨
  M.givesPerfectGloryToGod = false

theorem counterfeit_paschal_prelude_collapse_or_dualism_sat :
    ∃ M_heretic : CanonicalLiturgyIntroModel, Mutant_PaschalPreludeCollapseOrDualism M_heretic :=
  ⟨{ baseModel with oldCovenantEvent := .paschalFulfillment }, Or.inl rfl⟩

/-- @mutant id=MUT-1661 target=PaschalPreludeCollapseOrDualism target_ccc=[1067] -/
theorem refutes_paschal_prelude_collapse_or_dualism
    (M : CanonicalLiturgyIntroModel) (hB : CanonicalLiturgyIntroBody M) :
    ¬ Mutant_PaschalPreludeCollapseOrDualism M := by
  intro hMut
  have hp := hB.paschalMysteryLaws
  rcases hMut with heq | hrev | hside | hsac | hred | hgl
  · exact hp.2.2.1 heq
  · exact hp.2.2.2.2.1 hrev
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1] at hside; cases hside
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hsac; cases hsac
  · rw [hp.2.2.2.2.2.2.2.2.2.2.1] at hred; cases hred
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.1] at hgl; cases hgl

/-! ## MUT-1662: Non-Eucharistic Summit or Divorced Proclamation (`CCC 1068`) -/

/--
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
Eucharistic-summit mutant: dethrones the Eucharist from supreme redemption locus,
elevates Baptism alongside it, denies redemption accomplished in liturgy, or splits
proclamation from liturgical celebration.
-/
def Mutant_NonEucharisticSummitOrDivorcedProclamation (M : CanonicalLiturgyIntroModel) : Prop :=
  M.isSupremeRedemptionLocus .eucharist = false ∨
  M.isSupremeRedemptionLocus .baptism = true ∨
  M.redemptionAccomplishedInLiturgy = false ∨
  (M.proclaimsMysteryInLiturgy = true ∧ M.celebratesMysteryInLiturgy = false)

theorem counterfeit_non_eucharistic_summit_or_divorced_proclamation_sat :
    ∃ M_heretic : CanonicalLiturgyIntroModel,
      Mutant_NonEucharisticSummitOrDivorcedProclamation M_heretic :=
  ⟨{ baseModel with isSupremeRedemptionLocus := fun s => s == .baptism }, Or.inl rfl⟩

/-- @mutant id=MUT-1662 target=NonEucharisticSummitOrDivorcedProclamation target_ccc=[1068] -/
theorem refutes_non_eucharistic_summit_or_divorced_proclamation
    (M : CanonicalLiturgyIntroModel) (hB : CanonicalLiturgyIntroBody M) :
    ¬ Mutant_NonEucharisticSummitOrDivorcedProclamation M := by
  intro hMut
  have hpr := hB.proclamationAndEucharistLaws
  rcases hMut with hne | hbap | hred | ⟨hproc, hnocel⟩
  · rw [hpr.1] at hne; cases hne
  · cases hpr.2.1 .baptism hbap
  · rw [hpr.2.2.1] at hred; cases hred
  · rw [hpr.2.2.2.2.2.1 hproc] at hnocel; cases hnocel

/-! ## MUT-1663: *Leitourgia* Efficacy Flattening (`CCC 1070`) -/

/--
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
*Leitourgia* mutant: flattens sacred liturgical efficacy down to other ecclesial
activities, denies same-title/same-degree supremacy, denies sensible-sign efficacy,
or rejects service of God and neighbor.
-/
def Mutant_LeitourgiaEfficacyFlattening (M : CanonicalLiturgyIntroModel) : Prop :=
  (∃ a : EcclesialActionCategory,
    a ≠ .liturgicalSacredAction ∧
    M.efficacyRank .liturgicalSacredAction ≤ M.efficacyRank a) ∨
  M.sameTitleSameDegreeClaimed = false ∨
  M.signifiesSanctificationBySensibleSigns = false ∨
  M.accomplishesPerSignAppropriateness = false ∨
  M.servesGodAndNeighbor = false

theorem counterfeit_leitourgia_efficacy_flattening_sat :
    ∃ M_heretic : CanonicalLiturgyIntroModel, Mutant_LeitourgiaEfficacyFlattening M_heretic :=
  ⟨{ baseModel with efficacyRank := fun _ => 1 },
   Or.inl ⟨.privateDevotion, (by intro h; cases h), Nat.le_refl 1⟩⟩

/-- @mutant id=MUT-1663 target=LeitourgiaEfficacyFlattening target_ccc=[1070] -/
theorem refutes_leitourgia_efficacy_flattening
    (M : CanonicalLiturgyIntroModel) (hB : CanonicalLiturgyIntroBody M) :
    ¬ Mutant_LeitourgiaEfficacyFlattening M := by
  intro hMut
  have hl := hB.leitourgiaLaws
  rcases hMut with ⟨a, hne, hle⟩ | hsame | hsig | hacc | hsrv
  · exact Nat.not_lt_of_ge hle (hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a hne)
  · rw [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hsame; cases hsame
  · rw [hl.2.2.2.2.2.2.2.2.2.2.2.2.1] at hsig; cases hsig
  · rw [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hacc; cases hacc
  · rw [hl.2.2.2.2.2.2.2.2.2.1] at hsrv; cases hsrv

/-! ## MUT-1664: One-Element `LiturgyIntro` Carrier Collapse (`CCC 1066..1076`) -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
One-element collapse mutant: collapses `DivineHypostasis`, `StageCarrier`,
`ScopeCarrier`, `EraCarrier`, or East/West traditions to singletons, or denies
Pentecostal ecclesial manifestation and sacramental mediation.
-/
def Mutant_OneElementLiturgyIntroCollapse (M : CanonicalLiturgyIntroModel) : Prop :=
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2) ∨
  (∀ s1 s2 : M.StageCarrier, s1 = s2) ∨
  (∀ c1 c2 : M.ScopeCarrier, c1 = c2) ∨
  (∀ e1 e2 : M.EraCarrier, e1 = e2) ∨
  M.primaryTradition = M.secondaryTradition ∨
  M.pentecostManifestsChurch = false ∨
  M.actsThroughSacraments = false

theorem counterfeit_one_element_liturgy_intro_collapse_sat :
    ∃ M_heretic : CanonicalLiturgyIntroModel, Mutant_OneElementLiturgyIntroCollapse M_heretic :=
  ⟨{ baseModel with
      StageCarrier := Unit
      oldCovenantEvent := ()
      paschalEvent := ()
      stageOf := fun _ => .paschalFulfillment
      preludeOrderedToFulfillment := fun _ _ => False },
   Or.inr (Or.inl (fun _ _ => rfl))⟩

/-- @mutant id=MUT-1664 target=OneElementLiturgyIntroCollapse target_ccc=[1066,1067,1070,1076] -/
theorem refutes_one_element_liturgy_intro_collapse
    (M : CanonicalLiturgyIntroModel) (hB : CanonicalLiturgyIntroBody M) :
    ¬ Mutant_OneElementLiturgyIntroCollapse M := by
  intro hMut
  have ht := canonical_savingPlan_inseparable_trinity hB
  have hp := hB.paschalMysteryLaws
  have hl := hB.leitourgiaLaws
  have hs := hB.sacramentalEconomyLaws
  rcases hMut with hhyp | hst | hsc | her | htr | hpen | hsac
  · exact ht.1 (hhyp M.trinity.father M.trinity.son)
  · exact hp.2.2.1 (hst M.oldCovenantEvent M.paschalEvent)
  · exact hl.2.2.2.1 (hsc M.worshipAction M.proclamationAction)
  · exact hs.2.2.2.1 (her M.oldEra M.churchAge)
  · exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 htr
  · rw [hs.2.2.2.2.2.2.1] at hpen; cases hpen
  · rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.1] at hsac; cases hsac

end FormalCCC.Mutants.Pillar2.LiturgyIntro
