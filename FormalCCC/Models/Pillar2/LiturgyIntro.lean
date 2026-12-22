import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar2
import FormalCCC.BlindA.Pillar2.LiturgyIntro
import FormalCCC.Adjudicated.Pillar2.LiturgyIntro
import FormalCCC.Models.CanonicalUniverse

/-!
Constructive non-trivial consistency model for Cluster `P2_01_LiturgyIntro`
(`CCC 1066..1076`), built directly over the shared canonical universe `Ω₀`
(`FormalCCC.Models.CanonicalUniverse`).

Verifies:
1. All 2 structures declared in `FormalCCC.Adjudicated.Pillar2.LiturgyIntro`
   (`CanonicalLiturgyIntroModel` and `CanonicalLiturgyIntroBody`) are
   constructively inhabited with zero `sorry` and zero custom axioms (`T2-F12-05`).
2. All shared singletons (`trinity`, `ecclesial`, `kernelLiturgy`, `Person`,
   `personHasSanctifyingGrace`, `Act`, `toKernelAct`, `sampleEucharistConfig`)
   project from `Ω₀` by `= rfl`, reading `hasSanctifyingGrace` (never `isBaptized`).
3. Exports strict `non_trivial_witness` theorems (`WIT-1660`, `WIT-1661`)
   proving multi-element separation across hypostases, economy operations,
   covenant stages, *leitourgia* scopes, salvation eras, liturgical traditions,
   Eucharistic supremacy, and pre/post-baptismal sanctifying grace states.
-/

namespace FormalCCC.Models.Pillar2.LiturgyIntro

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.BlindA.Pillar2.LiturgyIntro
  (SavingPlanEnd EconomyDesignation CovenantStage PaschalMoment PaschalEffect
   ManifestedReality LeitourgiaScope ChristMunus EcclesialActionCategory
   MysticalBodyRole SalvationEra ChristAgeOperation SectionOneChapter
   LiturgyIntroSystem)
open FormalCCC.Adjudicated.Pillar2.LiturgyIntro
open FormalCCC.Models.CanonicalUniverse

/-! ## Section 1: Concrete `Ω₀`-Anchored Model Instantiation -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Concrete model instantiating `CanonicalLiturgyIntroModel` directly over `Ω₀`.
-/
def canonicalLiturgyIntroModel : CanonicalLiturgyIntroModel where
  trinity := Ω₀.trinity
  ecclesial := Ω₀.ecclesial
  kernelLiturgy := Ω₀.liturgicalEconomy.trinitarian
  Person := Ω₀.Person
  personHasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  Act := Ω₀.Act
  toKernelAct := Ω₀.toKernelAct
  sampleEucharistConfig := Ω₀.toSacramentalConfig .validEucharistWorthy
  -- CCC 1066: Trinitarian saving plan & distinct economy operations
  primaryEconomyOp := CanonicalOperationAdExtra.creation
  secondaryEconomyOp := CanonicalOperationAdExtra.redemption
  coversAllCreation := true
  pursuesEnd := fun _ => true
  revealedInHistory := true
  fulfilledInChrist := true
  equivalentDesignation := fun _ _ => true
  creedalAndRevelationRefs := [236, 50]
  -- CCC 1067: Old Covenant prelude vs. Paschal fulfillment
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
  -- CCC 1068: Proclamation, celebration, Eucharistic summit, & witness
  proclaimsMysteryInLiturgy := true
  celebratesMysteryInLiturgy := true
  faithfulLiveFromMystery := true
  faithfulBearWitnessInWorld := true
  isSupremeRedemptionLocus := fun
    | .eucharist => true
    | _ => false
  redemptionAccomplishedInLiturgy := true
  manifestsViaLiturgy := fun _ => true
  -- CCC 1070: Threefold *leitourgia* and surpassing efficacy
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
  -- CCC 1076: Pentecostal era shift & shared East/West economy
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
  -- Faithful in sanctifying grace via `Ω₀.personLedger` (never `isBaptized`)
  faithfulInGrace := ⟨.infantCandidate, .baptizedInGrace⟩
  liturgicalCelebrationConfersGrace :=
    (evaluateSacrament (Ω₀.toSacramentalConfig .validEucharistWorthy)).isFruitful = true

/-! ## Section 2: Exact `Ω₀` Projections (`= rfl`) & `CanonicalLiturgyIntroBody` Witness -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Exact definitional projections tying `canonicalLiturgyIntroModel` to `Ω₀`.
-/
theorem canonicalLiturgyIntroModel_omega0_projections :
    canonicalLiturgyIntroModel.trinity = Ω₀.trinity ∧
    canonicalLiturgyIntroModel.ecclesial = Ω₀.ecclesial ∧
    canonicalLiturgyIntroModel.kernelLiturgy = Ω₀.liturgicalEconomy.trinitarian ∧
    canonicalLiturgyIntroModel.Person = Ω₀.Person ∧
    canonicalLiturgyIntroModel.Act = Ω₀.Act ∧
    canonicalLiturgyIntroModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalLiturgyIntroModel.sampleEucharistConfig = Ω₀.toSacramentalConfig .validEucharistWorthy ∧
    canonicalLiturgyIntroModel.primaryTradition = Ω₀.liturgicalEconomy.diversity.primaryRite ∧
    canonicalLiturgyIntroModel.secondaryTradition = Ω₀.liturgicalEconomy.diversity.secondaryRite ∧
    canonicalLiturgyIntroModel.personHasSanctifyingGrace =
      (fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Constructive witness proving `CanonicalLiturgyIntroBody canonicalLiturgyIntroModel`.
-/
theorem canonicalLiturgyIntroBody_holds :
    CanonicalLiturgyIntroBody canonicalLiturgyIntroModel where
  trinitarianPlanLaws := by
    refine ⟨?_, ?_, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ => rfl), rfl⟩ <;>
      intro h <;> cases h
  paschalMysteryLaws := by
    refine ⟨rfl, rfl, ?_, ⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro h; cases h
    · rintro ⟨h1, _⟩; cases h1
  proclamationAndEucharistLaws := by
    refine ⟨rfl, ?_, rfl, rfl, rfl, (fun _ => rfl), (fun _ => ⟨rfl, rfl⟩)⟩
    intro s hs
    cases s <;> first | rfl | cases hs
  leitourgiaLaws := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro act hne
      cases act with
      | liturgicalSacredAction => exact absurd rfl hne
      | evangelizationAndCatechesis => decide
      | pastoralGovernance => decide
      | privateDevotion => decide
  sacramentalEconomyLaws := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
      ⟨rfl, rfl⟩, ?_, rfl⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · exact Ω₀.liturgicalEconomy.diversity.distinctRites
    · rintro ⟨h1, _⟩; cases h1
  kernelAndGraceAlignment := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
Verified projection from `canonicalLiturgyIntroModel` into Track A's `LiturgyIntroSystem`.
-/
def canonicalLiturgyIntro_blindA_projection : LiturgyIntroSystem :=
  canonical_to_blindA canonicalLiturgyIntroModel canonicalLiturgyIntroBody_holds

/-! ## Section 3: Strict Non-Triviality Witness Theorems (`WIT-1660`, `WIT-1661`) -/

/--
@provenance ccc_id=1066 span=0..550 register=R1_ONTOLOGY
@provenance ccc_id=1067 span=0..665 register=R1_ONTOLOGY
@provenance ccc_id=1070 span=0..1102 register=R2_SACRAMENTAL
@provenance ccc_id=1076 span=0..922 register=R2_SACRAMENTAL
@non_trivial_witness id=WIT-1660 ccc_id=1066 span=0..550 register=R1_ONTOLOGY
Proves multi-element non-collapse across Trinitarian hypostases, economy operations,
covenant stages, *leitourgia* scopes, salvation eras, East/West traditions, and
liturgical efficacy ranking.
-/
theorem witness_liturgyIntro_carriers_and_ranks_distinct :
    canonicalLiturgyIntroModel.trinity.father ≠ canonicalLiturgyIntroModel.trinity.son ∧
    canonicalLiturgyIntroModel.trinity.son ≠ canonicalLiturgyIntroModel.trinity.holySpirit ∧
    canonicalLiturgyIntroModel.primaryEconomyOp ≠ canonicalLiturgyIntroModel.secondaryEconomyOp ∧
    canonicalLiturgyIntroModel.oldCovenantEvent ≠ canonicalLiturgyIntroModel.paschalEvent ∧
    canonicalLiturgyIntroModel.worshipAction ≠ canonicalLiturgyIntroModel.proclamationAction ∧
    canonicalLiturgyIntroModel.proclamationAction ≠ canonicalLiturgyIntroModel.charityAction ∧
    canonicalLiturgyIntroModel.worshipAction ≠ canonicalLiturgyIntroModel.charityAction ∧
    canonicalLiturgyIntroModel.oldEra ≠ canonicalLiturgyIntroModel.churchAge ∧
    canonicalLiturgyIntroModel.churchAge ≠ canonicalLiturgyIntroModel.eschatonEra ∧
    canonicalLiturgyIntroModel.primaryTradition ≠ canonicalLiturgyIntroModel.secondaryTradition ∧
    canonicalLiturgyIntroModel.efficacyRank .evangelizationAndCatechesis <
      canonicalLiturgyIntroModel.efficacyRank .liturgicalSacredAction := by
  have ht := canonical_savingPlan_inseparable_trinity canonicalLiturgyIntroBody_holds
  have hp := canonical_paschal_mystery_ordered canonicalLiturgyIntroBody_holds
  have hl := canonicalLiturgyIntroBody_holds.leitourgiaLaws
  have hs := canonical_sacramental_economy_invariants canonicalLiturgyIntroBody_holds
  exact ⟨ht.1, ht.2.1, ht.2.2.2.2.1, hp.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1,
    hs.1, hs.2.1, hs.2.2.2.1,
    (canonical_leitourgia_efficacy_and_offices canonicalLiturgyIntroBody_holds
      .evangelizationAndCatechesis (by intro h; cases h)).1⟩

/--
@provenance ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=1069 span=0..328 register=R4_PASTORAL
@provenance ccc_id=1073 span=0..411 register=R4_PASTORAL
@provenance ccc_id=1075 span=0..584 register=R4_PASTORAL
@non_trivial_witness id=WIT-1661 ccc_id=1068 span=0..471 register=R2_SACRAMENTAL
Proves unique Eucharistic supremacy (distinct from Baptism and Penance), separation
between graced and pre-baptismal persons on `Ω₀.personLedger`, and intact alignment
of all six `R4_PASTORAL` anchors (`[1069, 1071, 1072, 1073, 1074, 1075]`).
-/
theorem witness_liturgyIntro_summit_grace_and_anchors :
    let pPre : Ω₀.Person := ⟨.infantCandidate, .preBaptismOriginalSin⟩
    let pPost : Ω₀.Person := canonicalLiturgyIntroModel.faithfulInGrace
    pPre ≠ pPost ∧
    pPre.id = pPost.id ∧
    ¬ canonicalLiturgyIntroModel.personHasSanctifyingGrace pPre ∧
    canonicalLiturgyIntroModel.personHasSanctifyingGrace pPost ∧
    canonicalLiturgyIntroModel.isSupremeRedemptionLocus .eucharist = true ∧
    canonicalLiturgyIntroModel.isSupremeRedemptionLocus .baptism = false ∧
    canonicalLiturgyIntroModel.isSupremeRedemptionLocus .penance = false ∧
    adjudicatedPastoralAnchors.map (fun pa => pa.node.cccId) =
      [1069, 1071, 1072, 1073, 1074, 1075] := by
  have heu := canonical_eucharist_unique_summit canonicalLiturgyIntroBody_holds rfl
  refine ⟨?_, rfl, ?_, rfl, heu.2.2.2.1, heu.2.2.2.2.1, heu.2.2.2.2.2, rfl⟩
  · intro h; cases h
  · intro h; cases h

end FormalCCC.Models.Pillar2.LiturgyIntro
