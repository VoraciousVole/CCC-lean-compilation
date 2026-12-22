import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar2.PaschalMysteryInSacraments
import FormalCCC.Models.Pillar2.PaschalMysteryInSacraments

/-!
Adversarial Red-Team Mutant Suite for Pillar 2 cluster `P2_03_PaschalMysteryInSacraments`
(`CCC 1113..1134`, Tier 1, `inBriefBlock_35` / `B35`).

Upfront counterfeit-satisfiability contract (`MUT-1700` .. `MUT-1709`, within reserved
`MUT-1700..MUT-1719`):
- Every `Mutant_<Name> (M : CanonicalPaschalMysteryInSacramentsModel) : Prop` is a pure
  predicate over the unconstrained `CanonicalPaschalMysteryInSacramentsModel` structure.
- Every mutant exports an explicit counterfeit witness
  `theorem counterfeit_<name> : ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel, Mutant_<Name> M_heretic`
  constructed without `CanonicalPaschalMysteryInSacramentsBody`.
- Every mutant is positively refuted once `CanonicalPaschalMysteryInSacramentsBody M` holds
  via a tagged `theorem refutes_<name>` declaration.
-/

namespace FormalCCC.Mutants.Pillar2.PaschalMysteryInSacraments

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.PaschalMysteryInSacraments
open FormalCCC.Models.Pillar2.PaschalMysteryInSacraments

/-! ## MUT-1700: Donatism / *Ex Opere Operantis* -/

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Donatism mutant (`CCC 1128`): asserts sacramental validity depends on the minister's
personal holiness or righteous state, or declares the unworthy minister's baptism invalid.
-/
def Mutant_Donatism (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  M.exOpereOperato.independentOfMinisterHoliness = false ∨
  M.exOpereOperato.notByHumanRighteousness = false ∨
  (M.toSacramentalConfig M.unworthyMinisterEvent).isValid = false

/-- Counterfeit witness proving `Mutant_Donatism` is satisfiable without `Body`. -/
theorem counterfeit_donatism :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel, Mutant_Donatism M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with
      exOpereOperato :=
        { canonicalPaschalMysteryModel.exOpereOperato with
            independentOfMinisterHoliness := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-1700 target=PaschalMysteryInSacraments target_ccc=[1128] -/
theorem refutes_donatism
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_Donatism M := by
  intro hMut
  have he := hB.efficacyAndExOpereOperatoCoherence
  have hex := he.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ExOpereOperatoLaw.isOrthodox,
    Bool.and_eq_true] at hex
  rcases hMut with hind | hright | hinv
  · rw [hex.1.2] at hind; cases hind
  · rw [hex.1.1.1.2] at hright; cases hright
  · rw [he.2.2.2.2.2.2.2.1] at hinv; cases hinv

/-! ## MUT-1701: Magical Automatism (Ignoring Recipient *Obex*) -/

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Automatism mutant (`CCC 1128`): denies that sacramental fruitfulness depends on the
recipient's moral disposition, or claims an obstructed (*obex*) recipient still receives fruit.
-/
def Mutant_Automatism (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  M.exOpereOperato.fruitsDependOnRecipientDisposition = false ∨
  ((M.toSacramentalConfig M.obexUnfruitfulEvent).recipient.freeOfMoralObstacle = false ∧
   (M.toSacramentalConfig M.obexUnfruitfulEvent).isFruitful = true)

/-- Counterfeit witness proving `Mutant_Automatism` is satisfiable without `Body`. -/
theorem counterfeit_automatism :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel, Mutant_Automatism M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with
      exOpereOperato :=
        { canonicalPaschalMysteryModel.exOpereOperato with
            fruitsDependOnRecipientDisposition := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-1701 target=PaschalMysteryInSacraments target_ccc=[1128] -/
theorem refutes_automatism
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_Automatism M := by
  intro hMut
  have he := hB.efficacyAndExOpereOperatoCoherence
  have hex := he.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ExOpereOperatoLaw.isOrthodox,
    Bool.and_eq_true] at hex
  rcases hMut with hdep | ⟨_, hfr⟩
  · rw [hex.2] at hdep; cases hdep
  · rw [he.2.2.2.2.2.2.2.2.2.2.1] at hfr; cases hfr

/-! ## MUT-1702: Arbitrary Sacrament Count & Invention -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
Arbitrary-count mutant (`CCC 1113, 1114, 1117`): alters the sacrament count away from seven,
allows the Church to invent new sacraments, or denies Christ's institution of a sacrament.
-/
def Mutant_ArbitrarySacramentCount (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  M.liturgicalCenter.enumeratedCount ≠ 7 ∨
  M.discernment.inventsNewSacraments = true ∨
  ∃ s : SacramentKind, M.institutedByChrist s = false

/-- Counterfeit witness proving `Mutant_ArbitrarySacramentCount` is satisfiable without `Body`. -/
theorem counterfeit_arbitrary_sacrament_count :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_ArbitrarySacramentCount M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with
      liturgicalCenter :=
        { canonicalPaschalMysteryModel.liturgicalCenter with enumeratedCount := 8 }
      discernment :=
        { canonicalPaschalMysteryModel.discernment with inventsNewSacraments := true } },
   Or.inl (by decide)⟩

/-- @mutant id=MUT-1702 target=PaschalMysteryInSacraments target_ccc=[1113,1114,1117] -/
theorem refutes_arbitrary_sacrament_count
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_ArbitrarySacramentCount M := by
  intro hMut
  have hst := canonical_stewardship_forbids_invention hB
  rcases hMut with hcnt | hinv | ⟨s, hno⟩
  · exact hcnt hst.2.2
  · rw [hst.1] at hinv; cases hinv
  · rw [hB.institutionAndDiscernmentCoherence.2.2.1 s] at hno; cases hno

/-! ## MUT-1703: Rebaptism & Character Erasure -/

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Character-erasure / rebaptism mutant (`CCC 1121`): allows the baptismal character to expire
or be repeated, or falsely assigns a permanent character to the Eucharist.
-/
def Mutant_RebaptismCharacterErasure (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  (M.characterOf .baptism).remainsForever = false ∨
  (M.characterOf .baptism).repeatable = true ∨
  (M.characterOf .eucharist).hasCharacter = true

/-- Counterfeit witness proving `Mutant_RebaptismCharacterErasure` is satisfiable without `Body`. -/
theorem counterfeit_rebaptism_character_erasure :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_RebaptismCharacterErasure M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with
      characterOf := fun s =>
        if s == .baptism then
          { mkCanonicalCharacterState .baptism with remainsForever := false, repeatable := true }
        else mkCanonicalCharacterState s },
   Or.inl rfl⟩

/-- @mutant id=MUT-1703 target=PaschalMysteryInSacraments target_ccc=[1121] -/
theorem refutes_rebaptism_character_erasure
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_RebaptismCharacterErasure M := by
  intro hMut
  have hbap := canonical_character_exact_iff_kernel hB .baptism
  have hbapCh : (M.characterOf .baptism).hasCharacter = true := hbap.1.mpr (Or.inl rfl)
  have hbapProps := hbap.2 hbapCh
  rcases hMut with hrem | hrep | heuch
  · rw [hbapProps.1] at hrem; cases hrem
  · rw [hbapProps.2] at hrep; cases hrep
  · have heuchSub := (canonical_character_exact_iff_kernel hB .eucharist).1.mp heuch
    rcases heuchSub with h | h | h <;> cases h

/-! ## MUT-1704: Priesthood Collapse -/

/--
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
Priesthood-collapse mutant (`CCC 1119, 1120`): collapses common and ordained priesthood by
deriving ordained ministry directly from Baptism, letting ordained ministry replace baptismal
priesthood, or positing an ordained minister lacking baptismal priesthood.
-/
def Mutant_PriesthoodCollapse (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  M.ordainedEnabledBy .baptism = true ∨
  M.ministerialBond.replacesBaptismalPriesthood = true ∨
  (∃ p : M.Person, M.hasOrdainedPriesthood p ∧ ¬ M.hasBaptismalPriesthood p)

/-- Counterfeit witness proving `Mutant_PriesthoodCollapse` is satisfiable without `Body`. -/
theorem counterfeit_priesthood_collapse :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_PriesthoodCollapse M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with ordainedEnabledBy := fun _ => true },
   Or.inl rfl⟩

/-- @mutant id=MUT-1704 target=PaschalMysteryInSacraments target_ccc=[1119,1120] -/
theorem refutes_priesthood_collapse
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_PriesthoodCollapse M := by
  intro hMut
  have hp := hB.ecclesialAndPriesthoodCoherence
  have hmb := hp.2.2.2.2.2.2.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.MinisterialServiceBond.isCanonical,
    Bool.and_eq_true, Bool.not_eq_true'] at hmb
  rcases hMut with hord | hrepl | ⟨p, ho, hnobap⟩
  · rw [hp.2.2.2.2.2.1] at hord; cases hord
  · rw [hmb.2] at hrepl; cases hrepl
  · exact hnobap (hp.2.2.2.2.2.2.1 p ho)

/-! ## MUT-1705: Liturgical Arbitrariness & *Lex Orandi* Divergence -/

/--
@provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
Liturgical-arbitrariness mutant (`CCC 1124, 1125`): permits arbitrary rite manipulation,
grants an individual minister adaptation authority, or detaches liturgical confession from
the apostolic deposit.
-/
def Mutant_LiturgicalArbitrariness (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  (∃ a r, M.mayModifyRiteArbitrarily a r = true) ∨
  (∃ r, M.modificationFollowsObedienceAndReverence .individualMinister r = true) ∨
  M.liturgicalConfession ≠ M.apostolicDeposit

/-- Counterfeit witness proving `Mutant_LiturgicalArbitrariness` is satisfiable without `Body`. -/
theorem counterfeit_liturgical_arbitrariness :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_LiturgicalArbitrariness M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with mayModifyRiteArbitrarily := fun _ _ => true },
   Or.inl ⟨.individualMinister, .apostolicRite, rfl⟩⟩

/-- @mutant id=MUT-1705 target=PaschalMysteryInSacraments target_ccc=[1124,1125] -/
theorem refutes_liturgical_arbitrariness
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_LiturgicalArbitrariness M := by
  intro hMut
  rcases hMut with ⟨a, r, harb⟩ | ⟨r, hind⟩ | hlex
  · have hno := (canonical_rite_modification_guardrails hB a r).1
    rw [hno] at harb; cases harb
  · have hsup := (canonical_rite_modification_guardrails hB .individualMinister r).2 hind
    cases hsup
  · exact hlex hB.faithLexOrandiCoherence.2.2.1

/-! ## MUT-1706: Missing Church Intention -/

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Missing-Church-intention mutant (`CCC 1128`): asserts sacramental efficacy does not depend
on the Church's ministerial intention, or strips ecclesial intention from the minister's act.
-/
def Mutant_MissingChurchIntention (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  M.exOpereOperato.dependsOnChurchIntention = false ∨
  (M.toKernelAct M.vaingloriousMinisterAct).intention.voluntary.satisfiesChurchIntention = false

/-- Counterfeit witness proving `Mutant_MissingChurchIntention` is satisfiable without `Body`. -/
theorem counterfeit_missing_church_intention :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_MissingChurchIntention M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with
      exOpereOperato :=
        { canonicalPaschalMysteryModel.exOpereOperato with
            dependsOnChurchIntention := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-1706 target=PaschalMysteryInSacraments target_ccc=[1128] -/
theorem refutes_missing_church_intention
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_MissingChurchIntention M := by
  intro hMut
  have he := hB.efficacyAndExOpereOperatoCoherence
  have hex := he.2.1
  simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.ExOpereOperatoLaw.isOrthodox,
    Bool.and_eq_true] at hex
  rcases hMut with hdep | hsat
  · rw [hex.1.1.2] at hdep; cases hdep
  · rw [he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hsat; cases hsat

/-! ## MUT-1707: Rigorism Denying Extraordinary Mercy -/

/--
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
Rigorism mutant (`CCC 1129`): asserts God is bound strictly to visible rites, denying
extraordinary baptismal fruits outside the sacrament.
-/
def Mutant_RigorismDeniesExtraordinaryMercy (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  M.extraordinaryWitness.divineFreedomNotBound = false ∨
  M.extraordinaryWitness.confersFruitsOfBaptism = false ∨
  ∃ s : SacramentKind, (M.graceProfileOf s).respectsGodsFreedomOutsideRite = false

/-- Counterfeit witness proving `Mutant_RigorismDeniesExtraordinaryMercy` is satisfiable without `Body`. -/
theorem counterfeit_rigorism_denies_extraordinary_mercy :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_RigorismDeniesExtraordinaryMercy M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with
      extraordinaryWitness :=
        { canonicalPaschalMysteryModel.extraordinaryWitness with
            divineFreedomNotBound := false } },
   Or.inl rfl⟩

/-- @mutant id=MUT-1707 target=PaschalMysteryInSacraments target_ccc=[1129] -/
theorem refutes_rigorism_denies_extraordinary_mercy
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_RigorismDeniesExtraordinaryMercy M := by
  intro hMut
  have hs := hB.salvationNecessityCoherence
  have hext := hs.2.2.1
  simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hext
  rcases hMut with hfree | hfruits | ⟨s, hgp⟩
  · rw [hext.2] at hfree; cases hfree
  · rw [hext.1.1.2] at hfruits; cases hfruits
  · have hgs := (hs.2.1 s).1
    simp only [FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments.SacramentalGraceProfile.isCanonical,
      Bool.and_eq_true] at hgs
    rw [hgs.2] at hgp; cases hgp

/-! ## MUT-1708: Temporal-Axis Collapse -/

/--
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Temporal-axis collapse mutant (`CCC 1130`): identifies two distinct Thomistic temporal sign
axes (past Passion, present grace, future glory) or removes eschatological duration until
the Parousia.
-/
def Mutant_TemporalAxisCollapse (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  M.commemoratesPassion = M.demonstratesGrace ∨
  M.demonstratesGrace = M.prefiguresFutureGlory ∨
  M.commemoratesPassion = M.prefiguresFutureGlory ∨
  M.celebratedUntilParousia = false

/-- Counterfeit witness proving `Mutant_TemporalAxisCollapse` is satisfiable without `Body`. -/
theorem counterfeit_temporal_axis_collapse :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_TemporalAxisCollapse M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with demonstratesGrace := .commemorativePastPassion },
   Or.inl rfl⟩

/-- @mutant id=MUT-1708 target=PaschalMysteryInSacraments target_ccc=[1130] -/
theorem refutes_temporal_axis_collapse
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_TemporalAxisCollapse M := by
  intro hMut
  have hdist := canonical_threefold_sign_axes_distinct hB
  rcases hMut with h1 | h2 | h3 | hpar
  · exact hdist.1 h1
  · exact hdist.2.1 h2
  · exact hdist.2.2 h3
  · rw [hB.eschatologicalSignCoherence.1] at hpar; cases hpar

/-! ## MUT-1709: One-Element Paschal Collapse -/

/--
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
Structural collapse mutant (`CCC 1115, 1116, 1119`): collapses `PaschalMysteryCarrier` to a
subsingleton (`Unit`), equates the two Paschal elements, merges public ministry with the
ecclesial mystery, or collapses lay and ordained witness persons.
-/
def Mutant_OneElementPaschalCollapse (M : CanonicalPaschalMysteryInSacramentsModel) : Prop :=
  Subsingleton M.PaschalMysteryCarrier ∨
  M.paschalElementA = M.paschalElementB ∨
  M.earthlyPublic = M.ecclesialMystery ∨
  M.witnessLay = M.witnessOrdained

/-- Counterfeit witness proving `Mutant_OneElementPaschalCollapse` is satisfiable without `Body`. -/
theorem counterfeit_one_element_paschal_collapse :
    ∃ M_heretic : CanonicalPaschalMysteryInSacramentsModel,
      Mutant_OneElementPaschalCollapse M_heretic :=
  ⟨{ canonicalPaschalMysteryModel with
      PaschalMysteryCarrier := Unit
      paschalElementA := ()
      paschalElementB := () },
   Or.inl inferInstance⟩

/-- @mutant id=MUT-1709 target=PaschalMysteryInSacraments target_ccc=[1115,1116,1119] -/
theorem refutes_one_element_paschal_collapse
    (M : CanonicalPaschalMysteryInSacramentsModel)
    (hB : CanonicalPaschalMysteryInSacramentsBody M) :
    ¬ Mutant_OneElementPaschalCollapse M := by
  intro hMut
  rcases hMut with hsub | helem | hphase | hwit
  · exact hB.sharedOntologyCoherence.2.2.2.2.2.2.2.2 (@Subsingleton.elim _ hsub _ _)
  · exact hB.sharedOntologyCoherence.2.2.2.2.2.2.2.2 helem
  · exact hB.paschalFoundationCoherence.2.2.1 hphase
  · exact hB.ecclesialAndPriesthoodCoherence.2.2.2.2.2.2.2.2.2.1 hwit

end FormalCCC.Mutants.Pillar2.PaschalMysteryInSacraments
