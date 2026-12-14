import FormalCCC.Kernel
import FormalCCC.BlindA.Pillar1.Prologue
import FormalCCC.Adjudicated.Pillar1.Prologue

/-!
Adversarial Red-Team Mutant Suite for `P1_01_Prologue` (`CCC 1..25`):
- Anti-Economy / Gnostic Creation & Sacramental Collapse (`CCC 1, 14, 15`)
- Pelagian Self-Salvation & Freedom-Coercion (`CCC 1, 3, 16`)
- One-Element Domain & Pastoral-Anchor Collapse (`CCC 1, 2, 4..13, 14, 17..25`)
- Anti-Apostolic Fideism & Ecclesial Deposit Denial (`CCC 2, 3, 14`)

Each counter-position (`MUT-1020 .. MUT-1023`, within reserved `MUT-1020..1039`)
is encoded over `CanonicalPrologueModel` and positively refuted under
`CanonicalPrologueBody M` with zero `sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.Prologue

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.Prologue (CatecheticalPillar)
open FormalCCC.Adjudicated.Pillar1.Prologue

/--
@provenance ccc_id=1 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=14 span=234..616 register=R1_ONTOLOGY
@provenance ccc_id=15 span=0..257 register=R2_SACRAMENTAL
Anti-Economy / Gnostic collapse mutant (`CCC 1, 14, 15`): collapses Creator and
creature, denies *ex nihilo* creation or providential sustenance without violating
freedom, rejects divine infinity/simplicity/eternity, denies the Son's redemptive
mission, or denies sacramental mediation in the liturgy.
-/
def Mutant_AntiEconomyGnosticCollapse (M : CanonicalPrologueModel) : Prop :=
  DomainSubject.divine M.creator = DomainSubject.creature M.creatureProfile ∨
  M.creationAct.exNihilo = false ∨
  M.creationAct.sustainsInBeing = false ∨
  M.creationAct.movesWithoutViolatingFreedom = false ∨
  M.creator.isInfinite = false ∨
  M.creator.isSimple = false ∨
  M.creator.isEternal = false ∨
  M.sonSentAsRedeemerInFullnessOfTime = false ∨
  M.salvationAccomplishedOnceForAll = false ∨
  M.madePresentInSacredLiturgy = false ∨
  (∃ k : SacramentKind, ¬ M.sacramentMediatesSalvation k)

/-- @mutant id=MUT-1020 target=AntiEconomyGnosticCollapse target_ccc=[1,14,15] -/
theorem refutes_anti_economy_gnostic_collapse
    (M : CanonicalPrologueModel) (hBody : CanonicalPrologueBody M) :
    ¬ Mutant_AntiEconomyGnosticCollapse M := by
  intro hMut
  have hAnti := adjudicated_prologue_triune_non_collapse M hBody
  rcases hMut with hcol | hex | hsust | hfree | hinf | hsimp | hetern | hson | honce | hlit | ⟨k, hnosac⟩
  · exact hAnti.2.2.2.2 hcol
  · rw [hBody.freeCreationFromSheerGoodness.2.1] at hex; cases hex
  · rw [hBody.freeCreationFromSheerGoodness.2.2.1] at hsust; cases hsust
  · rw [hBody.freeCreationFromSheerGoodness.2.2.2] at hfree; cases hfree
  · rw [hBody.creatorBlessedAndInfinite.1] at hinf; cases hinf
  · rw [hBody.creatorBlessedAndInfinite.2.1] at hsimp; cases hsimp
  · rw [hBody.creatorBlessedAndInfinite.2.2] at hetern; cases hetern
  · rw [hBody.coreFlagsHold.1] at hson; cases hson
  · rw [hBody.coreFlagsHold.2.2.2.2.1] at honce; cases honce
  · rw [hBody.coreFlagsHold.2.2.2.2.2.2.1] at hlit; cases hlit
  · exact hnosac (hBody.allSevenSacramentsMakePresent k)

/--
@provenance ccc_id=1 span=251..613 register=R1_ONTOLOGY
@provenance ccc_id=3 span=0..437 register=R1_ONTOLOGY
@provenance ccc_id=16 span=0..343 register=R3_DEONTIC
Pelagian self-salvation and anti-synergy mutant (`CCC 1, 3, 16`): asserts authentic
merit obtains without gratuitous grace or free consent, denies beatitude as the
final end of human beings or twofold charity in the Decalogue, denies universal
calling or gathering of sin-divided humanity, or rejects fourfold catechetical
transmission under grace-empowered authentic freedom.
-/
def Mutant_PelagianSelfSalvationPrologue (M : CanonicalPrologueModel) : Prop :=
  (∃ c : GraceFreeWillCooperation, c.isAuthenticMerit = true ∧
    (c.grace.gratuitouslyGiven = false ∨
     c.freedom.freeConsent = false ∨
     ¬ M.rightConductCooperation c)) ∨
  M.beatitudeIsFinalEndOfImagoDei = false ∨
  M.twofoldCharitySpecifiedInDecalogue = false ∨
  (∃ h : M.HumanSubject, M.isHuman h ∧ ¬ M.calledToSeekKnowLove h) ∨
  (∃ h : M.HumanSubject, M.isHuman h ∧ M.dividedBySin h ∧ ¬ M.gatheredIntoChurchUnity h) ∨
  (∃ (m : M.FaithfulMember) (f : HumanFreedom) (g : GraceGift) (p : CatecheticalPillar),
    M.welcomesCallInGrace m f g ∧
    f.isAuthenticExercise = true ∧
    f.cooperatingWithGrace = true ∧
    g.gratuitouslyGiven = true ∧
    ¬ M.transmitsFaithBy m p)

/-- @mutant id=MUT-1021 target=PelagianSelfSalvationPrologue target_ccc=[1,3,16] -/
theorem refutes_pelagian_self_salvation_prologue
    (M : CanonicalPrologueModel) (hBody : CanonicalPrologueBody M) :
    ¬ Mutant_PelagianSelfSalvationPrologue M := by
  intro hMut
  rcases hMut with ⟨c, hmer, hbad⟩ | hbeat | hchar | ⟨h, hhum, hnocall⟩ | ⟨h, hhum, hdiv, hnogath⟩ |
    ⟨m, f, g, p, hwel, hauth, hcoop, hgrat, hnotrans⟩
  · have hord := hBody.freedomLawGraceOrder c hmer
    rcases hbad with hng | hnf | hnor
    · rw [hord.2.1] at hng; cases hng
    · rw [hord.2.2] at hnf; cases hnf
    · exact hnor hord.1
  · rw [hBody.coreFlagsHold.2.2.2.2.2.2.2.1] at hbeat; cases hbeat
  · rw [hBody.coreFlagsHold.2.2.2.2.2.2.2.2] at hchar; cases hchar
  · exact hnocall (hBody.universalDivineDrawingNear h hhum)
  · exact hnogath (hBody.gatheringSinScatteredIntoChurch h hhum hdiv)
  · exact hnotrans
      (hBody.graceEmpoweredResponseUrgesFourfoldTransmission m f g hwel hauth hcoop hgrat p)

/--
@provenance ccc_id=1 span=0..613 register=R1_ONTOLOGY
@provenance ccc_id=2 span=106..230 register=R1_ONTOLOGY
@provenance ccc_id=4 span=0..289 register=R4_PASTORAL
@provenance ccc_id=14 span=234..616 register=R1_ONTOLOGY
@provenance ccc_id=24 span=0..1060 register=R4_PASTORAL
One-element domain and pastoral-anchor collapse mutant (`CCC 1, 2, 4..25`): collapses
the three Divine Hypostases to a singleton (`∀ x y, x = y`), collapses Son and Spirit,
collapses catechetical pillars or sacraments to singletons, or drops any of the 19
`R4_PASTORAL` structural anchors or `CCC 24` receptive disposition.
-/
def Mutant_OneElementPrologueCollapse (M : CanonicalPrologueModel) : Prop :=
  (∀ x y : M.trinity.DivineHypostasis, x = y) ∨
  M.trinity.son = M.trinity.holySpirit ∨
  (∀ p1 p2 : CatecheticalPillar, p1 = p2) ∨
  (∀ k1 k2 : SacramentKind, k1 = k2) ∨
  M.pastoralAnchors.length ≠ 19 ∨
  M.liturgicalAnchor24.disposesToOpenReception = false

/-- @mutant id=MUT-1022 target=OneElementPrologueCollapse target_ccc=[1,2,4,14,24] -/
theorem refutes_one_element_prologue_collapse
    (M : CanonicalPrologueModel) (hBody : CanonicalPrologueBody M) :
    ¬ Mutant_OneElementPrologueCollapse M := by
  intro hMut
  have hTri := adjudicated_prologue_triune_non_collapse M hBody
  rcases hMut with hhyp | hss | hpil | hsac | hlen | hlit24
  · exact hTri.1 (hhyp M.trinity.father M.trinity.son)
  · exact hTri.2.1 hss
  · have hEq := hpil .creedProfession .liturgySacraments
    cases hEq
  · have hEq := hsac .baptism .eucharist
    cases hEq
  · exact hlen hBody.pastoralAnchorsIntact.1
  · rw [hBody.pastoralAnchorsIntact.2.2.2.2] at hlit24; cases hlit24

/--
@provenance ccc_id=2 span=0..554 register=R1_ONTOLOGY
@provenance ccc_id=3 span=202..282 register=R1_ONTOLOGY
@provenance ccc_id=14 span=0..616 register=R1_ONTOLOGY
Anti-apostolic and anti-creedal mutant (`CCC 2, 3, 14`): asserts an Apostle fails
the Great Commission, a Successor fails to guard the apostolic deposit, a believer
incorporated by faith and baptism rejects baptismal confession, or the Spirit fails
to sanctify within the Church.
-/
def Mutant_AntiApostolicDepositPrologue (M : CanonicalPrologueModel) : Prop :=
  (∃ a : M.Apostle,
    ¬ M.proclaimsGospelEverywhere a ∨
    ¬ M.baptizesInTriuneName a ∨
    ¬ M.teachesCommandments a) ∨
  (∃ s : M.Successor, ¬ M.guardsApostolicDeposit s) ∨
  (∃ b : M.Believer, M.belongsViaFaithAndBaptism b ∧ ¬ M.confessesBaptismalFaith b) ∨
  M.lordWorksWithAndConfirmsPreaching = false ∨
  M.spiritSanctifierWithinHolyChurch = false

/-- @mutant id=MUT-1023 target=AntiApostolicDepositPrologue target_ccc=[2,3,14] -/
theorem refutes_anti_apostolic_deposit_prologue
    (M : CanonicalPrologueModel) (hBody : CanonicalPrologueBody M) :
    ¬ Mutant_AntiApostolicDepositPrologue M := by
  intro hMut
  rcases hMut with ⟨a, hbad⟩ | ⟨s, hnosuc⟩ | ⟨b, hbel, hnoc⟩ | hconf | hsp
  · have hcomm := hBody.apostolicGreatCommission a
    rcases hbad with h1 | h2 | h3
    · exact h1 hcomm.1
    · exact h2 hcomm.2.1
    · exact h3 hcomm.2.2
  · exact hnosuc (hBody.successorsGuardApostolicTreasure s)
  · exact hnoc (hBody.baptismalBelongingRequiresConfession b hbel)
  · rw [hBody.coreFlagsHold.2.1] at hconf; cases hconf
  · rw [hBody.coreFlagsHold.2.2.2.1] at hsp; cases hsp

end FormalCCC.Mutants.Pillar1.Prologue
