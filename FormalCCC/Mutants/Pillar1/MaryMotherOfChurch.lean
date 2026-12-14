import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar1.MaryMotherOfChurch
import FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_29_MaryMotherOfChurch`
(`CCC 963..975`, Tier 2, `inBriefBlock_30`):
- Nestorian *Theotokos* Denial, Immaculate Conception & Assumption Denial (`CCC 963, 966`)
- Additive Creaturely Mediation & Pelagian Grace-Fiat Collapse (`CCC 968..970`)
- Marian Adoration Confusion, Trinitarian Subordination & Feast Eucharist Failure (`CCC 971`)
- `R4_PASTORAL` Anchor Violation, Typus & Eschatological Sign Denial (`CCC 964..965, 967, 971..972`)
- One-Element Domain & Taxonomy Collapse (`CCC 963, 967, 970..971`)

Each counter-position (`MUT-1580 .. MUT-1584`, within reserved `MUT-1580..1599`)
is formalized over `CanonicalMaryMotherOfChurchModel` and positively refuted under
`CanonicalMaryMotherOfChurchBody M` with zero gaps and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.MaryMotherOfChurch

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.MaryMotherOfChurch
  (MarianPastoralGenre MarianEcclesialTitle MediationMode ChristianWorshipMode)
open FormalCCC.Adjudicated.Pillar1.MaryMotherOfChurch

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=966 span=0..717 register=R1_ONTOLOGY
Nestorian *Theotokos* denial, immaculate-preservation denial, and anti-Assumption
mutant (`CCC 963, 966`): severs `christology.natureOwner` from the Son, strips
corporeal humanity, denies any of the five `MarianEcclesialTitle`s, rejects Mary's
immaculate immunity against propagated original sin, or denies bodily Assumption
and general resurrection anticipation.
-/
def Mutant_NestorianOrTheotokosAndAssumptionDenial
    (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  M.christology.natureOwner M.christology.humanNature ≠ M.christology.trinity.son ∨
  M.christology.natureOwner M.christology.divineNature ≠
    M.christology.natureOwner M.christology.humanNature ∨
  M.christology.humanSpec.trueCorporealFlesh = false ∨
  (∃ t : MarianEcclesialTitle, ¬ M.titleHeld t) ∨
  M.ordinaryOriginalSin.transmittedByPropagation = false ∨
  ¬ M.immaculatelyPreservedFromOriginalSinStain ∨
  ¬ M.earthlyLifeCompletedTakenUpBodyAndSoul ∨
  ¬ M.exaltedAsQueenConformedToConquerorSon ∨
  M.eschatology.bodilyResurrectionAllDead = false ∨
  M.eschatology.soulReunitedWithOwnBody = false

/-- @mutant id=MUT-1580 target=NestorianOrTheotokosAndAssumptionDenial target_ccc=[963,966] -/
theorem refutes_nestorian_or_theotokos_and_assumption_denial
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    ¬ Mutant_NestorianOrTheotokosAndAssumptionDenial M := by
  intro hMut
  have hMed := adjudicated_mary_mediation_worship_and_christology M hBody false
  have hImm := adjudicated_mary_immaculate_and_assumption_coherence M hBody
  rcases hBody.christologyEcclesialAndAssumption with
    ⟨_, hhumSon, _, _, hflesh, _, _, htit, _, _, _, hprop, _, _, hbody, hexalt, _⟩
  have hdivSon : M.christology.natureOwner M.christology.divineNature = M.christology.trinity.son :=
    M.christology.divineNatureOwnedBySon
  rcases hMut with
    hs | hdiv | hfl | ⟨t, hnt⟩ | hpr | him | hbo | hex | hres | hreu
  · exact hs hMed.2.1.2.1
  · exact hdiv (hdivSon.trans hhumSon.symm)
  · rw [hflesh] at hfl; cases hfl
  · exact hnt (htit t)
  · rw [hprop] at hpr; cases hpr
  · exact him hImm.2.2.1
  · exact hbo hbody
  · exact hex hexalt
  · rw [hImm.2.2.2.2.2.1] at hres; cases hres
  · rw [hImm.2.2.2.2.2.2.1] at hreu; cases hreu

/--
@provenance ccc_id=968 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=969 span=0..514 register=R1_ONTOLOGY
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
Additive creaturely mediation and Pelagian grace-fiat mutant (`CCC 968..970`):
grants `isSoleAutonomousMediator` to Mary or another creature, denies Christ's
sole autonomous mediation, breaks `AnalogicalBridge` purification, strips Marian
faith/hope/charity or graced cooperation, or claims Marian influence diminishes
Christ's unique mediation.
-/
def Mutant_AdditiveMediationOrPelagianFiat
    (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  ¬ M.isSoleAutonomousMediator M.christRedeemerEntity ∨
  M.isSoleAutonomousMediator M.maryCreatureEntity ∨
  (∃ e : M.analogical.Entity, M.analogical.isCreature e ∧ M.isSoleAutonomousMediator e) ∨
  M.mediationBridge.predicate.isProperlyPurified = false ∨
  M.marianGraceLife.faith = false ∨
  M.marianGraceLife.charity = false ∨
  M.marianFreedom.isAuthenticExercise = false ∨
  M.marianCooperation.isAuthenticMerit = false ∨
  ¬ M.salutaryInfluenceDrawsAllPowerFromChristMerits ∨
  ¬ M.neitherObscuresNorDiminishesUniqueMediation ∨
  (∃ m : MediationMode, ¬ M.mediationModeValid m)

/-- @mutant id=MUT-1581 target=AdditiveMediationOrPelagianFiat target_ccc=[968,969,970] -/
theorem refutes_additive_mediation_or_pelagian_fiat
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    ¬ Mutant_AdditiveMediationOrPelagianFiat M := by
  intro hMut
  have hMed := adjudicated_mary_mediation_worship_and_christology M hBody false
  rcases hBody.graceCooperationAndSubordinateMediation with
    ⟨_, hfai, _, hcha, hfree, _, _, _, hmer, _, _, _, _, _, _, _, _, _, _, _, _,
     _, hnocre, _, _, _, _, hsal, hnob, _, hmod, _⟩
  rcases hMut with
    hch | hm | ⟨e, hecr, hesol⟩ | hpur | hfa | hca | hfr | hme | hsa | hno | ⟨m, hnm⟩
  · exact hch hMed.1.2.2.1
  · exact hMed.1.2.2.2.1 hm
  · exact hnocre e hecr hesol
  · rw [hMed.1.2.2.2.2.1] at hpur; cases hpur
  · rw [hfai] at hfa; cases hfa
  · rw [hcha] at hca; cases hca
  · rw [hfree] at hfr; cases hfr
  · rw [hmer] at hme; cases hme
  · exact hsa hsal
  · exact hno hnob
  · exact hnm (hmod m)

/--
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
Marian adoration idolatry, Trinitarian subordination, and Donatist Marian-feast
Eucharist mutant (`CCC 971`): directs `.divineAdorationToTrinity` to Mary or another
creature, collapses Father/Son/Spirit or splits their divine `Ousia`, or rejects
*ex opere operato* validity of Marian feast Eucharistic celebrations.
-/
def Mutant_MarianIdolatryOrTrinitarianSubordination
    (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  M.worshipDirectedTo .divineAdorationToTrinity M.maryCreatureEntity ∨
  (∃ e : M.analogical.Entity,
    M.analogical.isCreature e ∧ M.worshipDirectedTo .divineAdorationToTrinity e) ∨
  M.trinity.father = M.trinity.son ∨
  M.trinity.son = M.trinity.holySpirit ∨
  M.trinity.ousiaOf M.trinity.father ≠ M.trinity.ousiaOf M.trinity.holySpirit ∨
  M.marianFeastEucharistCfg.isValid = false ∨
  ({ M.marianFeastEucharistCfg with
     minister := { M.marianFeastEucharistCfg.minister with isInStateOfGrace := false } }).isValid = false ∨
  ¬ M.devotionFostersEqualAdorationOfFatherSonSpirit

/-- @mutant id=MUT-1582 target=MarianIdolatryOrTrinitarianSubordination target_ccc=[971] -/
theorem refutes_marian_idolatry_or_trinitarian_subordination
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    ¬ Mutant_MarianIdolatryOrTrinitarianSubordination M := by
  intro hMut
  have hMed := adjudicated_mary_mediation_worship_and_christology M hBody false
  rcases hBody.trinitarianAdorationVsMarianDevotion with
    ⟨_, _, _, _, _, _, hnow, _, _, heval, _⟩
  rcases hBody.pastoralAnchorsIntact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfos, _⟩
  rcases hMut with
    hmw | ⟨e, hecr, hew⟩ | hfs | hsh | hous | hval | hdon | hf
  · exact hMed.2.2.2.1 hmw
  · exact hnow e hecr hew
  · exact hMed.2.2.2.2.2.1 hfs
  · exact hMed.2.2.2.2.2.2.1 hsh
  · exact hous hMed.2.2.2.2.1
  · rw [heval] at hval; cases hval
  · rw [hMed.2.2.2.2.2.2.2] at hdon; cases hdon
  · exact hf hfos

/--
@provenance ccc_id=964 span=0..805 register=R4_PASTORAL
@provenance ccc_id=965 span=0..262 register=R4_PASTORAL
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
@provenance ccc_id=972 span=0..804 register=R4_PASTORAL
Marian `R4_PASTORAL` anchor, typus, and eschatological-sign denial mutant
(`CCC 964, 965, 967, 971, 972`): corrupts any of the `5` `PastoralAnchor` IDs or
secondary registers (including `971`'s `.R2_SACRAMENTAL`), or denies Calvary faith
pilgrimage, Pentecost upper-room supplication, ecclesial *typus*, or eschatological
sign of hope.
-/
def Mutant_MarianPastoralAndEschatologicalDenial
    (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  M.pa964.node.cccId ≠ 964 ∨
  M.pa965.node.cccId ≠ 965 ∨
  M.pa967.node.cccId ≠ 967 ∨
  M.pa971.node.cccId ≠ 971 ∨
  M.pa972.node.cccId ≠ 972 ∨
  M.pa971.node.secondaryRegisters.contains .R2_SACRAMENTAL = false ∨
  M.pa964.node.secondaryRegisters.contains .R1_ONTOLOGY = false ∨
  ¬ M.inseparableUnionFromConceptionToCross ∨
  ¬ M.upperRoomPrayerForOvershadowingSpirit ∨
  ¬ M.preeminentUniqueMemberAndTypusOfChurch ∨
  ¬ M.eschatologicalImageAndBeginningOfPerfectedChurch ∨
  ¬ M.shinesAsCertainHopeAndComfortToPilgrims

/-- @mutant id=MUT-1583 target=MarianPastoralAndEschatologicalDenial target_ccc=[964,965,967,971,972] -/
theorem refutes_marian_pastoral_and_eschatological_denial
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    ¬ Mutant_MarianPastoralAndEschatologicalDenial M := by
  intro hMut
  rcases hBody.pastoralAnchorsIntact with
    ⟨h64, _, ho64, h65, _, _, h67, _, _, h71, _, _, hs71, h72, _, _,
     huni, _, _, _, hupp, _, htyp, _, _, _, _, _, _, hesc, hshi⟩
  rcases hMut with
    c64 | c65 | c67 | c71 | c72 | sr71 | so64 | h1 | h2 | h3 | h4 | h5
  · exact c64 h64
  · exact c65 h65
  · exact c67 h67
  · exact c71 h71
  · exact c72 h72
  · rw [hs71] at sr71; cases sr71
  · rw [ho64] at so64; cases so64
  · exact h1 huni
  · exact h2 hupp
  · exact h3 htyp
  · exact h4 hesc
  · exact h5 hshi

/--
@provenance ccc_id=963 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=967 span=0..317 register=R4_PASTORAL
@provenance ccc_id=970 span=0..743 register=R1_ONTOLOGY
@provenance ccc_id=971 span=0..720 register=R4_PASTORAL
One-element domain and taxonomy collapse mutant (`CCC 963, 967, 970..971`):
collapses `M.analogical.Entity`, `M.christology.Nature`, `M.trinity.DivineHypostasis`,
`MarianEcclesialTitle`, `MediationMode`, `ChristianWorshipMode`, or
`MarianPastoralGenre` to singletons.
-/
def Mutant_OneElementMarianCollapse (M : CanonicalMaryMotherOfChurchModel) : Prop :=
  (∀ e1 e2 : M.analogical.Entity, e1 = e2) ∨
  (∀ n1 n2 : M.christology.Nature, n1 = n2) ∨
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2) ∨
  (∀ t1 t2 : MarianEcclesialTitle, t1 = t2) ∨
  (∀ m1 m2 : MediationMode, m1 = m2) ∨
  (∀ w1 w2 : ChristianWorshipMode, w1 = w2) ∨
  (∀ g1 g2 : MarianPastoralGenre, g1 = g2)

/-- @mutant id=MUT-1584 target=OneElementMarianCollapse target_ccc=[963,967,970,971] -/
theorem refutes_one_element_marian_collapse
    (M : CanonicalMaryMotherOfChurchModel) (hBody : CanonicalMaryMotherOfChurchBody M) :
    ¬ Mutant_OneElementMarianCollapse M := by
  intro hMut
  have hMed := adjudicated_mary_mediation_worship_and_christology M hBody false
  rcases hMut with hent | hnat | hhyp | htit | hmod | hwor | hgen
  · exact hMed.1.1 (hent M.christRedeemerEntity M.maryCreatureEntity)
  · exact hMed.2.1.1 (hnat M.christology.divineNature M.christology.humanNature)
  · exact hMed.2.2.2.2.2.1 (hhyp M.trinity.father M.trinity.son)
  · cases (htit .motherOfGod .motherOfTheChurch)
  · cases (hmod .christUniquePrimaryMediation .marianSubordinateParticipatedCooperation)
  · cases (hwor .divineAdorationToTrinity .specialMarianDevotion)
  · cases (hgen .calvaryFaithPilgrimage .eschatologicalSignOfHope)

end FormalCCC.Mutants.Pillar1.MaryMotherOfChurch
