import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar1.VirginBirth
import FormalCCC.BlindB.Pillar1.VirginBirth
import FormalCCC.Adjudicated.Pillar1.VirginBirth

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_17_VirginBirth`
(`CCC 484..511`, Tier 1, `inBriefBlock_15`):
- Adoptionist / Nestorian Division & *Theotokos* Denial (`CCC 484, 485, 495, 496, 503`)
- Virginal Conception & Perpetual Virginity Denial (`CCC 496, 499, 500`)
- Immaculate Conception, Grace Cooperation & Free Fiat Denial (`CCC 490..494`)
- Ecclesial Archetype, Baptismal Rebirth & `R4_PASTORAL` Anchor Denial (`CCC 489, 501, 507`)
- One-Element Domain & Carrier Collapse (`CCC 485, 489, 496, 499..502`)

Each counter-position (`MUT-1340 .. MUT-1344`, within reserved `MUT-1340..1359`)
is formalized over `CanonicalVirginBirthModel` and positively refuted under
`CanonicalVirginBirthBody M` with zero `sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.VirginBirth

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.VirginBirth
  (ChristAnointingWitnessStage MarianVirginalStage VirginalFittingnessAxis)
open FormalCCC.BlindB.Pillar1.VirginBirth
  (OldCovenantMarianFigure MarianGracePrivilege PerpetualVirginityPhase
   VirginBirthFittingnessAxis)
open FormalCCC.Adjudicated.Pillar1.VirginBirth

/--
@provenance ccc_id=484 span=0..372 register=R1_ONTOLOGY
@provenance ccc_id=485 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=495 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=503 span=0..344 register=R1_ONTOLOGY
Adoptionism, Nestorianism, Docetism, and *Theotokos* denial mutant
(`CCC 484, 485, 495, 496, 503`): divides divine and human nature ownership,
denies Mary's title as Mother of God, denies the Son's divine essence or
corporeal rational humanity, or attributes Christ's conception to earthly seed.
-/
def Mutant_AdoptionismAndTheotokosDenial (M : CanonicalVirginBirthModel) : Prop :=
  M.union.natureOwner M.union.divineNature ≠ M.union.natureOwner M.union.humanNature ∨
  M.union.natureOwner M.union.humanNature ≠ M.union.trinity.son ∨
  M.union.trinity.ousiaOf M.union.trinity.son ≠ M.union.trinity.ousiaOf M.union.trinity.father ∨
  ¬ M.maryTrulyMotherOfGodTheotokos ∨
  M.union.humanSpec.trueCorporealFlesh = false ∨
  M.union.humanSpec.assumedRationalSoul = false ∨
  M.eternalDivineFather = M.earthlyHumanSeed ∨
  ¬ M.conceivedSolelyBySpiritWithoutHumanSeed ∨
  ¬ M.soleDivineFatherhoodAndSonInBothNatures

/-- @mutant id=MUT-1340 target=AdoptionismAndTheotokosDenial target_ccc=[484,485,495,496,503] -/
theorem refutes_adoptionism_and_theotokos_denial
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    ¬ Mutant_AdoptionismAndTheotokosDenial M := by
  intro hMut
  have hTheo := adjudicated_virginBirth_theotokos_and_anti_docetism M hBody
  have hTv := hBody.theotokosAndPerpetualVirginity
  rcases hMut with hdiv | hson | hous | hmt | hflesh | hsoul | hpat | hseed | hsole
  · exact hdiv hTheo.2.2.2.1
  · exact hson hTheo.2.2.2.2.1
  · exact hous hTheo.2.2.1
  · exact hmt hTv.2.2.1
  · rw [hTheo.2.2.2.2.2.1] at hflesh; cases hflesh
  · rw [hTheo.2.2.2.2.2.2.1] at hsoul; cases hsoul
  · exact hTheo.2.2.2.2.2.2.2.2.1 hpat
  · exact hseed hTv.2.2.2.2.2.2.2.2.2.1
  · exact hsole hBody.spiritualMotherhoodAndEcclesialType.2.2.2.2.2.2.2.2.1

/--
@provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=499 span=0..350 register=R1_ONTOLOGY
@provenance ccc_id=500 span=0..444 register=R1_ONTOLOGY
Virginal conception and perpetual virginity denial mutant (`CCC 496, 499, 500`):
denies one of the tripartite stages *ante/in/post partum*, denies sanctified
birth integrity or *Aeiparthenos* liturgical confession, equates Mary with the
other Mary mother of James, or claims Mary bore additional biological children.
-/
def Mutant_VirginalConceptionAndPerpetualVirginityDenial (M : CanonicalVirginBirthModel) : Prop :=
  (∃ s : MarianVirginalStage, ¬ M.virginalStagePreserved s) ∨
  ¬ M.birthSanctifiedNotDiminishedVirginalIntegrity ∨
  ¬ M.liturgyCelebratesAeiparthenos ∨
  M.maryVirginMother = M.otherMaryMotherOfJames ∨
  ¬ M.scripturalBrethrenDenoteCloseRelationsNotOtherChildren ∨
  ¬ M.jamesAndJosephSonsOfOtherMary

/-- @mutant id=MUT-1341 target=VirginalConceptionAndPerpetualVirginityDenial target_ccc=[496,499,500] -/
theorem refutes_virginal_conception_and_perpetual_virginity_denial
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    ¬ Mutant_VirginalConceptionAndPerpetualVirginityDenial M := by
  intro hMut
  have hTheo := adjudicated_virginBirth_theotokos_and_anti_docetism M hBody
  have hTv := hBody.theotokosAndPerpetualVirginity
  rcases hMut with ⟨s, hns⟩ | hbir | haei | heq | hbr | hjj
  · exact hns (hTheo.2.2.2.2.2.2.2.2.2.2.2 s)
  · exact hbir hTv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact haei hTv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hTheo.2.2.2.2.2.2.2.2.2.1 heq
  · exact hbr hTv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hjj hTv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/--
@provenance ccc_id=490 span=0..355 register=R1_ONTOLOGY
@provenance ccc_id=491 span=0..491 register=R1_ONTOLOGY
@provenance ccc_id=492 span=0..453 register=R1_ONTOLOGY
@provenance ccc_id=493 span=0..287 register=R1_ONTOLOGY
@provenance ccc_id=494 span=0..1091 register=R3_DEONTIC
Immaculate Conception and graced free fiat denial mutant (`CCC 490..494`):
denies preservation from original sin at the first instant, denies Christ-merited
redemption or lifelong sinlessness, strips authentic freedom or graced merit, or
inverts the deontic contrast between Mary's fiat obedience and Eve's disbelief.
-/
def Mutant_ImmaculateConceptionAndGraceFiatDenial (M : CanonicalVirginBirthModel) : Prop :=
  ¬ M.maryImmuneFromOriginalSinFromFirstInstant ∨
  ¬ M.exaltedRedemptionWhollyFromSonsMerits ∨
  ¬ M.panagiaSpiritFashionedNewCreatureLifelongSinless ∨
  (∃ p : MarianGracePrivilege, ¬ M.marianPrivilegeActive p) ∨
  M.marianFreedom.isAuthenticExercise = false ∨
  M.marianCooperation.isAuthenticMerit = false ∨
  M.fiatObedienceAct.evaluateObjective ≠ .morallyGood ∨
  M.eveDisbeliefDisobedienceAct.evaluateObjective ≠ .morallyEvil ∨
  M.eveDisbeliefDisobedienceAct.isIntegralGood = true

/-- @mutant id=MUT-1342 target=ImmaculateConceptionAndGraceFiatDenial target_ccc=[490,491,492,493,494] -/
theorem refutes_immaculate_conception_and_grace_fiat_denial
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    ¬ Mutant_ImmaculateConceptionAndGraceFiatDenial M := by
  intro hMut
  have hImm := adjudicated_virginBirth_immaculate_and_grace_cooperation M hBody
  have hDeo := adjudicated_virginBirth_deontic_fiat_and_ecclesial_baptism M hBody
  have hp := hBody.predestinationGraceAndImmaculate
  rcases hMut with himm | hex | hpan | ⟨p, hnp⟩ | hfree | hmer | hfiat | heve | heveg
  · exact himm hImm.2.2.2.1
  · exact hex hImm.2.2.2.2.1
  · exact hpan hImm.2.2.2.2.2.1
  · exact hnp (hp.2.2.2.2.2.2.2.2.2.1 p)
  · rw [hImm.2.2.2.2.2.2.2.2] at hfree; cases hfree
  · rw [hp.2.2.2.2.2.2.2.2.1] at hmer; cases hmer
  · exact hfiat hDeo.1
  · exact heve hDeo.2.1
  · rw [hDeo.2.2.1] at heveg; cases heveg

/--
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=507 span=0..409 register=R1_ONTOLOGY
Ecclesial archetype and `R4_PASTORAL` anchor denial mutant (`CCC 489, 501, 507`):
equates unique biological filiation with spiritual brotherhood, rejects Mary as
Church archetype or Baptismal character, collapses *subsistit in* ecclesial bounds,
or breaks `pastoral489` / `liturgical489` / `typo489` and Old Covenant typologies.
-/
def Mutant_EcclesialArchetypeAndPastoralAnchorDenial (M : CanonicalVirginBirthModel) : Prop :=
  M.uniqueBiologicalSonJesus = M.spiritualFaithfulBrethren ∨
  ¬ M.maryPerfectTypeOfVirginMotherChurchBaptizing ∨
  M.baptismalRebirthCfg.isValid = false ∨
  (evaluateSacrament M.baptismalRebirthCfg).character.indelible = false ∨
  M.churchEcclesial.catholicChurch = M.churchEcclesial.separatedCommunity ∨
  M.pastoral489.node.cccId ≠ 489 ∨
  M.pastoral489.node.primaryRegister ≠ .R4_PASTORAL ∨
  M.liturgical489.disposesToOpenReception = false ∨
  M.typo489.fulfillmentCccIds ≠ [488, 494, 501, 511] ∨
  (∃ fig : OldCovenantMarianFigure, ¬ M.oldCovenantFigureActive fig)

/-- @mutant id=MUT-1343 target=EcclesialArchetypeAndPastoralAnchorDenial target_ccc=[489,501,507] -/
theorem refutes_ecclesial_archetype_and_pastoral_anchor_denial
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    ¬ Mutant_EcclesialArchetypeAndPastoralAnchorDenial M := by
  intro hMut
  have hTheo := adjudicated_virginBirth_theotokos_and_anti_docetism M hBody
  have hDeo := adjudicated_virginBirth_deontic_fiat_and_ecclesial_baptism M hBody
  have hs := hBody.spiritualMotherhoodAndEcclesialType
  have hpa := hBody.pastoralAnchorsIntact
  rcases hMut with hfil | htyp | hbap | hind | hec | h489 | hr489 | hdisp | hful | ⟨fig, hfig⟩
  · exact hTheo.2.2.2.2.2.2.2.2.2.2.1 hfil
  · exact htyp hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hbap; cases hbap
  · rw [hDeo.2.2.2.1] at hind; cases hind
  · exact hDeo.2.2.2.2.2 hec
  · exact h489 hpa.1
  · exact hr489 hpa.2.1
  · rw [hpa.2.2.2.2.2.1] at hdisp; cases hdisp
  · exact hful hpa.2.2.2.2.2.2.2.1
  · exact hfig (hpa.2.2.2.2.2.2.2.2.1 fig)

/--
@provenance ccc_id=485 span=0..293 register=R1_ONTOLOGY
@provenance ccc_id=489 span=0..849 register=R4_PASTORAL
@provenance ccc_id=496 span=0..767 register=R1_ONTOLOGY
@provenance ccc_id=500 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=501 span=0..290 register=R1_ONTOLOGY
@provenance ccc_id=502 span=0..302 register=R1_ONTOLOGY
One-element domain and carrier collapse mutant (`CCC 485, 489, 496..502`):
collapses `HumanMotherSubject`, `PaternalPrinciple`, `MaternalFilialScope`,
Christological `Nature`, Trinitarian `DivineHypostasis`, `MarianVirginalStage`,
`OldCovenantMarianFigure`, or `MarianGracePrivilege` to singletons.
-/
def Mutant_OneElementVirginBirthCollapse (M : CanonicalVirginBirthModel) : Prop :=
  (∀ m1 m2 : M.HumanMotherSubject, m1 = m2) ∨
  (∀ p1 p2 : M.PaternalPrinciple, p1 = p2) ∨
  (∀ f1 f2 : M.MaternalFilialScope, f1 = f2) ∨
  (∀ n1 n2 : M.union.Nature, n1 = n2) ∨
  (∀ h1 h2 : M.union.trinity.DivineHypostasis, h1 = h2) ∨
  (∀ s1 s2 : MarianVirginalStage, s1 = s2) ∨
  (∀ fig1 fig2 : OldCovenantMarianFigure, fig1 = fig2) ∨
  (∀ p1 p2 : MarianGracePrivilege, p1 = p2)

/-- @mutant id=MUT-1344 target=OneElementVirginBirthCollapse target_ccc=[485,489,496,500,501,502] -/
theorem refutes_one_element_virgin_birth_collapse
    (M : CanonicalVirginBirthModel) (hBody : CanonicalVirginBirthBody M) :
    ¬ Mutant_OneElementVirginBirthCollapse M := by
  intro hMut
  have hTheo := adjudicated_virginBirth_theotokos_and_anti_docetism M hBody
  rcases hMut with hmom | hpat | hfil | hnat | hhyp | hstg | hfig | hpriv
  · exact hTheo.2.2.2.2.2.2.2.2.2.1 (hmom M.maryVirginMother M.otherMaryMotherOfJames)
  · exact hTheo.2.2.2.2.2.2.2.2.1 (hpat M.eternalDivineFather M.earthlyHumanSeed)
  · exact hTheo.2.2.2.2.2.2.2.2.2.2.1
      (hfil M.uniqueBiologicalSonJesus M.spiritualFaithfulBrethren)
  · exact M.union.twoDistinctNatures (hnat M.union.divineNature M.union.humanNature)
  · exact hTheo.1 (hhyp M.union.trinity.son M.union.trinity.father)
  · cases (hstg .antePartumConception .postPartumPerpetual)
  · cases (hfig .evePromisedVictoriousPosterity .daughterOfZionPoorAndHumble)
  · cases (hpriv .prevenientGraceForFreeAssent .immaculateConceptionImmunity)

end FormalCCC.Mutants.Pillar1.VirginBirth
