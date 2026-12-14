import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.BlindA.Pillar1.GodTheAlmighty
import FormalCCC.Adjudicated.Pillar1.GodTheAlmighty

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_10_GodTheAlmighty`
(`CCC 268..278`, `inBriefBlock_08`):
- Arbitrary Voluntarism, Contradiction & Ontological Univocity (`CCC 268, 271`)
- Manichaean Dualism & External Limitation on Omnipotence (`CCC 269, 272`)
- Denial of Paschal Victory, Paternal Mercy & Creedal Assent (`CCC 270, 272..274`)
- One-Element Almighty Domain Collapse (`CCC 268..274`)

Each counter-position (`MUT-1200 .. MUT-1203`, within reserved `MUT-1200..1219`)
is encoded over `CanonicalGodTheAlmightyModel` and positively refuted under
`CanonicalGodTheAlmightyBody M` with zero `sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.GodTheAlmighty

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.GodTheAlmighty
  (OmnipotenceMark FatherlyOmnipotenceMode)
open FormalCCC.Adjudicated.Pillar1.GodTheAlmighty

/--
@provenance ccc_id=268 span=0..375 register=R1_ONTOLOGY
@provenance ccc_id=271 span=0..225 register=R1_ONTOLOGY
Arbitrary voluntarism and contradiction mutant (`CCC 268, 271`): asserts an action
inside divine power stands outside God's essence, will, intellect, wisdom, or justice;
denies divine simplicity, infinity, or eternity; or transfers creaturely finitude
univocally onto Creator subjects.
-/
def Mutant_ArbitraryVoluntarismOrContradiction (M : CanonicalGodTheAlmightyModel) : Prop :=
  (∃ p : M.ActionProposal, M.inDivinePower p ∧
    (¬ M.withinDivineEssence p ∨
     ¬ M.withinDivineWill p ∨
     ¬ M.withinDivineIntellect p ∨
     ¬ M.withinDivineWisdom p ∨
     ¬ M.withinDivineJustice p)) ∨
  M.creator.isSimple = false ∨
  M.creator.isInfinite = false ∨
  M.creator.isEternal = false ∨
  M.godEntity = M.creatureEntity ∨
  (∀ x : M.analogical.Entity,
    M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∨
  M.powerBridge.predicate.isProperlyPurified = false

/-- @mutant id=MUT-1200 target=ArbitraryVoluntarismOrContradiction target_ccc=[268,271] -/
theorem refutes_arbitrary_voluntarism_or_contradiction
    (M : CanonicalGodTheAlmightyModel) (hBody : CanonicalGodTheAlmightyBody M) :
    ¬ Mutant_ArbitraryVoluntarismOrContradiction M := by
  intro hMut
  have hArb := adjudicated_almighty_blocks_arbitrariness_and_univocity M hBody
  have hSimp := hBody.simplicityAndNonArbitrariness
  rcases hMut with ⟨p, hin, hbad⟩ | hsimp | hinf | hetern | hcol | huniv | hpur
  · have hal := hSimp.2.2.2 p hin
    rcases hbad with h1 | h2 | h3 | h4 | h5
    · exact h1 hal.1
    · exact h2 hal.2.1
    · exact h3 hal.2.2.1
    · exact h4 hal.2.2.2.1
    · exact h5 hal.2.2.2.2
  · rw [hSimp.1] at hsimp; cases hsimp
  · rw [hSimp.2.1] at hinf; cases hinf
  · rw [hSimp.2.2.1] at hetern; cases hetern
  · exact hArb.2.1 hcol
  · exact hArb.2.2.1 huniv
  · rw [hArb.2.2.2.2] at hpur; cases hpur

/--
@provenance ccc_id=269 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=272 span=0..626 register=R1_ONTOLOGY
Manichaean limitation on divine omnipotence mutant (`CCC 269, 272`): posits a
co-eternal evil principle or self-subsistent evil host, blames God for moral evil,
denies providence draws good from evil, rejects *ex nihilo* creation/sustenance, or
claims some power can withstand God or render something impossible for God.
-/
def Mutant_ManichaeanLimitationOnOmnipotence (M : CanonicalGodTheAlmightyModel) : Prop :=
  M.privatio.evilOrigin = .coEternalEvilPrinciple ∨
  M.privatio.godIsAuthorOfMoralEvil = true ∨
  M.privatio.providenceDrawsGoodFromEvil = false ∨
  (∃ x : M.privatio.Being, M.privatio.suffersPrivation x ∧ ¬ M.privatio.natureIsGood x) ∨
  M.creationCausality.exNihilo = false ∨
  M.creationCausality.sustainsInBeing = false ∨
  ¬ M.nothingImpossibleWithGod ∨
  ¬ M.noneCanWithstandDivineStrength ∨
  ¬ M.heavenAndEarthOrderWhollySubjectToGod

/-- @mutant id=MUT-1201 target=ManichaeanLimitationOnOmnipotence target_ccc=[269,272] -/
theorem refutes_manichaean_limitation_on_omnipotence
    (M : CanonicalGodTheAlmightyModel) (hBody : CanonicalGodTheAlmightyBody M) :
    ¬ Mutant_ManichaeanLimitationOnOmnipotence M := by
  intro hMut
  have hMan := privatioBoni_blocks_manichaean_dualism M.privatio
  have hU := hBody.universalLordshipAndCreationGround
  have hP := hBody.paschalVictoryOverEvil
  rcases hMut with hco | hauth | hprov | hhost | hex | hsust | himp | hwith | hsubj
  · exact hMan.1 hco
  · rw [hP.2.1] at hauth; cases hauth
  · rw [hP.2.2.1] at hprov; cases hprov
  · exact hMan.2.1 hhost
  · rw [hU.2.2.1] at hex; cases hex
  · rw [hU.2.2.2.1] at hsust; cases hsust
  · exact himp hU.2.2.2.2.2.1
  · exact hwith hU.2.2.2.2.2.2.2.2.2
  · exact hsubj hU.2.2.2.2.2.2.2.1

/--
@provenance ccc_id=270 span=0..389 register=R1_ONTOLOGY
@provenance ccc_id=272 span=0..626 register=R1_ONTOLOGY
@provenance ccc_id=273 span=0..369 register=R1_ONTOLOGY
@provenance ccc_id=274 span=0..388 register=R1_ONTOLOGY
Denial of Paschal victory, merciful pardon, Marian exemplar, and creedal assent mutant
(`CCC 270, 272..274`): denies that mercy and forgiveness are the zenith of divine
omnipotence, rejects filial adoption or gratuitous grace, denies the Son's voluntary
humiliation and Resurrection conquest, rejects Mary's exemplar faith, or claims a
believer who grasps omnipotence fails to assent to a Creed article above nature.
-/
def Mutant_DenialOfPaschalVictoryAndMercy (M : CanonicalGodTheAlmightyModel) : Prop :=
  ¬ M.mercyForgivenessIsZenithOfPower ∨
  M.adoptionLife.adoptedFilialStatus = false ∨
  M.adoptionLife.grace.gratuitouslyGiven = false ∨
  ¬ M.sonVoluntaryHumiliationAndResurrectionConquersEvil ∨
  ¬ M.crucifiedChristManifestsDivinePowerAndWisdom ∨
  ¬ M.resurrectionDisplaysImmeasurablePowerInBelievers ∨
  ¬ M.faithGloriesInWeaknessDrawingChristPower ∨
  ¬ M.maryBelievedNothingImpossibleAndMagnifiedLord ∨
  (∃ (h : M.HumanBeliever) (a : M.CreedArticle),
    M.isBeliever h ∧
    (M.ordinaryNaturalOrder a ∨ M.surpassesNaturalOrder a) ∧
    ¬ M.reasonAssentsWithoutHesitation h a)

/-- @mutant id=MUT-1202 target=DenialOfPaschalVictoryAndMercy target_ccc=[270,272,273,274] -/
theorem refutes_denial_of_paschal_victory_and_mercy
    (M : CanonicalGodTheAlmightyModel) (hBody : CanonicalGodTheAlmightyBody M) :
    ¬ Mutant_DenialOfPaschalVictoryAndMercy M := by
  intro hMut
  have hPat := hBody.paternalMercyAndAdoption
  have hPas := hBody.paschalVictoryOverEvil
  have hMar := hBody.marianExemplarFaith
  have hCre := hBody.creedalAssentAboveNature
  rcases hMut with hmer | hadopt | hgrace | hson | hcruc | hres | hweak | hmary | ⟨h, a, hh, hord, hnoass⟩
  · exact hmer hPat.2.2.2.2
  · rw [hPat.2.2.1] at hadopt; cases hadopt
  · rw [hPat.2.2.2.1] at hgrace; cases hgrace
  · exact hson hPas.2.2.2.2.2.1
  · exact hcruc hPas.2.2.2.2.2.2.1
  · exact hres hPas.2.2.2.2.2.2.2.2
  · exact hweak hMar.2.1
  · exact hmary hMar.2.2.2
  · exact hnoass (hCre.2.2 h a hh (hCre.2.1 h hh) hord)

/--
@provenance ccc_id=268 span=0..375 register=R1_ONTOLOGY
@provenance ccc_id=270 span=0..389 register=R1_ONTOLOGY
@provenance ccc_id=271 span=0..225 register=R1_ONTOLOGY
@provenance ccc_id=272 span=0..626 register=R1_ONTOLOGY
One-element almighty domain collapse mutant (`CCC 268..274`): collapses
`analogical.Entity`, `DivineHypostasis`, `OmnipotenceMark`, `FatherlyOmnipotenceMode`,
or `EvilOriginKind` into singleton types.
-/
def Mutant_OneElementAlmightyCollapse (M : CanonicalGodTheAlmightyModel) : Prop :=
  (∀ x y : M.analogical.Entity, x = y) ∨
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2) ∨
  M.trinity.father = M.trinity.son ∨
  (∀ m1 m2 : OmnipotenceMark, m1 = m2) ∨
  (∀ f1 f2 : FatherlyOmnipotenceMode, f1 = f2) ∨
  (∀ e1 e2 : EvilOriginKind, e1 = e2)

/-- @mutant id=MUT-1203 target=OneElementAlmightyCollapse target_ccc=[268,270,271,272] -/
theorem refutes_one_element_almighty_collapse
    (M : CanonicalGodTheAlmightyModel) (hBody : CanonicalGodTheAlmightyBody M) :
    ¬ Mutant_OneElementAlmightyCollapse M := by
  intro hMut
  have hArb := adjudicated_almighty_blocks_arbitrariness_and_univocity M hBody
  rcases hMut with hent | hhyp | hfs | hm | hf | hev
  · exact hArb.2.1 (hent M.godEntity M.creatureEntity)
  · exact hBody.paschalVictoryOverEvil.2.2.2.1 (hhyp M.trinity.father M.trinity.son)
  · exact hBody.paschalVictoryOverEvil.2.2.2.1 hfs
  · cases (hm .universalScope .paternalLove)
  · cases (hf .providentNeedCare .mercifulSinForgiveness)
  · cases (hev .privationOfDueGood .coEternalEvilPrinciple)

end FormalCCC.Mutants.Pillar1.GodTheAlmighty
