import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar1.Incarnation_SonOfGod
import FormalCCC.BlindB.Pillar1.Incarnation_SonOfGod
import FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_16_Incarnation_SonOfGod`
(`CCC 456..483`, Tier 1, `inBriefBlock_14`):
- Nestorianism: Two Personal Subjects & *Theotokos* Denial (`CCC 466, 468`)
- Monophysitism: Nature Absorption & Mixture (`CCC 464, 467, 469..470`)
- Docetism & Apollinarianism: Illusory Flesh, Replaced Soul, & Icon Rejection (`CCC 463, 471..472, 476..477`)
- Monothelitism: Single-Will Collapse & Denial of Free Filial Submission (`CCC 475`)
- Arianism, Adoptionism, Pantheistic *Theosis*, New-Law Inversion, & `R4_PASTORAL` Violation (`CCC 459..460, 465, 478`)
- One-Element Christological Domain Collapse (`CCC 456..478`)

Each counter-position (`MUT-1320 .. MUT-1325`, within reserved `MUT-1320..1339`)
is encoded over `CanonicalIncarnationModel` and positively refuted under
`CanonicalIncarnationBody M` with zero gaps and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.Incarnation_SonOfGod

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.Incarnation_SonOfGod
  (SacredHeartDevotionFacet IncarnationPurposeKind ChristologicalHeresy)
open FormalCCC.BlindB.Pillar1.Incarnation_SonOfGod
  (IncarnationMotive ChristologicalError ChalcedonianSafeguard
   HumanKnowledgeAspect CorporealSignAspect)
open FormalCCC.Adjudicated.Pillar1.Incarnation_SonOfGod

/--
@provenance ccc_id=466 span=0..924 register=R1_ONTOLOGY
@provenance ccc_id=468 span=0..562 register=R1_ONTOLOGY
Nestorian two-subject mutant (`CCC 466, 468`): splits the personal owners of
Christ's divine and human natures, denies attribution of human acts to the Son,
breaks Chalcedonian indivisibility (`withoutDivision`/`withoutSeparation`), rejects
Mary's title *Theotokos*, or leaves Nestorian errors unrefuted.
-/
def Mutant_NestorianismTwoSubjects (M : CanonicalIncarnationModel) : Prop :=
  M.union.natureOwner M.union.divineNature ≠ M.union.natureOwner M.union.humanNature ∨
  M.union.natureOwner M.union.humanNature ≠ M.union.trinity.son ∨
  M.union.natureOwner M.union.humanNature = M.union.trinity.father ∨
  M.union.natureOwner M.union.humanNature = M.union.trinity.holySpirit ∨
  M.union.actsAttributedToSonPerson = false ∨
  M.union.withoutDivision = false ∨
  M.union.withoutSeparation = false ∨
  ¬ M.ephesusConfessesOnePersonalSubjectInLogos ∨
  ¬ M.maryRightlyAcclaimedTheotokosByFleshBirth ∨
  ¬ M.errorRefuted .nestorianismTwoSubjects ∨
  ¬ M.errorRefuted .postChalcedonianHumanSubjectSplit

/-- @mutant id=MUT-1320 target=NestorianismTwoSubjects target_ccc=[466,468] -/
theorem refutes_nestorianism_two_subjects
    (M : CanonicalIncarnationModel) (hBody : CanonicalIncarnationBody M) :
    ¬ Mutant_NestorianismTwoSubjects M := by
  intro hMut
  have hErr := adjudicated_incarnation_blocks_eight_errors M hBody
  rcases hBody.conciliarChristology with
    ⟨hRef, _, _, _, _, _, hDiv, hSep, _, _, _, _, _, _, _, hEph, hTheo, _, _, hHumOwn,
     _, _, _, _, hActs, hNotF, hNotS, _⟩
  rcases hMut with
    hSplit | hNotSon | hFat | hSp | hAct | hWDiv | hWSep | hNoEph | hNoTheo | hNoN | hNoPost
  · exact hErr.2.2.2.2.2.1 hSplit
  · exact hNotSon hHumOwn
  · exact hNotF hFat
  · exact hNotS hSp
  · rw [hActs] at hAct; cases hAct
  · rw [hDiv] at hWDiv; cases hWDiv
  · rw [hSep] at hWSep; cases hWSep
  · exact hNoEph hEph
  · exact hNoTheo hTheo
  · exact hNoN (hRef .nestorianismTwoSubjects)
  · exact hNoPost (hRef .postChalcedonianHumanSubjectSplit)

/--
@provenance ccc_id=464 span=0..438 register=R1_ONTOLOGY
@provenance ccc_id=467 span=0..1139 register=R1_ONTOLOGY
@provenance ccc_id=469 span=0..681 register=R1_ONTOLOGY
@provenance ccc_id=470 span=0..929 register=R1_ONTOLOGY
Monophysite mixture and absorption mutant (`CCC 464, 467, 469..470`): collapses
`union.Nature` to a singleton, equates `divineNature` with `humanNature`, strips
`withoutConfusion` or `withoutChange`, asserts humanity was absorbed rather than
assumed, or leaves `.monophysitismAbsorbedHumanity` unrefuted.
-/
def Mutant_MonophysitismAbsorbedHumanity (M : CanonicalIncarnationModel) : Prop :=
  (∀ n1 n2 : M.union.Nature, n1 = n2) ∨
  M.union.divineNature = M.union.humanNature ∨
  M.union.withoutConfusion = false ∨
  M.union.withoutChange = false ∨
  ¬ M.neitherHybridMixtureNorPartialDivinity ∨
  ¬ M.withoutLosingDivinityAssumedHumanity ∨
  ¬ M.humanNatureAssumedWithoutAbsorption ∨
  ¬ M.errorRefuted .monophysitismAbsorbedHumanity

/-- @mutant id=MUT-1321 target=MonophysitismAbsorbedHumanity target_ccc=[464,467,469,470] -/
theorem refutes_monophysitism_absorbed_humanity
    (M : CanonicalIncarnationModel) (hBody : CanonicalIncarnationBody M) :
    ¬ Mutant_MonophysitismAbsorbedHumanity M := by
  intro hMut
  have hErr := adjudicated_incarnation_blocks_eight_errors M hBody
  rcases hBody.conciliarChristology with
    ⟨hRef, _, hNoMix, _, hConf, hChg, _, _, hNatNe, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, hNoLoss, hNoAbs, _⟩
  rcases hMut with hCol | hEq | hNoC | hNoChg | hMix | hLoss | hAbs | hNoM
  · exact hErr.2.2.2.2.2.2.2.1.1 hCol
  · exact hNatNe hEq
  · rw [hConf] at hNoC; cases hNoC
  · rw [hChg] at hNoChg; cases hNoChg
  · exact hMix hNoMix
  · exact hLoss hNoLoss
  · exact hAbs hNoAbs
  · exact hNoM (hRef .monophysitismAbsorbedHumanity)

/--
@provenance ccc_id=463 span=0..357 register=R1_ONTOLOGY
@provenance ccc_id=471 span=0..196 register=R1_ONTOLOGY
@provenance ccc_id=472 span=0..559 register=R1_ONTOLOGY
@provenance ccc_id=476 span=0..261 register=R1_ONTOLOGY
@provenance ccc_id=477 span=0..468 register=R1_ONTOLOGY
Docetic and Apollinarian mutant (`CCC 463, 471..472, 476..477`): denies Christ's
true corporeal flesh, denies his assumed rational human soul or single hylomorphic
human nature, claims soul duality, denies finite/temporal human growth, rejects
Nicaea II circumscribability and sacred icon veneration, or leaves Docetism /
Apollinarianism unrefuted.
-/
def Mutant_DocetismAndApollinarianism (M : CanonicalIncarnationModel) : Prop :=
  M.union.humanSpec.trueCorporealFlesh = false ∨
  M.union.humanSpec.assumedRationalSoul = false ∨
  M.union.humanSpec.composition.formsSingleHumanNature = false ∨
  M.union.humanSpec.composition.noDualityInSoul = false ∨
  M.humanComposition.creatureProfile.isTemporal = false ∨
  M.humanComposition.creatureProfile.isFinite = false ∨
  ¬ M.finiteHumanFacePortrayableNicaeaII787 ∨
  ¬ M.iconVenerationPassesToDivinePersonDepiction ∨
  ¬ M.errorRefuted .docetismIllusoryFlesh ∨
  ¬ M.errorRefuted .apollinarianismReplacedSoul

/-- @mutant id=MUT-1322 target=DocetismAndApollinarianism target_ccc=[463,471,472,476,477] -/
theorem refutes_docetism_and_apollinarianism
    (M : CanonicalIncarnationModel) (hBody : CanonicalIncarnationBody M) :
    ¬ Mutant_DocetismAndApollinarianism M := by
  intro hMut
  have hErr := adjudicated_incarnation_blocks_eight_errors M hBody
  have hW := hBody.humanSoulWillsAndIcons
  rcases hW with
    ⟨_, hTemp, hFin, _, _, _, _, _, _, _, _, _, _, _, _, _, hFace, hIcon, _⟩
  rcases hMut with
    hFl | hSoul | hSingle | hDual | hNoT | hNoF | hNoFace | hNoIcon | hNoDoc | hNoAp
  · rw [hErr.2.2.2.1] at hFl; cases hFl
  · rw [hErr.2.2.2.2.1.1] at hSoul; cases hSoul
  · rw [hErr.2.2.2.2.1.2.2] at hSingle; cases hSingle
  · rw [hErr.2.2.2.2.1.2.1] at hDual; cases hDual
  · rw [hTemp] at hNoT; cases hNoT
  · rw [hFin] at hNoF; cases hNoF
  · exact hNoFace hFace
  · exact hNoIcon hIcon
  · exact hNoDoc (hErr.1 .docetismIllusoryFlesh)
  · exact hNoAp (hErr.1 .apollinarianismReplacedSoul)

/--
@provenance ccc_id=475 span=0..488 register=R1_ONTOLOGY
Monothelite single-will mutant (`CCC 475`): collapses `union.Will` to a singleton,
equates `divineWill` and `humanWill`, denies cooperation or non-opposition between
Christ's human and divine wills, denies free filial submission, or leaves
`.monothelitismSingleWill` unrefuted.
-/
def Mutant_MonothelitismSingleWill (M : CanonicalIncarnationModel) : Prop :=
  (∀ w1 w2 : M.union.Will, w1 = w2) ∨
  M.union.divineWill = M.union.humanWill ∨
  M.union.humanWillCooperatingWithDivine = false ∨
  M.union.humanWillNotOpposed = false ∨
  ¬ M.humanWillFreelySubmitsWithoutOpposition ∨
  ¬ M.constantinopleIIITwoWillsAndOperations ∨
  ¬ M.errorRefuted .monothelitismSingleWill

/-- @mutant id=MUT-1323 target=MonothelitismSingleWill target_ccc=[475] -/
theorem refutes_monothelitism_single_will
    (M : CanonicalIncarnationModel) (hBody : CanonicalIncarnationBody M) :
    ¬ Mutant_MonothelitismSingleWill M := by
  intro hMut
  have hErr := adjudicated_incarnation_blocks_eight_errors M hBody
  rcases hBody.humanSoulWillsAndIcons with
    ⟨_, _, _, _, _, _, _, _, _, hCon3, hWillNe, _, _, hCoop, hNoOpp, hSub, _⟩
  rcases hMut with hCol | hEq | hNoC | hOpp | hNoSub | hNoCon | hNoMon
  · exact hErr.2.2.2.2.2.2.2.2.1 hCol
  · exact hWillNe hEq
  · rw [hCoop] at hNoC; cases hNoC
  · rw [hNoOpp] at hOpp; cases hOpp
  · exact hNoSub hSub
  · exact hNoCon hCon3
  · exact hNoMon (hErr.1 .monothelitismSingleWill)

/--
@provenance ccc_id=459 span=0..434 register=R3_DEONTIC
@provenance ccc_id=460 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=465 span=0..706 register=R1_ONTOLOGY
@provenance ccc_id=478 span=0..481 register=R4_PASTORAL
Arianism, Adoptionism, pantheistic *theosis*, New-Law charity inversion, and
`R4_PASTORAL` violation mutant (`CCC 459..460, 465, 478`): denies Nicaea I
homoousios or eternal uncreated divinity, leaves Arianism/Adoptionism unrefuted,
collapses Creator and creature in *theosis* or applies finite attributes univocally
to God, declares selfish refusal of charity good, or breaks `pastoral478` /
`liturgical478` anchors.
-/
def Mutant_ArianismAdoptionismAndPantheisticTheosis
    (M : CanonicalIncarnationModel) : Prop :=
  M.union.divineSpec.consubstantialWithFather = false ∨
  M.union.divineSpec.creator.isEternal = false ∨
  M.trinity.ousiaOf M.trinity.son ≠ M.trinity.ousiaOf M.trinity.father ∨
  ¬ M.errorRefuted .arianismCreatedLogos ∨
  ¬ M.errorRefuted .adoptionismPaulOfSamosata ∨
  M.divineSubject = M.creatureSubject ∨
  M.uncreatedLogosSource = M.adoptedHumanRecipient ∨
  (∀ x : M.analogical.Entity,
    M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∨
  M.creatorProfile.isInfinite = false ∨
  M.creatorProfile.isSimple = false ∨
  M.selfishCharityRefusalAct.evaluateObjective ≠ .morallyEvil ∨
  M.christlikeSelfOfferingAct.evaluateObjective ≠ .morallyGood ∨
  M.pastoral478.node.cccId ≠ 478 ∨
  M.liturgical478.disposesToOpenReception = false

/-- @mutant id=MUT-1324 target=ArianismAdoptionismAndPantheisticTheosis target_ccc=[459,460,465,478] -/
theorem refutes_arianism_adoptionism_and_pantheistic_theosis
    (M : CanonicalIncarnationModel) (hBody : CanonicalIncarnationBody M) :
    ¬ Mutant_ArianismAdoptionismAndPantheisticTheosis M := by
  intro hMut
  have hErr := adjudicated_incarnation_blocks_eight_errors M hBody
  have hTh := adjudicated_incarnation_theosis_deontic_and_icons M hBody
  have htrOus : M.trinity.ousiaOf M.trinity.son = M.trinity.ousiaOf M.trinity.father := by
    rw [← hBody.kernelCoherence.1]
    exact hErr.2.2.1.1
  rcases hMut with
    hCons | hEt | hNeOus | hNoAr | hNoAd | hSub | hDeif | hUniv |
    hInf | hSimp | hRefus | hGood | h478 | hOpen
  · rw [hErr.2.1.2.1] at hCons; cases hCons
  · rw [hErr.2.2.1.2] at hEt; cases hEt
  · exact hNeOus htrOus
  · exact hNoAr (hErr.1 .arianismCreatedLogos)
  · exact hNoAd (hErr.1 .adoptionismPaulOfSamosata)
  · exact hTh.1.1 hSub
  · exact hTh.1.2.2.2.2.2.1 hDeif
  · exact hTh.1.2.1 hUniv
  · rw [hTh.1.2.2.2.1] at hInf; cases hInf
  · rw [hTh.1.2.2.2.2.1] at hSimp; cases hSimp
  · exact hRefus hTh.2.1.2.1
  · exact hGood hTh.2.1.1
  · exact h478 hTh.2.2.2.2.2.1
  · rw [hTh.2.2.2.2.2.2] at hOpen; cases hOpen

/--
@provenance ccc_id=456 span=0..199 register=R1_ONTOLOGY
@provenance ccc_id=460 span=0..463 register=R1_ONTOLOGY
@provenance ccc_id=467 span=0..1139 register=R1_ONTOLOGY
@provenance ccc_id=475 span=0..488 register=R1_ONTOLOGY
@provenance ccc_id=478 span=0..481 register=R4_PASTORAL
One-element Christological domain collapse mutant (`CCC 456..478`): collapses
`union.Nature`, `union.Will`, `trinity.DivineHypostasis`, `analogical.Entity`,
`DeificationBearer`, `IncarnationMotive`, `ChristologicalError`,
`ChalcedonianSafeguard`, `HumanKnowledgeAspect`, `CorporealSignAspect`, or
`SacredHeartDevotionFacet` into singleton domains.
-/
def Mutant_OneElementIncarnationCollapse (M : CanonicalIncarnationModel) : Prop :=
  (∀ n1 n2 : M.union.Nature, n1 = n2) ∨
  (∀ w1 w2 : M.union.Will, w1 = w2) ∨
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2) ∨
  (∀ e1 e2 : M.analogical.Entity, e1 = e2) ∨
  (∀ b1 b2 : M.DeificationBearer, b1 = b2) ∨
  (∀ m1 m2 : IncarnationMotive, m1 = m2) ∨
  (∀ e1 e2 : ChristologicalError, e1 = e2) ∨
  (∀ s1 s2 : ChalcedonianSafeguard, s1 = s2) ∨
  (∀ k1 k2 : HumanKnowledgeAspect, k1 = k2) ∨
  (∀ c1 c2 : CorporealSignAspect, c1 = c2) ∨
  (∀ f1 f2 : SacredHeartDevotionFacet, f1 = f2)

/-- @mutant id=MUT-1325 target=OneElementIncarnationCollapse target_ccc=[456,460,467,475,478] -/
theorem refutes_one_element_incarnation_collapse
    (M : CanonicalIncarnationModel) (hBody : CanonicalIncarnationBody M) :
    ¬ Mutant_OneElementIncarnationCollapse M := by
  intro hMut
  have hErr := adjudicated_incarnation_blocks_eight_errors M hBody
  have hTh := adjudicated_incarnation_theosis_deontic_and_icons M hBody
  rcases hMut with
    hNat | hWil | hHyp | hEnt | hDeif | hMot | hEr | hSg | hKn | hSign | hFac
  · exact hErr.2.2.2.2.2.2.2.1.1 hNat
  · exact hErr.2.2.2.2.2.2.2.2.1 hWil
  · exact hBody.motivesDeonticAndTheosis.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (hHyp M.trinity.son M.trinity.father)
  · exact hTh.1.1 (hEnt M.divineSubject M.creatureSubject)
  · exact hTh.1.2.2.2.2.2.1 (hDeif M.uncreatedLogosSource M.adoptedHumanRecipient)
  · cases (hMot .soteriologicalReconciliation .participatoryDivineAdoption)
  · cases (hEr .nestorianismTwoSubjects .monophysitismAbsorbedHumanity)
  · cases (hSg .withoutConfusion .withoutDivision)
  · cases (hKn .finiteHistoricalInquiryAndGrowth .commissionedUnderstandingOfSavingPlan)
  · cases (hSign .portrayableFiniteFace .piercedSacredHeartSymbol)
  · cases (hFac .universalPersonalRedemption .piercedSideSalvationSign)

end FormalCCC.Mutants.Pillar1.Incarnation_SonOfGod
