import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.BlindA.Pillar1.CreationOfMan
import FormalCCC.BlindB.Pillar1.CreationOfMan
import FormalCCC.Adjudicated.Pillar1.CreationOfMan

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_13_CreationOfMan`
(`CCC 355..384`, Tier 1, `inBriefBlock_11`):
- Substance Dualism & Denial of Body-Soul Unity (`CCC 362, 364..365, 367`)
- Traducianism, Soul Pre-Existence & Denial of Immortality (`CCC 363, 366, 368`)
- Sex Inequality, Gender Projection on God & Animal-Partner Conflation (`CCC 369..372`)
- Arbitrary Domination over Creation & Exclusionary Discrimination (`CCC 360..361, 373, 378`)
- One-Element Domain Collapse & Denial of Prelapsarian Integrity (`CCC 355..356, 374..377, 379`)

Each counter-position (`MUT-1260 .. MUT-1264`, within reserved `MUT-1260..1279`)
is encoded over `CanonicalCreationOfManModel` and positively refuted under
`CanonicalCreationOfManBody M` with zero `sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.CreationOfMan

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.CreationOfMan
  (HumanUniquePlaceFacet HumanUnityDimension BiologicalSexKind TripleConcupiscenceKind)
open FormalCCC.BlindB.Pillar1.CreationOfMan
  (SoulTermSense HumanSexMode StewardshipPractice OriginalHarmonyAxis)
open FormalCCC.Adjudicated.Pillar1.CreationOfMan

/--
@provenance ccc_id=362 span=0..365 register=R1_ONTOLOGY
@provenance ccc_id=364 span=0..694 register=R1_ONTOLOGY
@provenance ccc_id=365 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=367 span=0..453 register=R1_ONTOLOGY
Substance dualism and anti-hylomorphic mutant (`CCC 362, 364..365, 367`):
denies single composite human nature, rejects *anima forma corporis*, treats matter or
the body as evil, posits duality within the soul, denies resurrection reunion, or treats
bodily contempt as non-evil.
-/
def Mutant_SubstanceDualismDeniesBodySoulUnity (M : CanonicalCreationOfManModel) : Prop :=
  ¬ M.corporealAndSpiritualUnityWilledWhole ∨
  M.humanNature.hasMaterialBody = false ∨
  M.humanNature.hasSpiritualSoul = false ∨
  M.humanNature.soulIsFormOfBody = false ∨
  M.humanNature.formsSingleHumanNature = false ∨
  M.humanNature.noDualityInSoul = false ∨
  M.humanNature.bodyIsGood = false ∨
  M.humanNature.isCanonical = false ∨
  ¬ M.dutyToHonorBodyForResurrection ∨
  M.bodyHonorAct.evaluateObjective ≠ .morallyGood ∨
  M.bodyDespisingAct.evaluateObjective ≠ .morallyEvil

/-- @mutant id=MUT-1260 target=SubstanceDualismDeniesBodySoulUnity target_ccc=[362,364,365,367] -/
theorem refutes_substance_dualism_denies_body_soul_unity
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    ¬ Mutant_SubstanceDualismDeniesBodySoulUnity M := by
  intro hMut
  have hAnti := adjudicated_creation_anti_dualism_and_anti_traducianism M hBody
  have hWhole := hBody.corporealSpiritualWhole
  have hBod := hBody.bodilyDignityAndHonorDuty
  rcases hMut with hcw | hmat | hsp | hform | hsing | hnod | hgood | hcan | hduty | hhon | hdesp
  · exact hcw hWhole.1
  · rw [hWhole.2.1] at hmat; cases hmat
  · rw [hWhole.2.2.1] at hsp; cases hsp
  · rw [hAnti.2.1] at hform; cases hform
  · rw [hAnti.1] at hsing; cases hsing
  · rw [hAnti.2.2.2.1] at hnod; cases hnod
  · rw [hAnti.2.2.1] at hgood; cases hgood
  · rw [hWhole.2.2.2] at hcan; cases hcan
  · exact hduty hBod.2.1
  · exact hhon hAnti.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hdesp hAnti.2.2.2.2.2.2.2.2.2.2.2.2

/--
@provenance ccc_id=363 span=0..286 register=R1_ONTOLOGY
@provenance ccc_id=366 span=0..270 register=R1_ONTOLOGY
@provenance ccc_id=368 span=0..161 register=R1_ONTOLOGY
Traducianism, soul pre-existence, and mortalism mutant (`CCC 363, 366, 368`):
assigns parental generation or preexistent emanation as the soul's origin, denies
immortality or resurrection reunion, denies supernatural spirit ordering, suppresses
biblical polysemy of soul, or denies the heart as decision center.
-/
def Mutant_TraducianismOrPreexistentSoul (M : CanonicalCreationOfManModel) : Prop :=
  M.humanNature.soulOrigin = .parentalGeneration ∨
  M.humanNature.soulOrigin = .preexistentEmanation ∨
  M.humanNature.soulIsImmortal = false ∨
  M.humanNature.bodyReunitedAtResurrection = false ∨
  M.humanNature.spiritOrderedToSupernaturalEnd = false ∨
  ¬ M.innermostPrincipleBearsImagoPrimacy ∨
  ¬ M.heartIsExistentialCenterOfDecisionForOrAgainstGod ∨
  (∃ s : SoulTermSense, ¬ M.soulPolysemySenses s)

/-- @mutant id=MUT-1261 target=TraducianismOrPreexistentSoul target_ccc=[363,366,368] -/
theorem refutes_traducianism_or_preexistent_soul
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    ¬ Mutant_TraducianismOrPreexistentSoul M := by
  intro hMut
  have hAnti := adjudicated_creation_anti_dualism_and_anti_traducianism M hBody
  rcases hMut with hpar | hpre | himm | hres | hord | hinn | hhrt | ⟨s, hnos⟩
  · exact hAnti.2.2.2.2.2.2.2.1 hpar
  · exact hAnti.2.2.2.2.2.2.2.2.1 hpre
  · rw [hAnti.2.2.2.2.1] at himm; cases himm
  · rw [hAnti.2.2.2.2.2.1] at hres; cases hres
  · rw [hBody.spiritNonDualityAndSupernaturalEnd.2] at hord; cases hord
  · exact hinn hBody.soulSemanticRange.2
  · exact hhrt hBody.heartExistentialCenter
  · exact hnos (hBody.soulSemanticRange.1 s)

/--
@provenance ccc_id=369 span=0..518 register=R1_ONTOLOGY
@provenance ccc_id=370 span=0..301 register=R1_ONTOLOGY
@provenance ccc_id=371 span=0..545 register=R1_ONTOLOGY
@provenance ccc_id=372 span=0..567 register=R1_ONTOLOGY
Sexual inequality, divine gender projection, and animal-partnership conflation mutant
(`CCC 369..372`): denies equal personal dignity or reflection of divine perfections,
decanonizes male or female anthropology, univocally projects creaturely finitude onto
God, collapses divine and human sexed entities, denies complementary communion, or
treats non-human animals as eligible spousal partners.
-/
def Mutant_SexInequalityOrGenderProjection (M : CanonicalCreationOfManModel) : Prop :=
  (∃ s : BiologicalSexKind, ¬ M.personalDignityEqual s ∨ ¬ M.reflectsDivinePerfections s) ∨
  M.creatureProfile.isSexDifferentiated = false ∨
  M.maleAnthropology.isCanonical = false ∨
  M.femaleAnthropology.isCanonical = false ∨
  M.malePerson = M.femalePerson ∨
  M.sexOf M.malePerson = M.sexOf M.femalePerson ∨
  M.divineSubject = M.maleEntity ∨
  M.divineSubject = M.femaleEntity ∨
  (∀ x : M.analogical.Entity,
    M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∨
  M.namedPredicate.isProperlyPurified = false ∨
  ¬ M.godTranscendsSexualDifferentiation ∨
  ¬ M.notHalfMadeButComplementaryCommunionAndProcreativeCooperation ∨
  (∃ p : M.PartnerCandidate, M.isAnimalCreature p ∧ M.eligibleHumanPartner p)

/-- @mutant id=MUT-1262 target=SexInequalityOrGenderProjection target_ccc=[369,370,371,372] -/
theorem refutes_sex_inequality_or_gender_projection
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    ¬ Mutant_SexInequalityOrGenderProjection M := by
  intro hMut
  have hUni := adjudicated_creation_anti_univocity_and_anti_gender_projection M hBody
  have hAnti := adjudicated_creation_anti_dualism_and_anti_traducianism M hBody
  have hEq := hBody.equalDignityAndGoodDifferentiation
  rcases hMut with
    ⟨s, hbad⟩ | hsx | hmcan | hfcan | hmpf | hsex | hdm | hdf | huniv | hpur | htr | hcomp | ⟨p, han, hel⟩
  · rcases hbad with h1 | h2
    · exact h1 (hEq.2.2.2.2.2.2 s).1
    · exact h2 (hEq.2.2.2.2.2.2 s).2
  · rw [hEq.1] at hsx; cases hsx
  · rw [hAnti.2.2.2.2.2.2.2.2.2.1] at hmcan; cases hmcan
  · rw [hAnti.2.2.2.2.2.2.2.2.2.2.1] at hfcan; cases hfcan
  · exact hUni.2.2.2.2.2.2.1 hmpf
  · exact hUni.2.2.2.2.2.2.2.1 hsex
  · exact hUni.1 hdm
  · exact hUni.2.1 hdf
  · exact hUni.2.2.2.1 huniv
  · rw [hUni.2.2.2.2.1] at hpur; cases hpur
  · exact htr hUni.2.2.2.2.2.1
  · exact hcomp hBody.spousalComplementarity
  · exact hUni.2.2.2.2.2.2.2.2 p han hel

/--
@provenance ccc_id=360 span=0..703 register=R1_ONTOLOGY
@provenance ccc_id=361 span=0..156 register=R3_DEONTIC
@provenance ccc_id=373 span=0..373 register=R3_DEONTIC
@provenance ccc_id=378 span=0..234 register=R1_ONTOLOGY
Arbitrary ecological domination and anti-fraternal discrimination mutant
(`CCC 360..361, 373, 378`): permits destructive exploitation of creation, denies
stewardly providence or created secondary efficacy, declares exclusionary discrimination
or destructive domination non-evil, or rejects the fivefold unity of humanity.
-/
def Mutant_ArbitraryDominationOverCreation (M : CanonicalCreationOfManModel) : Prop :=
  M.stewardshipPractices .arbitraryDestructiveDomination ∨
  ¬ M.stewardshipPractices .providentCultivationAndCare ∨
  ¬ M.arbitraryDestructiveDominationForbidden ∨
  ¬ M.stewardshipVocationSharesDivineProvidence ∨
  ¬ M.moralResponsibilityForEntrustedEarth ∨
  M.stewardshipAct.evaluateObjective ≠ .morallyGood ∨
  M.arbitraryDominationAct.evaluateObjective ≠ .morallyEvil ∨
  M.secondarySteward.sustainedByPrimary = false ∨
  M.secondarySteward.genuineCreatedEfficacy = false ∨
  M.solidarityAct.evaluateObjective ≠ .morallyGood ∨
  M.exclusionaryDiscriminationAct.evaluateObjective ≠ .morallyEvil ∨
  (∃ u : HumanUnityDimension, ¬ M.unityAffirmed u)

/-- @mutant id=MUT-1263 target=ArbitraryDominationOverCreation target_ccc=[360,361,373,378] -/
theorem refutes_arbitrary_domination_over_creation
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    ¬ Mutant_ArbitraryDominationOverCreation M := by
  intro hMut
  have hSt := adjudicated_creation_solidarity_and_stewardship M hBody
  have hPr := hBody.providentStewardshipDuty
  rcases hMut with
    hdom | hcare | hforb | hprov | hresp | hstgood | hdombad | hsust | heff | hsol | hexcl | ⟨u, hnou⟩
  · exact hSt.2.2.2.2.2.1 hdom
  · exact hcare hSt.2.2.2.2.1
  · exact hforb hPr.2.2.2.1
  · exact hprov hPr.2.2.1
  · exact hresp hPr.2.2.2.2.1
  · exact hstgood hSt.2.2.1
  · exact hdombad hSt.2.2.2.1
  · rw [hSt.2.2.2.2.2.2.1] at hsust; cases hsust
  · rw [hPr.2.2.2.2.2.2.2.2.2.2.2] at heff; cases heff
  · exact hsol hSt.1
  · exact hexcl hSt.2.1
  · exact hnou (hBody.fivefoldHumanUnity u)

/--
@provenance ccc_id=355 span=0..329 register=R1_ONTOLOGY
@provenance ccc_id=356 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=374 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=375 span=0..305 register=R1_ONTOLOGY
@provenance ccc_id=377 span=0..378 register=R1_ONTOLOGY
@provenance ccc_id=379 span=0..118 register=R1_ONTOLOGY
One-element domain collapse and denial of prelapsarian original harmony mutant
(`CCC 355..356, 374..377, 379`): collapses `analogical.Entity`, `SexBearer`,
`BiologicalSexKind`, or `PartnerCandidate` into singletons, strips gratuitous
original holiness or freedom cooperating with grace, asserts triple concupiscence
or loss-denial before the Fall, or denies creation *ex nihilo*.
-/
def Mutant_OneElementCollapseOrDenialOfOriginalHarmony (M : CanonicalCreationOfManModel) : Prop :=
  (∀ x y : M.analogical.Entity, x = y) ∨
  (∀ x y : M.SexBearer, x = y) ∨
  (∀ p q : M.PartnerCandidate, p = q) ∨
  (∀ s1 s2 : BiologicalSexKind, s1 = s2) ∨
  M.originalSupernaturalLife.isActive = false ∨
  M.originalGrace.gratuitouslyGiven = false ∨
  M.freedom.isAuthenticExercise = false ∨
  M.freedom.cooperatingWithGrace = false ∨
  M.primaryCause.exNihilo = false ∨
  (∃ k : TripleConcupiscenceKind, ¬ M.immuneFromConcupiscence k) ∨
  (∃ ax : OriginalHarmonyAxis, ¬ M.originalHarmonyAxes ax) ∨
  ¬ M.originalHarmonyForeseenYetLostByFirstParentsSin

/-- @mutant id=MUT-1264 target=OneElementCollapseOrDenialOfOriginalHarmony target_ccc=[355,356,374,375,377,379] -/
theorem refutes_one_element_collapse_or_denial_of_original_harmony
    (M : CanonicalCreationOfManModel) (hBody : CanonicalCreationOfManBody M) :
    ¬ Mutant_OneElementCollapseOrDenialOfOriginalHarmony M := by
  intro hMut
  have hUni := adjudicated_creation_anti_univocity_and_anti_gender_projection M hBody
  have hOrig := hBody.originalHolinessAndJustice
  have hFree := hBody.personalCovenantAndFreedom
  rcases hMut with
    hent | hsb | hpc | hsex | hact | hgr | hfr | hcoop | hex | ⟨k, hnok⟩ | ⟨ax, hnoax⟩ | hforf
  · exact hUni.1 (hent M.divineSubject M.maleEntity)
  · exact hUni.2.2.2.2.2.2.1 (hsb M.malePerson M.femalePerson)
  · rcases hBody.willedForEachOtherAndAnimalExclusion.2.2.2 with ⟨m, f, _, _, hne, _, _⟩
    exact hne (hpc m f)
  · cases (hsex .maleSex .femaleSex)
  · rw [hOrig.2.2.1] at hact; cases hact
  · rw [hOrig.2.2.2.2] at hgr; cases hgr
  · rw [hFree.2.2.2.1] at hfr; cases hfr
  · rw [hFree.2.2.2.2.2.2] at hcoop; cases hcoop
  · rw [hBody.gardenCollaborationAndSustenance.2.1] at hex; cases hex
  · exact hnok (hBody.selfMasteryImmuneConcupiscence.2 k)
  · exact hnoax (hBody.tripartiteHarmonyAndImmortality.2 ax)
  · exact hforf hBody.forfeitedByFirstParentsSin

end FormalCCC.Mutants.Pillar1.CreationOfMan
