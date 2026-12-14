import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar1.JesusChristTitles
import FormalCCC.Adjudicated.Pillar1.JesusChristTitles

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_15_JesusChristTitles`
(`CCC 422..455`, Tier 2, `inBriefBlock_13`):
- Arian & Subordinationist Denial of *Kyrios* & Eternal Sonship (`CCC 431, 441, 443..449`)
- Adoptionist Separation of Jesus from Christ & Political Messianism (`CCC 423, 436..440`)
- Denial of Universal Salvific Name & Petrine Ecclesial Confession (`CCC 424, 430, 432..434`)
- Statist Totalitarian Usurpation & `R4_PASTORAL` Anchor Violation (`CCC 425..429, 435, 450..451`)
- One-Element Domain Collapse Across Titles Carriers (`CCC 431..446`)

Each counter-position (`MUT-1300 .. MUT-1304`, within reserved `MUT-1300..1319`)
is formalized over `CanonicalJesusChristTitlesModel` and positively refuted under
`CanonicalJesusChristTitlesBody M` with zero gaps and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.JesusChristTitles

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.JesusChristTitles
  (HolyNamePrayerMode MessianicOfficeKind MessianicAnointingPole SonshipOrderKind)
open FormalCCC.Adjudicated.Pillar1.JesusChristTitles

/--
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=445 span=0..334 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
@provenance ccc_id=449 span=0..345 register=R1_ONTOLOGY
Arian and subordinationist mutant (`CCC 431, 441, 445..449`): denies the Son's
identity of divine *Ousia* or eternal generation from the Father, equates Father
and Son into modalism, collapses eternal Sonship to creaturely adoption, grants
sin-forgiveness or divinity to a mere creature, or withholds equal divine honor
due to Jesus as *Kyrios*.
-/
def Mutant_ArianAndSubordinationistKyrios (M : CanonicalJesusChristTitlesModel) : Prop :=
  M.trinity.ousiaOf M.trinity.son ≠ M.trinity.godOusia ∨
  M.trinity.ousiaOf M.trinity.father ≠ M.trinity.ousiaOf M.trinity.son ∨
  M.trinity.father = M.trinity.son ∨
  M.trinity.personalPropriety M.trinity.son ≠ .filiation ∨
  ¬ M.trinity.generates M.trinity.father M.trinity.son ∨
  M.fatherEntity = M.createdKingOrAngelEntity ∨
  M.canForgiveSin M.mereCreatureAgent ∨
  M.isDivineAgent M.mereCreatureAgent ∨
  ¬ M.equalDivinePowerHonorGloryDueAsFormOfGod

/-- @mutant id=MUT-1300 target=ArianAndSubordinationistKyrios target_ccc=[431,441,445,446,449] -/
theorem refutes_arian_and_subordinationist_kyrios
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    ¬ Mutant_ArianAndSubordinationistKyrios M := by
  intro hMut
  have hCoh := adjudicated_titles_doctrinal_and_deontic_coherence M hBody
  have hName := hBody.nameJesusSaviorDoctrine
  have hSon := hBody.onlySonOfGodDoctrine
  have hLord := hBody.lordKyriosAndDeonticDoctrine
  rcases hLord with
    ⟨_, _, hOusF, hOusS, hFS, _, _, _, _, _, hEqHon, _⟩
  rcases hSon with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hProp, hGen⟩
  rcases hMut with hSGod | hOusNe | hMod | hFil | hNoGen | hEnt | hForg | hDiv | hHon
  · exact hSGod hOusS
  · exact hOusNe (hOusF.trans hOusS.symm)
  · exact hFS hMod
  · exact hFil hProp
  · exact hNoGen hGen
  · exact hCoh.2.2.2.2.2.1 hEnt
  · exact hCoh.1 hForg
  · exact hName.2.2.2.2.2.2.2.2.1 hDiv
  · exact hHon hEqHon

/--
@provenance ccc_id=423 span=0..606 register=R1_ONTOLOGY
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=439 span=0..339 register=R1_ONTOLOGY
@provenance ccc_id=440 span=0..762 register=R1_ONTOLOGY
Adoptionist separation and political messianism mutant (`CCC 423, 436..440`):
withholds one of the three messianic offices from Jesus, collapses distinct office
witnesses or Irenaean anointing poles, reduces messiahship to purely political
rule, denies Christ's virginal Spirit-conception or corporeal flesh, or severs
the assumed human nature from the personal ownership of the Son.
-/
def Mutant_AdoptionistAndPoliticalMessianism (M : CanonicalJesusChristTitlesModel) : Prop :=
  (∃ o : MessianicOfficeKind, ¬ M.officeFulfilledByJesus o) ∨
  (∃ o1 o2 : MessianicOfficeKind, o1 ≠ o2 ∧ M.officeWitness o1 = M.officeWitness o2) ∨
  (∃ p1 p2 : MessianicAnointingPole, p1 ≠ p2 ∧ M.polePerson p1 = M.polePerson p2) ∨
  M.isPurelyPoliticalMessianism = true ∨
  ¬ M.virginalSpiritConceptionInMary ∨
  ¬ M.trueKingshipRevealedOnCross ∨
  M.union.humanSpec.trueCorporealFlesh = false ∨
  M.union.natureOwner M.union.humanNature ≠ M.union.trinity.son

/-- @mutant id=MUT-1301 target=AdoptionistAndPoliticalMessianism target_ccc=[423,436,438,439,440] -/
theorem refutes_adoptionist_and_political_messianism
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    ¬ Mutant_AdoptionistAndPoliticalMessianism M := by
  intro hMut
  rcases hBody.christMessiahDoctrine with
    ⟨hOff, hOffInj, _, _, _, hVirg, _, _, _, _, hPolInj, _, _, _, _, hPol, _, _, hCross, _⟩
  have hInc := hBody.historicalIncarnationWithoutChalcedonLeak
  rcases hMut with
    ⟨o, hNoOff⟩ | ⟨o1, o2, hne, heq⟩ | ⟨p1, p2, hne, heq⟩ | hRed | hNoVirg | hNoCross | hFl | hOwn
  · exact hNoOff (hOff o)
  · exact hOffInj o1 o2 hne heq
  · exact hPolInj p1 p2 hne heq
  · rw [hPol] at hRed; cases hRed
  · exact hNoVirg hVirg
  · exact hNoCross hCross
  · rw [hInc.2.2.2] at hFl; cases hFl
  · exact hOwn hInc.2.2.1

/--
@provenance ccc_id=424 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=430 span=0..371 register=R1_ONTOLOGY
@provenance ccc_id=432 span=0..394 register=R1_ONTOLOGY
@provenance ccc_id=433 span=0..424 register=R1_ONTOLOGY
@provenance ccc_id=434 span=0..308 register=R1_ONTOLOGY
Universal salvific Name and Petrine rock denial mutant (`CCC 424, 430, 432..434`):
denies *Yeshua* identity and mission, denies `Acts 4:12` exclusivity or universal
invocation of the Name, rejects mercy-seat expiation or Resurrection supremacy
over evil spirits, or severs Petrine primacy and apostolic deposit from the Church.
-/
def Mutant_DenialOfUniversalSalvificName (M : CanonicalJesusChristTitlesModel) : Prop :=
  ¬ M.jesusHebrewGodSaves ∨
  ¬ M.identityAndMissionUnifiedInName ∨
  ¬ M.universalAccessToInvokeJesusName ∨
  ¬ M.noOtherNameUnderHeavenActs4_12 ∨
  ¬ M.christExpiatoryBloodReconcilesWorld ∨
  ¬ M.resurrectionManifestsNameAboveEveryName ∨
  M.ecclesial.foundation.petrinePrimacyAndSuccession = false ∨
  M.ecclesial.foundation.preservesApostolicDepositOfFaith = false

/-- @mutant id=MUT-1302 target=DenialOfUniversalSalvificName target_ccc=[424,430,432,433,434] -/
theorem refutes_denial_of_universal_salvific_name
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    ¬ Mutant_DenialOfUniversalSalvificName M := by
  intro hMut
  rcases hBody.nameJesusSaviorDoctrine with
    ⟨hHeb, _, hId, _, _, _, _, _, _, _, _, _, hUniv, hActs, _, hExp, hRes, _⟩
  have hPet := hBody.petrineConfessionAndRock
  rcases hMut with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact h1 hHeb
  · exact h2 hId
  · exact h3 hUniv
  · exact h4 hActs
  · exact h5 hExp
  · exact h6 hRes
  · rw [hPet.2.2.2.2.1] at h7; cases h7
  · rw [hPet.2.2.2.2.2] at h8; cases h8

/--
@provenance ccc_id=425 span=0..906 register=R4_PASTORAL
@provenance ccc_id=428 span=0..370 register=R4_PASTORAL
@provenance ccc_id=450 span=0..440 register=R3_DEONTIC
@provenance ccc_id=451 span=0..289 register=R4_PASTORAL
Statist totalitarian usurpation and `R4_PASTORAL` anchor violation mutant
(`CCC 425..429, 435, 450..451`): excuses absolute surrender of conscience to
earthly powers as morally good or non-evil, corrupts ordered civic loyalty,
invalidates `baptismalConfessionAct`, or breaks `R4_PASTORAL` anchors (`425..429,
435, 451`) and liturgical prayer disposition.
-/
def Mutant_StatistTotalitarianUsurpationAndPastoralViolation
    (M : CanonicalJesusChristTitlesModel) : Prop :=
  M.absolutizedEarthlySubmissionAct.evaluateObjective ≠ .morallyEvil ∨
  M.absolutizedEarthlySubmissionAct.isIntegralGood = true ∨
  M.orderedCivicObedienceAct.evaluateObjective ≠ .morallyGood ∨
  M.baptismalConfessionAct.isIntegralGood = false ∨
  ¬ M.submitFreedomOnlyToGodFatherAndLordJesusChrist ∨
  M.lpa425.anchor.node.cccId ≠ 425 ∨
  M.lpa425.disposesToOpenReception = false ∨
  M.pa426.node.cccId ≠ 426 ∨
  M.pa427.node.cccId ≠ 427 ∨
  M.lpa428.anchor.node.cccId ≠ 428 ∨
  M.lpa428.disposesToOpenReception = false ∨
  M.pa429.node.cccId ≠ 429 ∨
  M.pa435.node.cccId ≠ 435 ∨
  M.lpa451.anchor.node.cccId ≠ 451 ∨
  M.lpa451.disposesToOpenReception = false ∨
  (∃ m : HolyNamePrayerMode, ¬ M.holyNamePrayerActive m)

/-- @mutant id=MUT-1303 target=StatistTotalitarianUsurpationAndPastoralViolation target_ccc=[425,428,450,451] -/
theorem refutes_statist_totalitarian_usurpation_and_pastoral_violation
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    ¬ Mutant_StatistTotalitarianUsurpationAndPastoralViolation M := by
  intro hMut
  have hCoh := adjudicated_titles_doctrinal_and_deontic_coherence M hBody
  rcases hBody.lordKyriosAndDeonticDoctrine with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSub, _, _, _, _, _, _, hBap⟩
  rcases hBody.pastoralAnchorsIntact with
    ⟨h425, _, hd425, _, h426, _, _, _, h427, _, _, _, h428, _, hd428, _, h429, _, _, _,
     h435, _, hModes, h451, _, hd451, _⟩
  rcases hMut with
    hEv | hInt | hCiv | hConf | hFree |
    i425 | o425 | i426 | i427 | i428 | o428 | i429 | i435 | i451 | o451 | ⟨m, hm⟩
  · exact hEv hCoh.2.2.2.2.2.2.2.1
  · rw [hCoh.2.2.2.2.2.2.2.2] at hInt; cases hInt
  · exact hCiv hCoh.2.2.2.2.2.2.1
  · rw [hBap] at hConf; cases hConf
  · exact hFree hSub
  · exact i425 h425
  · rw [hd425] at o425; cases o425
  · exact i426 h426
  · exact i427 h427
  · exact i428 h428
  · rw [hd428] at o428; cases o428
  · exact i429 h429
  · exact i435 h435
  · exact i451 h451
  · rw [hd451] at o451; cases o451
  · exact hm (hModes m)

/--
@provenance ccc_id=431 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=435 span=0..438 register=R4_PASTORAL
@provenance ccc_id=436 span=0..729 register=R1_ONTOLOGY
@provenance ccc_id=438 span=0..630 register=R1_ONTOLOGY
@provenance ccc_id=441 span=0..508 register=R1_ONTOLOGY
@provenance ccc_id=446 span=0..401 register=R1_ONTOLOGY
One-element domain collapse mutant (`CCC 431..446`): collapses `ForgivenessAgent`,
`trinity.DivineHypostasis`, `analogy.Entity`, `MessianicOfficeKind`,
`MessianicAnointingPole`, `OTAdoptiveSonshipRecipient`, `SonshipOrderKind`, or
`HolyNamePrayerMode` into singleton types.
-/
def Mutant_OneElementTitlesCollapse (M : CanonicalJesusChristTitlesModel) : Prop :=
  (∀ a1 a2 : M.ForgivenessAgent, a1 = a2) ∨
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2) ∨
  (∀ e1 e2 : M.analogy.Entity, e1 = e2) ∨
  (∀ o1 o2 : MessianicOfficeKind, o1 = o2) ∨
  (∀ p1 p2 : MessianicAnointingPole, p1 = p2) ∨
  (∀ r1 r2 : OTAdoptiveSonshipRecipient, r1 = r2) ∨
  (∀ s1 s2 : SonshipOrderKind, s1 = s2) ∨
  (∀ m1 m2 : HolyNamePrayerMode, m1 = m2)

/-- @mutant id=MUT-1304 target=OneElementTitlesCollapse target_ccc=[431,435,436,438,441,446] -/
theorem refutes_one_element_titles_collapse
    (M : CanonicalJesusChristTitlesModel) (hBody : CanonicalJesusChristTitlesBody M) :
    ¬ Mutant_OneElementTitlesCollapse M := by
  intro hMut
  have hCoh := adjudicated_titles_doctrinal_and_deontic_coherence M hBody
  have hName := hBody.nameJesusSaviorDoctrine
  rcases hMut with hAg | hHyp | hEnt | hOff | hPol | hOt | hSon | hPray
  · exact hName.2.2.2.2.2.2.2.2.1 (hAg M.godAgent M.mereCreatureAgent ▸ hName.2.2.2.2.2.2.2.1)
  · exact hBody.lordKyriosAndDeonticDoctrine.2.2.2.2.1 (hHyp M.trinity.father M.trinity.son)
  · exact hCoh.2.2.2.2.2.1 (hEnt M.fatherEntity M.createdKingOrAngelEntity)
  · cases (hOff .king .priest)
  · cases (hPol .anointerFather .anointedSon)
  · cases (hOt .angels .promisedDavidicKings)
  · cases (hSon .otAdoptiveCreaturelyIntimacy .eternalNaturalDivineSonship)
  · cases (hPray .liturgicalConclusionFormula .martyrFinalInvocation)

end FormalCCC.Mutants.Pillar1.JesusChristTitles
