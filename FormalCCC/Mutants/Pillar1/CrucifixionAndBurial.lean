import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar1.CrucifixionAndBurial
import FormalCCC.BlindB.Pillar1.CrucifixionAndBurial
import FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_20_CrucifixionAndBurial`
(`CCC 595..630`, Tier 1, `B18: 619..623` & `B19: 629..630`):
- Collective Deicide Libel, Culpability Collapse & `R4_PASTORAL` Anchor Violation (`CCC 595..598, 618`)
- Fatalism, Manichaean Dualism & Limited-Atonement Exclusion (`CCC 599..605`)
- Monothelite Will Collapse & Passion Filial-Obedience Denial (`CCC 606, 609, 612, 614..617`)
- Donatist Sacramental Invalidity, Nestorian Tomb Split & Corpse Corruption (`CCC 610..611, 624..628`)
- One-Element Domain & Taxonomy Collapse (`CCC 597, 605, 606, 610, 616, 625..626`)

Each counter-position (`MUT-1400 .. MUT-1404`, within reserved `MUT-1400..1419`)
is formalized over `CanonicalCrucifixionAndBurialModel` and positively refuted under
`CanonicalCrucifixionAndBurialBody M` with zero gaps and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.CrucifixionAndBurial

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.CrucifixionAndBurial
  (PassionAgentCategory)
open FormalCCC.BlindB.Pillar1.CrucifixionAndBurial
  (JerusalemStanceKind RedemptiveSacrificeFacet PaschalSacramentalMode ChristBodySoulState)
open FormalCCC.Adjudicated.Pillar1.CrucifixionAndBurial

/--
@provenance ccc_id=595 span=0..700 register=R4_PASTORAL
@provenance ccc_id=596 span=0..815 register=R4_PASTORAL
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=598 span=0..1260 register=R3_DEONTIC
@provenance ccc_id=618 span=0..798 register=R4_PASTORAL
Collective deicide libel, culpability collapse, and `R4_PASTORAL` anchor violation mutant
(`CCC 595..598, 618`): imputes trial guilt to Jerusalem non-participants or later Jewish
generations, declares collective deicide imputation good, collapses ignorant trial acts with
knowing Christian relapse, denies `JerusalemStanceKind`, or breaks `595, 596, 618` anchors.
-/
def Mutant_CollectiveDeicideAndCulpabilityCollapse
    (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.personalLiability .jerusalemNonParticipant ∨
  M.personalLiability .laterGenerationJewishPerson ∨
  M.collectiveGuiltAntiDeicideAct.evaluateObjective ≠ .morallyEvil ∨
  M.collectiveGuiltAntiDeicideAct.isIntegralGood = true ∨
  M.justNonCollectiveJudgmentAct.evaluateObjective ≠ .morallyGood ∨
  M.ignorantTrialActorAct.evaluateSubjectiveCulpability ≠ .nonImputable ∨
  M.christianSinRelapseAct.evaluateSubjectiveCulpability ≠ .fullCulpability ∨
  M.christianSinRelapseAct.evaluateSubjectiveCulpability =
    M.ignorantTrialActorAct.evaluateSubjectiveCulpability ∨
  (∃ st : JerusalemStanceKind, ¬ M.jerusalemStancesPresent st) ∨
  M.r4Anchors.length ≠ 3 ∨
  M.lpa595.anchor.node.cccId ≠ 595 ∨
  M.lpa596.anchor.node.cccId ≠ 596 ∨
  M.lpa618.disposesToOpenReception = false

/-- @mutant id=MUT-1400 target=CollectiveDeicideAndCulpabilityCollapse target_ccc=[595,596,597,598,618] -/
theorem refutes_collective_deicide_and_culpability_collapse
    (M : CanonicalCrucifixionAndBurialModel)
    (hBody : CanonicalCrucifixionAndBurialBody M) :
    ¬ Mutant_CollectiveDeicideAndCulpabilityCollapse M := by
  intro hMut
  have hDeo := adjudicated_crucifixion_deontic_antiDeicide_and_culpability M hBody
  rcases hBody.trialAndDeonticResponsibility with
    ⟨_, _, hlen, _, _, _, hc595, hc596, _, _, _, hd618, hJ1, hJ2, hJ3, _⟩
  rcases hMut with
    hjnp | hlgj | hcol | hcolg | hjst | hign | hrel | hcolsub | ⟨st, hnst⟩ |
    hrlen | hc5 | hc6 | hdo
  · exact hDeo.2.2.1 hjnp
  · exact hDeo.2.2.2.1 hlgj
  · exact hcol hDeo.1
  · rw [hDeo.2.1] at hcolg; cases hcolg
  · exact hjst hDeo.2.2.2.2.2.2.1
  · exact hign hDeo.2.2.2.2.2.1
  · exact hrel hDeo.2.2.2.2.2.2.2.2.1
  · exact hDeo.2.2.2.2.2.2.2.2.2 hcolsub
  · cases st
    · exact hnst hJ1
    · exact hnst hJ2
    · exact hnst hJ3
  · exact hrlen hlen
  · exact hc5 hc595
  · exact hc6 hc596
  · rw [hd618] at hdo; cases hdo

/--
@provenance ccc_id=599 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=600 span=0..538 register=R1_ONTOLOGY
@provenance ccc_id=602 span=0..629 register=R1_ONTOLOGY
@provenance ccc_id=603 span=0..470 register=R1_ONTOLOGY
@provenance ccc_id=604 span=0..327 register=R1_ONTOLOGY
@provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
Fatalism, Manichaean dualism, and limited-atonement exclusion mutant
(`CCC 599..605`): asserts divine causality violates freedom or strips secondary efficacy,
endorses a co-eternal evil principle or makes God author of moral evil, denies original
sin's goodness preservation or Christ's sinlessness, excludes any human person from
universal redemption, or equates the Incarnate Redeemer with a mere creature.
-/
def Mutant_FatalismManichaeismAndLimitedAtonement
    (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.primaryCausality.movesWithoutViolatingFreedom = false ∨
  M.secondaryAgency.genuineCreatedEfficacy = false ∨
  M.privatio.evilOrigin = .coEternalEvilPrinciple ∨
  M.privatio.godIsAuthorOfMoralEvil = true ∨
  M.originalSin.sinMode ≠ .contractedOriginalState ∨
  M.originalSin.createdNatureRemainsGood = false ∨
  M.christology.humanSpec.likeUsExceptSin = false ∨
  ¬ M.universalSalvificWillExcludesNoHuman ∨
  (∃ p : M.HumanPerson, ¬ M.diedForPerson p) ∨
  M.uniqueDivineHumanRedeemer = M.mereSinlessCreature

/-- @mutant id=MUT-1401 target=FatalismManichaeismAndLimitedAtonement target_ccc=[599,600,602,603,604,605] -/
theorem refutes_fatalism_manichaeism_and_limited_atonement
    (M : CanonicalCrucifixionAndBurialModel)
    (hBody : CanonicalCrucifixionAndBurialBody M) :
    ¬ Mutant_FatalismManichaeismAndLimitedAtonement M := by
  intro hMut
  have hPro := adjudicated_crucifixion_providence_not_author_of_evil M hBody
  rcases hBody.salvificPlanAndUniversalRedemption with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, hUniv, _, hAll⟩
  rcases hMut with
    hmov | heff | hdual | hauth | hmode | hgood | hsin | huniv | ⟨p, hnp⟩ | heqred
  · rw [hPro.2.2.1] at hmov; cases hmov
  · rw [hPro.2.2.2.1] at heff; cases heff
  · exact hPro.1 hdual
  · rw [hPro.2.1] at hauth; cases hauth
  · exact hmode hPro.2.2.2.2.1
  · rw [hPro.2.2.2.2.2.1] at hgood; cases hgood
  · rw [hPro.2.2.2.2.2.2] at hsin; cases hsin
  · exact huniv hUniv
  · exact hnp (hAll p)
  · exact hBody.trialAndDeonticResponsibility.1 heqred

/--
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=609 span=0..570 register=R1_ONTOLOGY
@provenance ccc_id=612 span=0..770 register=R1_ONTOLOGY
@provenance ccc_id=614 span=0..397 register=R1_ONTOLOGY
@provenance ccc_id=615 span=0..446 register=R1_ONTOLOGY
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=617 span=0..288 register=R1_ONTOLOGY
Monothelite will collapse and Passion filial-obedience denial mutant
(`CCC 606, 609, 612, 614..617`): collapses or opposes Christ's divine and human wills,
strips `christObedientFreedom` or `christOfferingIntention`, breaks inseparable Trinitarian
operation in the Passion, or denies `RedemptiveSacrificeFacet`, Adam-Christ reversal,
and Trent's justification merit.
-/
def Mutant_MonothelitismAndPassionObedienceDenial
    (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.christology.divineWill = M.christology.humanWill ∨
  M.christology.humanWillCooperatingWithDivine = false ∨
  M.christology.humanWillNotOpposed = false ∨
  M.christObedientFreedom.isAuthenticExercise = false ∨
  M.christOfferingIntention.isDeliberate = false ∨
  M.christOfferingIntention.allEndsGood = false ∨
  ¬ M.christology.trinity.actsAdExtra M.christology.trinity.father M.passionOp ∨
  ¬ M.christology.trinity.actsAdExtra M.christology.trinity.son M.passionOp ∨
  ¬ M.christology.trinity.actsAdExtra M.christology.trinity.holySpirit M.passionOp ∨
  (∃ f : RedemptiveSacrificeFacet, ¬ M.facetsActive f) ∨
  ¬ M.servantSubstitutionAndAdamObedienceReversal ∨
  ¬ M.trentUniqueSalvationSourceMeritedJustification

/-- @mutant id=MUT-1402 target=MonothelitismAndPassionObedienceDenial target_ccc=[606,609,612,614,615,616,617] -/
theorem refutes_monothelitism_and_passion_obedience_denial
    (M : CanonicalCrucifixionAndBurialModel)
    (hBody : CanonicalCrucifixionAndBurialBody M) :
    ¬ Mutant_MonothelitismAndPassionObedienceDenial M := by
  intro hMut
  have hDyo := adjudicated_crucifixion_dyothelite_trinitarian_and_burial_unity M hBody
  rcases hBody.oblationAndDyotheliteObedience with
    ⟨_, _, _, _, _, _, _, _, hOpF, hOpS, hOpHS, _, _,
     hFree, hDel, hEnds, _, _,
     _, _, _, _, _, _, _, _, _, _, hSub, _, _, hFac, hTrent, _⟩
  rcases hMut with
    hwill | hcoop | hnotopp | hfree | hdel | hends | hopf | hops | hophs | ⟨f, hnf⟩ | hsub | htrent
  · exact hDyo.1.1 hwill
  · rw [hDyo.1.2.1] at hcoop; cases hcoop
  · rw [hDyo.1.2.2] at hnotopp; cases hnotopp
  · rw [hFree] at hfree; cases hfree
  · rw [hDel] at hdel; cases hdel
  · rw [hEnds] at hends; cases hends
  · exact hopf hOpF
  · exact hops hOpS
  · exact hophs hOpHS
  · exact hnf (hFac f)
  · exact hsub hSub
  · exact htrent hTrent

/--
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=611 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=624 span=0..603 register=R1_ONTOLOGY
@provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
@provenance ccc_id=627 span=0..669 register=R1_ONTOLOGY
@provenance ccc_id=628 span=0..350 register=R2_SACRAMENTAL
Donatist sacramental invalidity, Nestorian tomb split, and corpse-corruption mutant
(`CCC 610..611, 624..628`): invalidates Eucharist, Holy Orders, or immersion Baptism,
makes sacramental validity depend on ministerial state of grace, strips Holy Orders or
Baptismal indelible character, divides divine and human ownership in the tomb, denies
bodily reunion at Resurrection, or denies preservation from decay (`ChristBodySoulState`).
-/
def Mutant_DonatistSacramentalAndNestorianTombSplit
    (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  M.lastSupperEucharistCfg.isValid = false ∨
  M.apostolicPriesthoodCfg.isValid = false ∨
  M.immersionBaptismCfg.isValid = false ∨
  ({ M.lastSupperEucharistCfg with
       minister := { M.lastSupperEucharistCfg.minister with isInStateOfGrace := false } }).isValid = false ∨
  ({ M.apostolicPriesthoodCfg with
       minister := { M.apostolicPriesthoodCfg.minister with isInStateOfGrace := false } }).isValid = false ∨
  ({ M.immersionBaptismCfg with
       minister := { M.immersionBaptismCfg.minister with isInStateOfGrace := false } }).isValid = false ∨
  (evaluateSacrament M.apostolicPriesthoodCfg).character.indelible = false ∨
  (evaluateSacrament M.immersionBaptismCfg).character.indelible = false ∨
  (evaluateSacrament M.lastSupperEucharistCfg).character.imprintsCharacter = true ∨
  (∃ m : PaschalSacramentalMode, ¬ M.sacramentalModesActive m) ∨
  M.christology.natureOwner M.christology.divineNature ≠
    M.christology.natureOwner M.christology.humanNature ∨
  M.christology.withoutDivision = false ∨
  M.christology.withoutSeparation = false ∨
  M.christology.humanSpec.composition.bodyReunitedAtResurrection = false ∨
  ¬ M.realDeathYetCorpsePreservedFromCorruptionUntilThirdDay ∨
  (∃ st : ChristBodySoulState, ¬ M.bodyStatesOrdered st)

/-- @mutant id=MUT-1403 target=DonatistSacramentalAndNestorianTombSplit target_ccc=[610,611,624,625,626,627,628] -/
theorem refutes_donatist_sacramental_and_nestorian_tomb_split
    (M : CanonicalCrucifixionAndBurialModel)
    (hBody : CanonicalCrucifixionAndBurialBody M) :
    ¬ Mutant_DonatistSacramentalAndNestorianTombSplit M := by
  intro hMut
  have hSac := adjudicated_crucifixion_sacramental_eucharist_orders_baptism M hBody false
  have hDyo := adjudicated_crucifixion_dyothelite_trinitarian_and_burial_unity M hBody
  rcases hBody.sacramentalEconomy with
    ⟨_, hEv, _, _, _, _, hOv, _, _, _, _, _, _, hBv, _, _, _, _, _, _, _, hModes, _⟩
  rcases hBody.burialAndIncorruption with
    ⟨_, _, _, _, _, hNoDiv, hNoSep, _, _, _, _, _, hStates, _, _, hIncorr, _⟩
  rcases hMut with
    hev | hov | hbv | hdone | hdono | hdonb | hindo | hindb | hche | ⟨m, hnm⟩ |
    hown | hdiv | hsep | hreu | hdec | ⟨st, hnst⟩
  · rw [hEv] at hev; cases hev
  · rw [hOv] at hov; cases hov
  · rw [hBv] at hbv; cases hbv
  · rw [hSac.2.2.2.1] at hdone; cases hdone
  · rw [hSac.2.2.2.2.1] at hdono; cases hdono
  · rw [hSac.2.2.2.2.2.1] at hdonb; cases hdonb
  · rw [hSac.2.2.2.2.2.2.1] at hindo; cases hindo
  · rw [hSac.2.2.2.2.2.2.2.1] at hindb; cases hindb
  · rw [hSac.2.2.2.2.2.2.2.2] at hche; cases hche
  · exact hnm (hModes m)
  · exact hown hDyo.2.2.2.1
  · rw [hNoDiv] at hdiv; cases hdiv
  · rw [hNoSep] at hsep; cases hsep
  · rw [hDyo.2.2.2.2.2] at hreu; cases hreu
  · exact hdec hIncorr
  · exact hnst (hStates st)

/--
@provenance ccc_id=597 span=0..1035 register=R3_DEONTIC
@provenance ccc_id=605 span=0..597 register=R1_ONTOLOGY
@provenance ccc_id=606 span=0..751 register=R1_ONTOLOGY
@provenance ccc_id=610 span=0..459 register=R2_SACRAMENTAL
@provenance ccc_id=616 span=0..632 register=R1_ONTOLOGY
@provenance ccc_id=625 span=0..614 register=R1_ONTOLOGY
@provenance ccc_id=626 span=0..594 register=R1_ONTOLOGY
One-element domain and taxonomy collapse mutant (`CCC 597, 605, 606, 610, 616, 625..626`):
collapses `RedemptiveAgent`, `MoralImputabilityCase`, `christology.Nature`, `christology.Will`,
`christology.trinity.DivineHypostasis`, `PassionAgentCategory`, `JerusalemStanceKind`,
`RedemptiveSacrificeFacet`, `PaschalSacramentalMode`, or `ChristBodySoulState` to singletons.
-/
def Mutant_OneElementCrucifixionCollapse
    (M : CanonicalCrucifixionAndBurialModel) : Prop :=
  (∀ r1 r2 : M.RedemptiveAgent, r1 = r2) ∨
  (∀ c1 c2 : M.MoralImputabilityCase, c1 = c2) ∨
  (∀ n1 n2 : M.christology.Nature, n1 = n2) ∨
  (∀ w1 w2 : M.christology.Will, w1 = w2) ∨
  (∀ h1 h2 : M.christology.trinity.DivineHypostasis, h1 = h2) ∨
  (∀ p1 p2 : PassionAgentCategory, p1 = p2) ∨
  (∀ j1 j2 : JerusalemStanceKind, j1 = j2) ∨
  (∀ f1 f2 : RedemptiveSacrificeFacet, f1 = f2) ∨
  (∀ m1 m2 : PaschalSacramentalMode, m1 = m2) ∨
  (∀ s1 s2 : ChristBodySoulState, s1 = s2)

/-- @mutant id=MUT-1404 target=OneElementCrucifixionCollapse target_ccc=[597,605,606,610,616,625,626] -/
theorem refutes_one_element_crucifixion_collapse
    (M : CanonicalCrucifixionAndBurialModel)
    (hBody : CanonicalCrucifixionAndBurialBody M) :
    ¬ Mutant_OneElementCrucifixionCollapse M := by
  intro hMut
  have hDyo := adjudicated_crucifixion_dyothelite_trinitarian_and_burial_unity M hBody
  rcases hMut with
    hred | himp | hnat | hwill | hhyp | hpag | hjst | hfac | hmod | hbst
  · exact hBody.trialAndDeonticResponsibility.1
      (hred M.uniqueDivineHumanRedeemer M.mereSinlessCreature)
  · exact hBody.trialAndDeonticResponsibility.2.1
      (himp M.individualActorCase M.laterCollectiveCase)
  · exact hDyo.2.2.1 (hnat M.christology.divineNature M.christology.humanNature)
  · exact hDyo.1.1 (hwill M.christology.divineWill M.christology.humanWill)
  · exact hDyo.2.1.1 (hhyp M.christology.trinity.father M.christology.trinity.son)
  · cases (hpag .directTrialActor .laterGenerationJewishPerson)
  · cases (hjst .secretImperfectDisciple .politicallyMotivatedAccuser)
  · cases (hfac .paschalDeliveranceLamb .sufferingServantExpiation)
  · cases (hmod .lastSupperMemorialSacrifice .baptismalImmersionBurial)
  · cases (hbst .earthlyPassibleUnion .separatedInDeathYetHypostatic)

end FormalCCC.Mutants.Pillar1.CrucifixionAndBurial
