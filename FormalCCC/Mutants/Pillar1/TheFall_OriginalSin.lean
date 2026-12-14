import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.BlindA.Pillar1.TheFall_OriginalSin
import FormalCCC.BlindB.Pillar1.TheFall_OriginalSin
import FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_14_TheFall_OriginalSin`
(`CCC 385..421`, Tier 1, `inBriefBlock_12`):
- Manichaean Co-Eternal Evil & Divine Evil Authorship (`CCC 385, 391, 393, 395`)
- Pelagian Self-Salvation Without Grace & Naturalistic Sin Reduction (`CCC 387, 396, 406, 409, 411..412`)
- Total Depravity Destroying Created Nature Goodness & Freedom (`CCC 385, 405..407`)
- Conflation of Contracted Original Sin with Personal Sin (`CCC 397..398, 402, 404..405`)
- Denial of Infant Baptism Remission & Indelible Character (`CCC 403, 405, 411`)
- One-Element Host & Domain Collapse (`CCC 385, 391, 393, 404, 411`)

Each counter-position (`MUT-1280 .. MUT-1285`, within reserved `MUT-1280..1299`)
is encoded over `CanonicalFallAndOriginalSinModel` and positively refuted under
`CanonicalFallAndOriginalSinBody M` with zero `sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.TheFall_OriginalSin

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.TheFall_OriginalSin
  (SinExplanationKind AngelicUnforgivabilityGround ShatteredOriginalHarmony
   OriginalSinDoctrineKind)
open FormalCCC.BlindB.Pillar1.TheFall_OriginalSin
  (ReductionistSinError FallenWoundAspect OriginalSinHeresyKind
   SocialSinDimension RedemptiveCounterpart)
open FormalCCC.Adjudicated.Pillar1.TheFall_OriginalSin

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
@provenance ccc_id=395 span=0..691 register=R1_ONTOLOGY
Manichaean co-eternal evil dualism mutant (`CCC 385, 391, 393, 395`):
posits an independent co-eternal evil principle, charges God with authoring moral evil,
posits evil-by-nature created substances or hostless privation, blames angelic
unforgivability on deficient divine mercy, or claims Satan can thwart God's reign.
-/
def Mutant_ManichaeanCoEternalEvil (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.privatio.evilOrigin = .coEternalEvilPrinciple ∨
  M.privatio.godIsAuthorOfMoralEvil = true ∨
  M.privatio.providenceDrawsGoodFromEvil = false ∨
  (∃ x : M.privatio.Being, M.privatio.suffersPrivation x ∧ ¬ M.privatio.natureIsGood x) ∨
  (∃ x : M.privatio.Being, M.privatio.isCreatedSubstance x ∧ ¬ M.privatio.natureIsGood x) ∨
  ¬ M.privatio.natureIsGood M.satanHost ∨
  M.angelicUnforgivabilityGround = .defectInInfiniteMercy ∨
  M.creator.isInfinite = false ∨
  M.creator.isSimple = false ∨
  ¬ M.satanFiniteCreatureCannotPreventGodReign

/-- @mutant id=MUT-1280 target=ManichaeanCoEternalEvil target_ccc=[385,391,393,395] -/
theorem refutes_manichaean_coeternal_evil
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    ¬ Mutant_ManichaeanCoEternalEvil M := by
  intro hMut
  have hMan := adjudicated_fall_blocks_manichaeism_and_reductionism M hBody
  have hGod := hBody.godInfinitelyGoodAllWorksGood
  rcases hMut with hco | hauth | hprov | hhost | hcr | hsat | hmerc | hinf | hsimp | hsreign
  · exact hMan.1.1 hco
  · rw [hMan.1.2.2.2.1] at hauth; cases hauth
  · rw [hGod.2.2.2.2.2.2.1] at hprov; cases hprov
  · exact hMan.1.2.1 hhost
  · exact hMan.1.2.2.1 hcr
  · exact hsat hMan.2.1.1
  · exact hMan.2.2.2 hmerc
  · rw [hGod.1] at hinf; cases hinf
  · rw [hGod.2.1] at hsimp; cases hsimp
  · exact hsreign hBody.satanFiniteUnderProvidence.2.2.2.1

/--
@provenance ccc_id=387 span=0..560 register=R3_DEONTIC
@provenance ccc_id=396 span=0..587 register=R3_DEONTIC
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=409 span=0..487 register=R3_DEONTIC
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
@provenance ccc_id=412 span=0..528 register=R1_ONTOLOGY
Pelagian self-salvation without grace and naturalistic sin-reduction mutant
(`CCC 387, 396, 406, 409, 411..412`): adopts Pelagian autonomy, rejects conciliar
teaching, reduces sin to developmental/psychological/cognitive/social flaws, strips
gratuitous grace or authentic graced merit, or denies baptismal filial grace.
-/
def Mutant_PelagianSelfSalvationWithoutGrace (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.doctrineHeld .pelagianNaturalAutonomy ∨
  ¬ M.doctrineHeld .catholicConciliarTeaching ∨
  (∃ e : ReductionistSinError, M.sinExplanationHeld (reductionBToA e)) ∨
  ¬ M.sinExplanationHeld .freeAbuseOfLoveCapacity ∨
  M.originalGrace.gratuitouslyGiven = false ∨
  M.originalGrace.sanctifyingGrace = false ∨
  M.graceCombatCooperation.isAuthenticMerit = false ∨
  M.preFallFreedom.cooperatingWithGrace = false ∨
  M.baptizedLife.isActive = false ∨
  M.baptizedLife.adoptedFilialStatus = false ∨
  ¬ M.newAdamObedientUntoCrossAmendsSuperabundantly

/-- @mutant id=MUT-1281 target=PelagianSelfSalvationWithoutGrace target_ccc=[387,396,406,409,411,412] -/
theorem refutes_pelagian_self_salvation_without_grace
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    ¬ Mutant_PelagianSelfSalvationWithoutGrace M := by
  intro hMut
  have hMan := adjudicated_fall_blocks_manichaeism_and_reductionism M hBody
  have hPel := adjudicated_fall_blocks_pelagianism_and_total_depravity M hBody
  have hWound := hBody.woundedNatureAndBaptismalGrace
  rcases hMut with
    hpel | hnocon | ⟨e, hred⟩ | hnoab | hgr | hsanc | hmer | hpref | hbact | hbad | hnew
  · exact hPel.2.2.1.2.2.2.1 hpel
  · exact hnocon hBody.antiPelagianAndAntiTotalDepravity.1
  · exact hMan.2.2.1 e hred
  · exact hnoab hBody.revelationAntiReductionism.2.1
  · rw [hWound.2.2.2.2.2.2.2.2.1] at hgr; cases hgr
  · rw [hWound.2.2.2.2.2.2.2.1] at hsanc; cases hsanc
  · rw [hBody.sinOfWorldAndCombat.2.2.2.1] at hmer; cases hmer
  · rw [hBody.creaturelyFreedomAndMoralLimits.2.1] at hpref; cases hpref
  · rw [hWound.2.2.2.2.2.1] at hbact; cases hbact
  · rw [hWound.2.2.2.2.2.2.1] at hbad; cases hbad
  · exact hnew hBody.protoevangeliumAndNewAdamEve.2.2.1

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=406 span=0..879 register=R1_ONTOLOGY
@provenance ccc_id=407 span=0..543 register=R3_DEONTIC
Total depravity mutant (`CCC 385, 405..407`): asserts radical corruption destroying
created nature goodness, declares created corporeal human nature intrinsically evil,
claims post-fall human freedom is wholly annihilated, or denies authentic combat freedom.
-/
def Mutant_TotalDepravityDestroysNatureGoodness (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.doctrineHeld .reformationalTotalDepravity ∨
  M.transmission.createdNatureRemainsGood = false ∨
  M.creationGoodness.everyCreatedNatureGood = false ∨
  M.humanNature.bodyIsGood = false ∨
  M.transmission.freedomWoundedNotAnnihilated = false ∨
  M.postFallFreedom.isAuthenticExercise = false ∨
  M.spiritualBattleFreedom.isAuthenticExercise = false ∨
  M.sinFreedom.isAuthenticExercise = false ∨
  ¬ M.devilCaptivityUnderDeathWhileManRemainsFree

/-- @mutant id=MUT-1282 target=TotalDepravityDestroysNatureGoodness target_ccc=[385,405,406,407] -/
theorem refutes_total_depravity_destroys_nature_goodness
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    ¬ Mutant_TotalDepravityDestroysNatureGoodness M := by
  intro hMut
  have hMan := adjudicated_fall_blocks_manichaeism_and_reductionism M hBody
  have hPel := adjudicated_fall_blocks_pelagianism_and_total_depravity M hBody
  rcases hMut with
    htot | hnat | hcg | hbod | hwound | hpost | hbat | hsin | hcap
  · exact hPel.2.2.1.2.2.2.2 htot
  · rw [hPel.2.2.1.1] at hnat; cases hnat
  · rw [hMan.1.2.2.2.2] at hcg; cases hcg
  · rw [← hBody.contractedAnalogicalPropagation.2.1, hPel.2.2.1.2.2.1] at hbod; cases hbod
  · rw [hPel.2.2.1.2.1] at hwound; cases hwound
  · rw [hPel.2.2.2] at hpost; cases hpost
  · rw [hBody.captivityYetRemainingFreedom.2.1] at hbat; cases hbat
  · rw [hBody.revelationAntiReductionism.2.2.2] at hsin; cases hsin
  · exact hcap hBody.captivityYetRemainingFreedom.2.2.1

/--
@provenance ccc_id=397 span=0..253 register=R3_DEONTIC
@provenance ccc_id=398 span=0..406 register=R3_DEONTIC
@provenance ccc_id=402 span=0..488 register=R1_ONTOLOGY
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
Conflation of contracted original sin with committed personal sin mutant
(`CCC 397..398, 402, 404..405`): treats inherited original sin as a personally
committed act, denies propagation or analogical sense, denies deprivation of
original holiness, conflates concupiscence with inherited sin, or treats primal
and subsequent sins as morally non-evil.
-/
def Mutant_ConflatesOriginalSinWithPersonalSin (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.transmission.sinMode = .committedPersonalAct ∨
  M.transmission.transmittedByPropagation = false ∨
  M.transmission.analogicalSenseOfSin = false ∨
  M.transmission.deprivedOfOriginalHolinessAndJustice = false ∨
  M.transmission.isCanonical = false ∨
  ¬ M.properToEachWithoutPersonalFault ∨
  ¬ M.concupiscenceDistinctFromInheritedSin ∨
  M.primalSinAct.evaluateObjective ≠ .morallyEvil ∨
  M.subsequentSinAct.evaluateObjective ≠ .morallyEvil ∨
  M.firstSinDisorderedIntention.allEndsGood = true

/-- @mutant id=MUT-1283 target=ConflatesOriginalSinWithPersonalSin target_ccc=[397,398,402,404,405] -/
theorem refutes_conflates_original_sin_with_personal_sin
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    ¬ Mutant_ConflatesOriginalSinWithPersonalSin M := by
  intro hMut
  have hPel := adjudicated_fall_blocks_pelagianism_and_total_depravity M hBody
  rcases hMut with
    hmode | hprop | hanal | hdepr | hcan | heach | hconc | hprim | hsub | hint
  · exact hPel.2.1.2.1 hmode
  · rw [hPel.2.1.2.2.2] at hprop; cases hprop
  · rw [hPel.2.1.2.2.1] at hanal; cases hanal
  · rw [hBody.woundedNatureAndBaptismalGrace.2.1] at hdepr; cases hdepr
  · rw [hBody.contractedAnalogicalPropagation.1] at hcan; cases hcan
  · exact heach hBody.woundedNatureAndBaptismalGrace.1
  · exact hconc hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.2.2.2.2.2.2
  · exact hprim hPel.1.1
  · exact hsub hPel.1.2.1
  · rw [hPel.1.2.2] at hint; cases hint

/--
@provenance ccc_id=403 span=0..471 register=R2_SACRAMENTAL
@provenance ccc_id=405 span=0..640 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
Denial of infant Baptism remission and *ex opere operato* character mutant
(`CCC 403, 405, 411`): denies validity, liceity, or fruitfulness of infant Baptism,
denies *ex opere operato* independence from minister holiness, strips indelible
non-repeatable character, denies remission of original sin, or denies Mary's
immaculate preservation as New Eve.
-/
def Mutant_DeniesInfantBaptismRemission (M : CanonicalFallAndOriginalSinModel) : Prop :=
  M.infantBaptismConfig.sacrament ≠ .baptism ∨
  M.infantBaptismConfig.isValid = false ∨
  M.infantBaptismConfig.isLicit = false ∨
  M.infantBaptismConfig.isFruitful = false ∨
  M.infantBaptismConfig.recipient.hasFaithOrEcclesialProxy = false ∨
  M.infantBaptismConfig.recipient.freeOfMoralObstacle = false ∨
  (evaluateSacrament M.infantBaptismConfig).character.imprintsCharacter = false ∨
  (evaluateSacrament M.infantBaptismConfig).character.indelible = false ∨
  (evaluateSacrament M.infantBaptismConfig).character.nonRepeatable = false ∨
  ({ M.infantBaptismConfig with
     minister := { M.infantBaptismConfig.minister with isInStateOfGrace := false } }).isValid = false ∨
  ¬ M.infantBaptismForRemissionDespiteNoPersonalSin ∨
  ¬ M.baptismErasesOriginalSinTurnsToGod ∨
  ¬ M.maryNewEvePreservedImmaculateAndSinlessByGrace

/-- @mutant id=MUT-1284 target=DeniesInfantBaptismRemission target_ccc=[403,405,411] -/
theorem refutes_denies_infant_baptism_remission
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    ¬ Mutant_DeniesInfantBaptismRemission M := by
  intro hMut
  have hBap := adjudicated_fall_baptism_and_spiritual_combat M hBody false
  have hCfg := hBody.infantBaptismRemissionRule
  rcases hMut with
    hsac | hval | hlic | hfru | hprox | hobs | himp | hind | hnon | hdon | hrem | heras | hmary
  · exact hsac hCfg.2.2.1
  · rw [hCfg.2.2.2.1] at hval; cases hval
  · rw [hCfg.2.2.2.2.1] at hlic; cases hlic
  · rw [hCfg.2.2.2.2.2.1] at hfru; cases hfru
  · rw [hCfg.2.2.2.2.2.2.1] at hprox; cases hprox
  · rw [hCfg.2.2.2.2.2.2.2] at hobs; cases hobs
  · rw [hBap.2.2.2.1] at himp; cases himp
  · rw [hBap.2.2.2.2.1] at hind; cases hind
  · rw [hBap.2.2.2.2.2.1] at hnon; cases hnon
  · rw [hBap.2.2.2.2.2.2.1] at hdon; cases hdon
  · exact hrem hCfg.2.1
  · exact heras hBody.woundedNatureAndBaptismalGrace.2.2.2.2.2.2.2.2.2.1
  · exact hmary hBody.protoevangeliumAndNewAdamEve.2.2.2.1

/--
@provenance ccc_id=385 span=0..768 register=R1_ONTOLOGY
@provenance ccc_id=391 span=0..426 register=R1_ONTOLOGY
@provenance ccc_id=393 span=0..246 register=R3_DEONTIC
@provenance ccc_id=404 span=0..911 register=R1_ONTOLOGY
@provenance ccc_id=411 span=0..569 register=R1_ONTOLOGY
One-element domain and host collapse mutant (`CCC 385, 391, 393, 404, 411`):
collapses `privatio.Being` into a singleton, equates `satanHost` with `faithfulAngelHost`
or `adamNatureHost` with `immaculateMaryHost`, or collapses `AngelicUnforgivabilityGround`,
`SinMode`, `EvilOriginKind`, `FallenWoundAspect`, or `RedemptiveCounterpart`.
-/
def Mutant_OneElementFallDomainCollapse (M : CanonicalFallAndOriginalSinModel) : Prop :=
  (∀ x y : M.privatio.Being, x = y) ∨
  M.satanHost = M.faithfulAngelHost ∨
  M.adamNatureHost = M.immaculateMaryHost ∨
  (∀ a b : AngelicUnforgivabilityGround, a = b) ∨
  (∀ a b : SinMode, a = b) ∨
  (∀ a b : EvilOriginKind, a = b) ∨
  (∀ a b : FallenWoundAspect, a = b) ∨
  (∀ a b : RedemptiveCounterpart, a = b)

/-- @mutant id=MUT-1285 target=OneElementFallDomainCollapse target_ccc=[385,391,393,404,411] -/
theorem refutes_one_element_fall_domain_collapse
    (M : CanonicalFallAndOriginalSinModel) (hBody : CanonicalFallAndOriginalSinBody M) :
    ¬ Mutant_OneElementFallDomainCollapse M := by
  intro hMut
  have hMan := adjudicated_fall_blocks_manichaeism_and_reductionism M hBody
  rcases hMut with hbeing | hsat | hadam | hang | hsm | hev | hfw | hrc
  · exact hMan.2.1.2.2.1 (hbeing M.satanHost M.faithfulAngelHost)
  · exact hMan.2.1.2.2.1 hsat
  · exact hMan.2.1.2.2.2 hadam
  · cases (hang .irrevocableChoiceCharacter .defectInInfiniteMercy)
  · cases (hsm .contractedOriginalState .committedPersonalAct)
  · cases (hev .privationOfDueGood .coEternalEvilPrinciple)
  · cases (hfw .weakenedNaturalPowers .concupiscenceInclination)
  · cases (hrc .newAdamChristObedient .newEveMaryPreserved)

end FormalCCC.Mutants.Pillar1.TheFall_OriginalSin
