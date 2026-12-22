import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Pastoral

/-!
Catalog of unstated Scriptural, Tridentine-Scholastic, Canonical-Precept,
and Eschatological-Liturgical implicit bridge premises (`IP-1820 .. IP-1825`,
reserved block `1820..1839`) isolated during dual-blind adjudication of Cluster
`P2_09_SacramentOfEucharist` (`CCC 1322..1405 -> 1406..1419`, `inBriefBlock_40`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a bare
postulate) with a constructive non-redundancy countermodel verifying that omitting
the bridge leaves its target unprovable even when all body hypotheses hold.
Note: `CCC 1411` (bishop/priest required for consecration) is NOT placed in this
catalog because it is directly derivable from `Kernel.non_ordained_cannot_consecrate`.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.SacramentOfEucharist

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1820 tradition="Johannine-Scriptural" bridges_ccc=[1336,1384,1402->1406] required_by=[SacramentOfEucharistInBriefPredicates,body_entails_inBrief1406,body_entails_sacramentOfEucharist_inBrief] rationale="Body paragraphs 1336, 1384, and 1402 evoke the Lord's invitation and immortality theme; summary 1406 explicitly invokes the Bread of Life discourse (Jn 6:51, 54, 56) as an autonomous scriptural premise linking worthy eating to abiding life and eternal salvation." -/
structure IP1820_JohannineBreadOfLifeBridge
    (lordInvitesToReceive : Prop)
    (medicineOfImmortalitySign : Prop)
    (citesJohnSixEternalLife : Prop) : Prop where
  invitationAndImmortalityYieldJohnSixClaim :
    lordInvitesToReceive →
    medicineOfImmortalitySign →
    citesJohnSixEternalLife

/-! @implicit_premise id=IP-1821 tradition="Tridentine-Metaphysical" bridges_ccc=[1375,1376,1377->1413] required_by=[SacramentOfEucharistInBriefPredicates,body_entails_inBrief1413,body_entails_sacramentOfEucharist_inBrief] rationale="Summary 1413 explicitly invokes the Council of Trent's DS 1640 and 1651 dogmatic framing identifying total substantial conversion of bread and wine under enduring species with the precise technical term transubstantiation." -/
structure IP1821_TridentineTransubstantiationBridge
    (ep : EucharisticPresence)
    (substanceConvertedToWholeChrist : Prop)
    (accidentsEndureWhileSpeciesRemain : Prop)
    (tridentineDogmaticTransubstantiation : Prop) : Prop where
  conversionAndEnduringSpeciesYieldDogmaticTerm :
    ep.transubstantiation.presenceMode = .substantialTransubstantiation →
    substanceConvertedToWholeChrist →
    accidentsEndureWhileSpeciesRemain →
    tridentineDogmaticTransubstantiation

/-! @implicit_premise id=IP-1822 tradition="Tridentine-Scholastic" bridges_ccc=[1367,1371,1372->1414] required_by=[SacramentOfEucharistInBriefPredicates,body_entails_inBrief1414,body_entails_sacramentOfEucharist_inBrief] rationale="Body 1367 and 1371 teach that the unbloody sacrifice is propitiatory and offered for living and faithful departed; summary 1414 condenses this into reparation for sins and obtaining spiritual and temporal benefits from the Father." -/
structure IP1822_SacrificialReparationAndBenefitsBridge
    (trulyPropitiatory : Prop)
    (offeredForFaithfulDeparted : Prop)
    (reparationForSinsAndBenefits : Prop) : Prop where
  propitiationAndDepartedYieldReparationAndBenefits :
    trulyPropitiatory →
    offeredForFaithfulDeparted →
    reparationForSinsAndBenefits

/-! @implicit_premise id=IP-1823 tradition="Canonical-Precept" bridges_ccc=[1388,1389->1417] required_by=[SacramentOfEucharistInBriefPredicates,body_entails_inBrief1417,body_entails_sacramentOfEucharist_inBrief] rationale="Body 1388 encourages frequent reception and 1389 states the precept of Sunday attendance and annual Easter-season reception; summary 1417 explicitly operationalizes this as a binding minimum frequency of once per year alongside frequent-reception recommendation." -/
structure IP1823_AnnualFrequencyPreceptBridge
    (frequentCommunionRecommended : Prop)
    (sundayAndAnnualPrecept : Prop)
    (minimumOncePerYearEasterObligation : Prop) : Prop where
  recommendationAndPreceptYieldAnnualMinimum :
    frequentCommunionRecommended →
    sundayAndAnnualPrecept →
    minimumOncePerYearEasterObligation

/-! @implicit_premise id=IP-1824 tradition="Magisterial-Liturgical" bridges_ccc=[1378,1379,1380->1418] required_by=[SacramentOfEucharistInBriefPredicates,body_entails_inBrief1418,body_entails_sacramentOfEucharist_inBrief] rationale="Body 1378..1380 ground latria worship and tabernacle reservation (with 1380 in R4_PASTORAL); summary 1418 imports Paul VI's Mysterium Fidei 66 teaching that visits to the Blessed Sacrament express gratitude, affection, and due adoration." -/
structure IP1824_MysteriumFideiAdorationVisitBridge
    (anchor1380 : PastoralAnchor)
    (worshipOfLatriaDue : Prop)
    (tabernacleReservationMaintained : Prop)
    (visitExpressesGratitudeLoveDuty : Prop) : Prop where
  latriaAndReservationYieldVisitDuty :
    anchor1380.node.cccId = 1380 →
    worshipOfLatriaDue →
    tabernacleReservationMaintained →
    visitExpressesGratitudeLoveDuty

/-! @implicit_premise id=IP-1825 tradition="Eschatological-Mariological" bridges_ccc=[1370,1402,1403,1404->1419] required_by=[SacramentOfEucharistInBriefPredicates,body_entails_inBrief1419,body_entails_sacramentOfEucharist_inBrief] rationale="Body 1370 notes union with Mary and the saints while 1402..1404 stress future glory and veiled anticipation; summary 1419 synthesizes these by naming identification with the Heart of Christ and heavenly liturgical communion alongside Mary and the saints." -/
structure IP1825_HeavenlyHeartAndMarianCommunionBridge
    (eschatology : EschatologicalJudgment)
    (pledgeOfLifeToCome : Prop)
    (unitesMaryAndSaintsInGlory : Prop)
    (identifiesWithChristsHeartAndHeavenlyAssembly : Prop) : Prop where
  pledgeAndHeavenlyUnionYieldHeartIdentification :
    eschatology.newHeavensAndNewEarth = true →
    pledgeOfLifeToCome →
    unitesMaryAndSaintsInGlory →
    identifiesWithChristsHeartAndHeavenlyAssembly

/-! ### Non-Redundancy Countermodels (`IP-1820 .. IP-1825`) -/

/-- Countermodel for `IP-1820`: body invitation and immortality premises do not entail Jn 6 claim. -/
theorem ip1820_non_redundant :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1820_JohannineBreadOfLifeBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.invitationAndImmortalityYieldJohnSixClaim trivial trivial

/-- Countermodel for `IP-1821`: transubstantiation mode and body flags do not trivially entail DS framing. -/
theorem ip1821_non_redundant (ep : EucharisticPresence) :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1821_TridentineTransubstantiationBridge ep a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.conversionAndEnduringSpeciesYieldDogmaticTerm
    ep.transubstantiation.modeIsTransubstantiation trivial trivial

/-- Countermodel for `IP-1822`: propitiation and departed offering do not trivially entail reparation/benefits claim. -/
theorem ip1822_non_redundant :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1822_SacrificialReparationAndBenefitsBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.propitiationAndDepartedYieldReparationAndBenefits trivial trivial

/-- Countermodel for `IP-1823`: recommendation and general precept do not trivially entail annual minimum. -/
theorem ip1823_non_redundant :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1823_AnnualFrequencyPreceptBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.recommendationAndPreceptYieldAnnualMinimum trivial trivial

/-- Countermodel for `IP-1824`: pastoral anchor `1380`, latria, and reservation do not trivially entail MF 66 visit claim. -/
theorem ip1824_non_redundant (anchor1380 : PastoralAnchor)
    (hid : anchor1380.node.cccId = 1380) :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1824_MysteriumFideiAdorationVisitBridge anchor1380 a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.latriaAndReservationYieldVisitDuty hid trivial trivial

/-- Countermodel for `IP-1825`: pledge and heavenly union do not trivially entail Heart identification claim. -/
theorem ip1825_non_redundant (eschatology : EschatologicalJudgment)
    (hnew : eschatology.newHeavensAndNewEarth = true) :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1825_HeavenlyHeartAndMarianCommunionBridge eschatology a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.pledgeAndHeavenlyUnionYieldHeartIdentification hnew trivial trivial

end FormalCCC.ImplicitPremises.Pillar2.SacramentOfEucharist
