import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt

/-!
Catalog of unstated Scriptural-Apostolic, Patristic-Ignatian,
Conciliar-Ecclesiological, Canonical-Pastoral, Conciliar-Sacramental, and
Canonical-Disciplinary implicit bridge premises (`IP-1880 .. IP-1885`, reserved
block `1880..1899`) isolated during dual-blind adjudication of Cluster
`P2_12_HolyOrders` (`CCC 1533..1589 -> 1590..1600`, `inBriefBlock_43`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a bare
postulate) with a constructive non-redundancy countermodel verifying that omitting
the bridge leaves its target unprovable even when all body hypotheses hold.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.HolyOrders

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1880 tradition="Scriptural-Apostolic" bridges_ccc=[1536,1538,1555,1562,1573->1590] required_by=[HolyOrdersInBriefPredicates,body_entails_inBrief1590,body_entails_holyOrders_inBrief] rationale="Body 1536, 1538, 1555, 1562, and 1573 present apostolic continuity and laying on of hands across the Church's sacramental rite; summary 1590 additionally invokes Pastoral Epistles testimony (2 Tim 1:6; 1 Tim 3:1; Titus 1:5) attesting to the Spirit's gift through imposed hands and the offices of bishop and presbyter." -/
structure IP1880_PaulineApostolicTestimonyBridge
    (visibleSignLayingHandsAndPrayer : Prop)
    (continuesApostolicMission : Prop)
    (includesEpiscopateAndPresbyterate : Prop)
    (paulineWitnessLayingHands : Prop) : Prop where
  pastoralEpistlesAttestOrdination :
    visibleSignLayingHandsAndPrayer →
    continuesApostolicMission →
    includesEpiscopateAndPresbyterate →
    paulineWitnessLayingHands

/-! @implicit_premise id=IP-1881 tradition="Patristic-Ignatian" bridges_ccc=[1536,1554,1555,1562,1569->1593] required_by=[HolyOrdersInBriefPredicates,body_entails_inBrief1593,body_entails_holyOrders_inBrief] rationale="Body 1554 enumerates three degrees of ordained ministry (bishop, presbyter, deacon); summary 1593 incorporates the Ignatian ecclesiological premise (Ep. Trall. 3,1) that all three degrees belong irreplaceably to the organic constitution of the Church." -/
structure IP1881_IgnatianOrganicNecessityBridge
    (allThreeDegreesConferred : Prop)
    (threeDegreesPairwiseDistinct : Prop)
    (ignatianOrganicNecessity : Prop) : Prop where
  threeDegreesAreOrganicallyIrreplaceable :
    allThreeDegreesConferred →
    threeDegreesPairwiseDistinct →
    ignatianOrganicNecessity

/-! @implicit_premise id=IP-1882 tradition="Conciliar-Ecclesiological" bridges_ccc=[1555,1557,1559,1560,880,882->1594] required_by=[HolyOrdersInBriefPredicates,body_entails_inBrief1594,body_entails_holyOrders_inBrief] rationale="Body 1559 teaches episcopal collegiality and intervention of the Bishop of Rome for lawful conferral; summary 1594 explicitly links that collegial mission to Petrine primacy citing Pillar 1 ecclesiology (CCC 880, 882) that the Pope is the successor of Peter." -/
structure IP1882_PetrineCollegialAuthorityBridge
    (ecclesial : EcclesialCommunion)
    (episcopalFullnessAndCollege : Prop)
    (visibleHeadOfParticularChurch : Prop)
    (collegeUnderPetrineSuccessor : Prop) : Prop where
  collegeActsUnderPetrineHead :
    ecclesial.foundation.petrinePrimacyAndSuccession = true →
    ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true →
    episcopalFullnessAndCollege →
    visibleHeadOfParticularChurch →
    collegeUnderPetrineSuccessor

/-! @implicit_premise id=IP-1883 tradition="Canonical-Pastoral" bridges_ccc=[1562,1564,1567->1595] required_by=[HolyOrdersInBriefPredicates,body_entails_inBrief1595,body_entails_holyOrders_inBrief] rationale="Body 1562, 1564, and 1567 establish that presbyters share sacerdotal dignity in dependence on their bishop within the diocesan presbyterium; summary 1595 adds the canonical determination that the bishop ordinarily entrusts a parish community or specific ecclesial function to each priest." -/
structure IP1883_ParishDeterminateOfficeBridge
    (coWorkerOfEpiscopalOrder : Prop)
    (memberOfDiocesanPresbyterium : Prop)
    (dependentOnBishopCommunion : Prop)
    (parishOrDeterminateOfficeCharge : Prop) : Prop where
  presbyterReceivesParishOrOffice :
    coWorkerOfEpiscopalOrder →
    memberOfDiocesanPresbyterium →
    dependentOnBishopCommunion →
    parishOrDeterminateOfficeCharge

/-! @implicit_premise id=IP-1884 tradition="Conciliar-Sacramental" bridges_ccc=[1569,1570->1596] required_by=[HolyOrdersInBriefPredicates,body_entails_inBrief1596,body_entails_holyOrders_inBrief] rationale="Body 1569 locates deacons in non-sacerdotal service under the bishop while 1570 enumerates liturgical, word, and charitable functions; summary 1596 fuses these two paragraphs into a single normative formula uniting charity, proclamation, and liturgy directly beneath episcopal oversight." -/
structure IP1884_DiaconalAuthoritySynthesisBridge
    (ordainedForServiceNotPriesthood : Prop)
    (performsLiturgyWordCharity : Prop)
    (diaconalServiceUnifiedUnderBishop : Prop) : Prop where
  synthesizeDiakoniaUnderBishop :
    ordainedForServiceNotPriesthood →
    performsLiturgyWordCharity →
    diaconalServiceUnifiedUnderBishop

/-! @implicit_premise id=IP-1885 tradition="Canonical-Disciplinary" bridges_ccc=[1579,1580->1599] required_by=[HolyOrdersInBriefPredicates,body_entails_inBrief1599,body_entails_holyOrders_inBrief] rationale="Body 1579 describes the Latin discipline of choosing celibate men for presbyteral ordination in general terms; summary 1599 states the ordinary canonical prerequisite that candidates freely accept and publicly manifest the intention to remain unmarried." -/
structure IP1885_LatinPresbyterCelibacyNormBridge
    (latinCelibacyRuleActive : Prop)
    (candidateUnmarried : Prop)
    (latinPresbyterFreePublicCelibacy : Prop) : Prop where
  freePublicCelibacyRequiredNormally :
    latinCelibacyRuleActive →
    candidateUnmarried →
    latinPresbyterFreePublicCelibacy

/-! ### Non-Redundancy Countermodels (`IP-1880 .. IP-1885`) -/

/-- Countermodel helper for `IP-1880`: body premises hold without concluding Pastoral Epistles witness. -/
theorem ip1880_non_redundant :
    ∃ (a b c d : Prop),
      a ∧ b ∧ c ∧ ¬ d ∧
      (IP1880_PaulineApostolicTestimonyBridge a b c d → False) := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.pastoralEpistlesAttestOrdination trivial trivial trivial

/-- Countermodel helper for `IP-1881`: distinct ordained degrees do not trivially yield Ignatian necessity. -/
theorem ip1881_non_redundant :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1881_IgnatianOrganicNecessityBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.threeDegreesAreOrganicallyIrreplaceable trivial trivial

/-- Countermodel helper for `IP-1882`: Petrine foundation and college premises hold without concluding `1594` target. -/
theorem ip1882_non_redundant (ecclesial : EcclesialCommunion)
    (hpet : ecclesial.foundation.petrinePrimacyAndSuccession = true)
    (hcol : ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true) :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1882_PetrineCollegialAuthorityBridge ecclesial a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.collegeActsUnderPetrineHead hpet hcol trivial trivial

/-- Countermodel helper for `IP-1883`: presbyterium communion holds without concluding parish assignment. -/
theorem ip1883_non_redundant :
    ∃ (a b c d : Prop),
      a ∧ b ∧ c ∧ ¬ d ∧
      (IP1883_ParishDeterminateOfficeBridge a b c d → False) := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.presbyterReceivesParishOrOffice trivial trivial trivial

/-- Countermodel helper for `IP-1884`: non-sacerdotal service and tasks do not trivially entail unified `1596` formula. -/
theorem ip1884_non_redundant :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1884_DiaconalAuthoritySynthesisBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.synthesizeDiakoniaUnderBishop trivial trivial

/-- Countermodel helper for `IP-1885`: general Latin celibacy norm and unmarried status do not trivially imply public manifestation. -/
theorem ip1885_non_redundant :
    ∃ (a b c : Prop),
      a ∧ b ∧ ¬ c ∧
      (IP1885_LatinPresbyterCelibacyNormBridge a b c → False) := by
  refine ⟨True, True, False, trivial, trivial, id, ?_⟩
  intro h
  exact h.freePublicCelibacyRequiredNormally trivial trivial

end FormalCCC.ImplicitPremises.Pillar2.HolyOrders
