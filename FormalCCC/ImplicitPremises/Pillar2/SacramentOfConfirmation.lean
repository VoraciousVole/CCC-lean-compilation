import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Sacramental

/-!
Catalog of unstated scriptural, liturgical, and canonical bridge premises
discovered during independent verification and adjudication of `P2_08_SacramentOfConfirmation`
(`CCC 1285..1321`, body `1285..1314` -> *In Brief* block `B39` `1315..1321`).

Reserved IP range: `IP-1800..IP-1819`.
Every entry (`IP-1800..IP-1804`) isolates a genuinely non-redundant premise
verified directly against `data/normalized/paragraphs.jsonl`:
- `IP-1800`: Acts 8:14-17 Samaritan episode narrating Peter and John (`1288 -> 1315`).
- `IP-1801`: Eastern immediate Eucharist following infant Confirmation (`1290, 1298, 1312 -> 1318`).
- `IP-1802`: Confirmand's explicit personal intention to receive (`1309..1310 -> 1319`).
- `IP-1803`: Dual ecclesial and temporal-affairs witness scope (`1303, 1309 -> 1319`).
- `IP-1804`: General norm of celebrating Confirmation during the Eucharist (`1298, 1285 -> 1321`).

Note: `CCC 1304` explicitly mentions imprinting the character on the soul and
receiving the sacrament only once, so `1317` closes directly with zero bridge premise;
similarly `1316` and `1320` close directly from `1285, 1294, 1300, 1303`.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.SacramentOfConfirmation

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1800 tradition="Scriptural-Apostolic" bridges_ccc=[1288->1315] required_by=[ConfirmationInBriefPredicates] rationale="CCC 1288 states generally that the apostles imparted the Spirit by laying on of hands and cites Hebrews; summary 1315 specifically quotes the Acts 8 Samaritan mission of Peter and John." -/
structure IP1800_ActsSamaritanNarration
    (apostolicLayingOnOfHandsWitnessed actsSamaritanNarration : Prop) : Prop where
  apostolicOriginInstantiatedByActs8 :
    apostolicLayingOnOfHandsWitnessed → actsSamaritanNarration

/-! @implicit_premise id=IP-1801 tradition="Liturgical-Eastern" bridges_ccc=[1290,1298,1312->1318] required_by=[ConfirmationInBriefPredicates] rationale="CCC 1290 and 1312 pair Eastern Baptism with immediate Confirmation, while 1298 links immediate Eucharist only to adult initiation; summary 1318 generalizes immediate Eucharistic participation across Eastern initiation." -/
structure IP1801_EasternImmediateEucharistSequence
    (easternDoubleSacrament adultImmediateEucharist
     easternImmediateEucharist : Prop) : Prop where
  easternTriadUnityExtendsEucharist :
    easternDoubleSacrament → adultImmediateEucharist → easternImmediateEucharist

/-! @implicit_premise id=IP-1802 tradition="Canonical-Sacramental" bridges_ccc=[1309,1310->1319] required_by=[ConfirmationInBriefPredicates] rationale="CCC 1309..1310 prescribe union with Christ, grace state, penance, and prayer without explicitly naming the recipient's personal intention; summary 1319 specifies intending to receive for age-of-reason candidates." -/
structure IP1802_ConfirmandPersonalIntention
    (Person : Type)
    (preparedAndDisposed confirmandPersonalIntention : Person → Prop) : Prop where
  disposedAgeOfReasonHoldsIntention :
    ∀ p : Person, preparedAndDisposed p → confirmandPersonalIntention p

/-! @implicit_premise id=IP-1803 tradition="Ecclesiological-Laity" bridges_ccc=[1303,1309->1319] required_by=[ConfirmationInBriefPredicates] rationale="CCC 1303 and 1309 speak of bold faith witness and apostolic duty without partitioning ecclesial and temporal arenas; summary 1319 explicitly scopes discipleship inside the Church and in secular affairs." -/
structure IP1803_EcclesialAndTemporalWitnessScope
    (strengthForWitnessAndDefense
     witnessInEcclesialAndTemporalAffairs : Prop) : Prop where
  witnessAppliesBothAdIntraAndAdExtra :
    strengthForWitnessAndDefense → witnessInEcclesialAndTemporalAffairs

/-! @implicit_premise id=IP-1804 tradition="Liturgical-Pastoral" bridges_ccc=[1298,1285->1321] required_by=[ConfirmationInBriefPredicates] rationale="CCC 1298 ties immediate Eucharist to adult Baptism and renewal of promises to separate Confirmation; summary 1321 states the general liturgical suitability of celebrating Confirmation within the Eucharist." -/
structure IP1804_CelebrationDuringEucharistNorm
    (initiationTriadUnified adultImmediateEucharist
     celebratedDuringEucharist : Prop) : Prop where
  triadUnityGroundsEucharisticSetting :
    initiationTriadUnified → adultImmediateEucharist → celebratedDuringEucharist

/--
Complete bundle of all 5 non-redundant implicit premises (`IP-1800..IP-1804`)
required to close every `B39` (`CCC 1315..1321`) entailment from the body slice
(`CCC 1285..1314`).
-/
structure ConfirmationImplicitPremiseBundle
    (Person : Type)
    (apostolicLayingOnOfHandsWitnessed actsSamaritanNarration : Prop)
    (easternDoubleSacrament adultImmediateEucharist
     easternImmediateEucharist : Prop)
    (preparedAndDisposed confirmandPersonalIntention : Person → Prop)
    (strengthForWitnessAndDefense
     witnessInEcclesialAndTemporalAffairs : Prop)
    (initiationTriadUnified celebratedDuringEucharist : Prop) : Prop where
  ip1800 : IP1800_ActsSamaritanNarration
    apostolicLayingOnOfHandsWitnessed actsSamaritanNarration
  ip1801 : IP1801_EasternImmediateEucharistSequence
    easternDoubleSacrament adultImmediateEucharist easternImmediateEucharist
  ip1802 : IP1802_ConfirmandPersonalIntention
    Person preparedAndDisposed confirmandPersonalIntention
  ip1803 : IP1803_EcclesialAndTemporalWitnessScope
    strengthForWitnessAndDefense witnessInEcclesialAndTemporalAffairs
  ip1804 : IP1804_CelebrationDuringEucharistNorm
    initiationTriadUnified adultImmediateEucharist celebratedDuringEucharist

end FormalCCC.ImplicitPremises.Pillar2.SacramentOfConfirmation
