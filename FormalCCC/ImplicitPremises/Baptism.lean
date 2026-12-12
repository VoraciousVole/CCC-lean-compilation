import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Core

/-!
Catalog of unstated Scholastic, canonical, liturgical, and cross-article bridge premises
discovered during dual-blind adjudication of Pilot 2 (`P2_07_SacramentOfBaptism`:
body `CCC 1213..1274` -> *In Brief* `CCC 1275..1284`).

Every entry (`IP-020` .. `IP-036`) isolates a genuinely non-redundant premise required to
close an *In Brief* entailment without theological smoothing (independently verified via Z3
countermodel separation: omitting any premise leaves its target unprovable).
-/

namespace FormalCCC.ImplicitPremises.Baptism

open FormalCCC.Kernel

/-! @implicit_premise id=IP-020 tradition="Sacramental-Liturgical" bridges_ccc=[1242,1212->1275] required_by=[BaptismInBrief1275] rationale="CCC 1242 states Confirmation completes baptismal anointing; characterizing Confirmation as strengthening new life derives externally from CCC 1212." -/
structure IP020_ConfirmationStrengthening
    (confirmationCompletesAnointing confirmationStrengthensNewLife : Prop) : Prop where
  completesAnointingImpliesStrengthening :
    confirmationCompletesAnointing → confirmationStrengthensNewLife

/-! @implicit_premise id=IP-021 tradition="Sacramental-Liturgical" bridges_ccc=[1233,1244,1212,1375->1275] required_by=[BaptismInBrief1275] rationale="CCC 1244 teaches Eucharist provides Eucharistic nourishment while 1233 notes Latin infant deferral; 1275 adds transformation in Christ (1375) and teleological unity across all three initiation sacraments (1212)." -/
structure IP021_EucharistTransformationAndTriadUnity
    (eucharistFeedsBodyAndBlood triadAccomplishesInitiation
     eucharistTransformsInChrist triadTeleologicallyTogether : Prop) : Prop where
  feedsBodyAndBloodImpliesTransforms :
    eucharistFeedsBodyAndBlood → eucharistTransformsInChrist
  triadAccomplishesImpliesTeleologicalUnity :
    triadAccomplishesInitiation → triadTeleologicallyTogether

/-! @implicit_premise id=IP-022 tradition="Ecclesiological-Canonical" bridges_ccc=[1213,1257,1267,846->1277] required_by=[BaptismInBrief1277] rationale="CCC 1213..1274 states Baptism incorporates into the Church and knows no other ordinary means, whereas 1277's claim that the Church herself is necessary for salvation relies externally on CCC 846 (cited via 1257 margin reference) plus entry equivalence." -/
structure IP022_EcclesialNecessityAndEntry
    (incorporationIntoChurch churchKnowsNoOtherAssuredOrdinaryMeans
     churchHerselfNecessaryForSalvation baptismIsEntryIntoChurch : Prop) : Prop where
  churchNecessityFromCCC846 :
    incorporationIntoChurch →
    churchKnowsNoOtherAssuredOrdinaryMeans →
    churchHerselfNecessaryForSalvation
  incorporationIsEntryIntoChurch :
    incorporationIntoChurch → baptismIsEntryIntoChurch

/-! @implicit_premise id=IP-023 tradition="Sacramental-Canonical" bridges_ccc=[1257->1277] required_by=[BaptismInBrief1277] rationale="CCC 1257 scopes necessity to Gospel hearers able to ask while affirming God is not bound by sacraments; 1277 states necessity in summary form as ordinary-means necessity compatible with 1258..1260." -/
structure IP023_NecessitySummaryScopeAbstraction
    (necessaryForProclaimedHearersAbleToAsk
     godNotBoundBySacraments
     baptismNecessaryForSalvationSummary : Prop) : Prop where
  scopedOrdinaryNecessityGroundsSummary :
    necessaryForProclaimedHearersAbleToAsk →
    godNotBoundBySacraments →
    baptismNecessaryForSalvationSummary

/-! @implicit_premise id=IP-024 tradition="Hylomorphic-Sacramental" bridges_ccc=[1235,1239,1240,1241->1278] required_by=[BaptismInBrief1278] rationale="CCC 1239 mandates triple immersion or triple pouring and 1235..1245 prescribe surrounding ceremonies; 1278 isolates water immersion/pouring plus Trinitarian invocation as the minimal essential rite." -/
structure IP024_EssentialRiteAbstraction
    (tripleWaterRiteNorm trinitarianInvocationNorm complementaryRitesObserved
     minimalEssentialRiteIsolated : Prop) : Prop where
  essentialRiteIsolatedFromComplementary :
    tripleWaterRiteNorm →
    trinitarianInvocationNorm →
    complementaryRitesObserved →
    minimalEssentialRiteIsolated

/-! @implicit_premise id=IP-025 tradition="Trinitarian-Appropriation" bridges_ccc=[1243,1265->1279] required_by=[BaptismInBrief1279] rationale="CCC 1265 designates the baptized as adopted son of God without naming the Father; 1279 specifies adoptive son of the Father via Trinitarian filial appropriation (supported by 1243 Our Father entitlement)." -/
structure IP025_FilialAppropriationToFather
    (Person : Type)
    (adoptedSonOfGod adoptedSonOfFather : Person → Prop) : Prop where
  sonOfGodAppropriatedToFather :
    ∀ p : Person, adoptedSonOfGod p → adoptedSonOfFather p

/-! @implicit_premise id=IP-026 tradition="Ecclesiological-Pauline" bridges_ccc=[1265,1267,782,789->1279] required_by=[BaptismInBrief1279] rationale="CCC 1265 asserts Christ-membership and 1267 asserts Body-of-Christ and Church incorporation separately; 1279 asserts eo ipso ('by this very fact') entailment from Christ-membership to Church-Body incorporation." -/
structure IP026_EoIpsoBodyChurchIdentity
    (Person : Type)
    (memberOfChrist memberOfBodyOfChrist incorporatedIntoChurch : Person → Prop) : Prop where
  memberOfChristEoIpsoChurchBody :
    ∀ p : Person, memberOfChrist p →
      memberOfBodyOfChrist p ∧ incorporatedIntoChurch p

/-! @implicit_premise id=IP-027 tradition="Scholastic-Trent" bridges_ccc=[1272,1273->1280] required_by=[BaptismInBrief1280] rationale="The term soul does not appear in CCC 1213..1274 or 1121; 1280 locates the indelible baptismal character specifically on the soul following Florence and Trent (DS 1609)." -/
structure IP027_CharacterSoulInherence
    (Person : Type)
    (hasIndelibleCharacter characterInheresInSoul : Person → Prop) : Prop where
  characterResidesOnSoul :
    ∀ p : Person, hasIndelibleCharacter p → characterInheresInSoul p

/-! @implicit_premise id=IP-028 tradition="Scholastic-Trent" bridges_ccc=[1272,1121->1280] required_by=[BaptismInBrief1280] rationale="CCC 1272 asserts indelibility and non-repeatability sequentially without an explicit causal connective; 1280 states non-repeatability obtains because of the character (DS 1609, CCC 1121)." -/
structure IP028_CharacterCausesNonRepeatability
    (Person : Type)
    (hasIndelibleCharacter cannotBeRepeated becauseOfCharacterCannotBeRepeated : Person → Prop) : Prop where
  universalCharacterNonRepeatabilityLaw :
    ∀ p : Person, hasIndelibleCharacter p → cannotBeRepeated p
  characterCausallyGroundsNonRepeatability :
    ∀ p : Person, hasIndelibleCharacter p → cannotBeRepeated p →
      becauseOfCharacterCannotBeRepeated p

/-! @implicit_premise id=IP-029 tradition="Sacramental-Soteriological" bridges_ccc=[1215,1257,1258->1281] required_by=[BaptismInBrief1281] rationale="CCC 1258 attributes the fruits of Baptism to unbaptized martyrs without explicitly stating salvation; closing to 1281 requires linking baptismal fruits (sin remission and rebirth) with salvation possibility." -/
structure IP029_MartyrFruitsToSalvation
    (Person : Type)
    (receivesFruitsOfBaptismWithoutSacrament canBeSaved : Person → Prop) : Prop where
  fruitsOfBaptismImplySalvationPossibility :
    ∀ p : Person, receivesFruitsOfBaptismWithoutSacrament p → canBeSaved p

/-! @implicit_premise id=IP-030 tradition="Sacramental-Soteriological" bridges_ccc=[1259->1281] required_by=[BaptismInBrief1281] rationale="CCC 1259 assures salvation for catechumens dying before Baptism conditioned on explicit desire, repentance, and charity; 1281 lists catechumens in summary form presupposing those dispositions." -/
structure IP030_CatechumenDispositionPresupposition
    (Person : Type)
    (isCatechumenDiedBeforeBaptism hasExplicitDesireRepentanceCharity
     canBeSaved : Person → Prop) : Prop where
  catechumenSummaryPresupposesDispositions :
    ∀ p : Person, isCatechumenDiedBeforeBaptism p → hasExplicitDesireRepentanceCharity p
  disposedCatechumenSaved :
    ∀ p : Person,
      isCatechumenDiedBeforeBaptism p →
      hasExplicitDesireRepentanceCharity p →
      canBeSaved p

/-! @implicit_premise id=IP-031 tradition="Conciliar-AntiPelagian" bridges_ccc=[1260->1281] required_by=[BaptismInBrief1281] rationale="CCC 1260 speaks of the Spirit's universal Paschal offer and sincere truth-seeking without using the terms grace or sincerely; 1281 renders LG 16 via acting under grace inspiration to seek God sincerely." -/
structure IP031_GraceInspiredSincereSeeker
    (Person : Type)
    (spiritOffersPaschalPossibility : Prop)
    (graceInspiredSincereSeeker ignorantTruthSeekerDoingGodsWill : Person → Prop) : Prop where
  graceInspiredSeekerEquivalentToTruthSeeker :
    spiritOffersPaschalPossibility →
    ∀ p : Person, graceInspiredSincereSeeker p → ignorantTruthSeekerDoingGodsWill p

/-! @implicit_premise id=IP-032 tradition="Historical-Patristic" bridges_ccc=[1252->1282] required_by=[BaptismInBrief1282] rationale="CCC 1252 affirms immemorial tradition, explicit second-century witness, and that apostolic household infant Baptism is quite possible; 1282 compresses this modal historical claim into categorical practice since the earliest times." -/
structure IP032_InfantBaptismEarliestTimes
    (immemorialTradition secondCenturyAndPossibleApostolic
     administeredToChildrenSinceEarliestTimes : Prop) : Prop where
  possibleApostolicToEarliestTimes :
    immemorialTradition →
    secondCenturyAndPossibleApostolic →
    administeredToChildrenSinceEarliestTimes

/-! @implicit_premise id=IP-033 tradition="Augustinian-GratuitousGrace" bridges_ccc=[1216,1250,1992,2007->1282] required_by=[BaptismInBrief1282] rationale="CCC 1216 and 1250 teach sheer gratuitousness and filial freedom without the exact phrases human merit or true freedom; 1282 bridges gratuitousness to absence of prior merit (cf. 1992..2007) and filial liberation to true freedom." -/
structure IP033_GratuitousGraceNoMeritTrueFreedom
    (conferredOnThoseBringingNothingOfOwn sheerGratuitousnessOfGrace freedomOfChildrenOfGod
     doesNotPresupposeHumanMerit givesAccessToTrueFreedom : Prop) : Prop where
  gratuitousnessImpliesNoHumanMerit :
    conferredOnThoseBringingNothingOfOwn →
    sheerGratuitousnessOfGrace →
    doesNotPresupposeHumanMerit
  filialFreedomIsTrueFreedom :
    freedomOfChildrenOfGod → givesAccessToTrueFreedom

/-! @implicit_premise id=IP-034 tradition="Ecclesiological-Sacramental" bridges_ccc=[1253,1255->1282] required_by=[BaptismInBrief1282] rationale="CCC 1253 grounds baptismal faith in the believing community and godparent interrogation and 1255 sets communal officium; 1282 explicitly summarizes this as infant initiation occurring through ecclesial proxy faith." -/
structure IP034_EcclesialProxyFaithForInfants
    (Person : Type)
    (believingRequiresEcclesialFaith : Prop)
    (isChild isBaptized childrenBaptizedInFaithOfChurch : Person → Prop) : Prop where
  ecclesialProxyFaithSufficesForChildren :
    believingRequiresEcclesialFaith →
    ∀ p : Person, isChild p → isBaptized p → childrenBaptizedInFaithOfChurch p

/-! @implicit_premise id=IP-035 tradition="Liturgical-LexOrandi" bridges_ccc=[1261->1283] required_by=[BaptismInBrief1283] rationale="CCC 1261 states funeral-rite entrustment to God's mercy and hope for a way of salvation without mentioning petitionary prayer; 1283 adds the explicit liturgical invitation to pray for their salvation." -/
structure IP035_LexOrandiFuneralPrayer
    (Person : Type)
    (entrustedToMercyInFuneralRites hopedWayOfSalvation
     liturgyInvitesPrayerForSalvation : Person → Prop) : Prop where
  funeralEntrustmentAndHopeInvitePrayer :
    ∀ p : Person,
      entrustedToMercyInFuneralRites p →
      hopedWayOfSalvation p →
      liturgyInvitesPrayerForSalvation p

/-! @implicit_premise id=IP-036 tradition="Canonical-Emergency" bridges_ccc=[1239,1240,1256->1284] required_by=[BaptismInBrief1284] rationale="CCC 1239 specifies triple pouring/immersion and 1240 specifies named Latin invocation, whereas 1256 and 1284 simplify emergency necessity to pouring water on the head with the Latin Trinitarian formula omitting triple count and name prefix." -/
structure IP036_EmergencyMinimalRiteSimplification
    (emergencyTripleNamedValid : MinisterialRole → MinisterialIntention → Prop)
    (emergencyGeneralPouringUnnamedValid : MinisterialRole → MinisterialIntention → Prop) : Prop where
  emergencyDropsTripleAndNamePrefix :
    ∀ (r : MinisterialRole) (intent : MinisterialIntention),
      intent.isSufficient = true →
      emergencyTripleNamedValid r intent →
      emergencyGeneralPouringUnnamedValid r intent

/--
Bundled collection of all 17 explicit non-redundant implicit premises (`IP-020` .. `IP-036`)
connecting Pilot 2 body teaching (`CCC 1213..1274`) to *In Brief* block `B38` (`CCC 1275..1284`).
-/
structure BaptismImplicitPremiseBundle
    (Person : Type)
    (confirmationCompletesAnointing confirmationStrengthensNewLife : Prop)
    (eucharistFeedsBodyAndBlood triadAccomplishesInitiation
     eucharistTransformsInChrist triadTeleologicallyTogether : Prop)
    (incorporationIntoChurch churchKnowsNoOtherAssuredOrdinaryMeans
     churchHerselfNecessaryForSalvation baptismIsEntryIntoChurch : Prop)
    (necessaryForProclaimedHearersAbleToAsk godNotBoundBySacraments
     baptismNecessaryForSalvationSummary : Prop)
    (tripleWaterRiteNorm trinitarianInvocationNorm complementaryRitesObserved
     minimalEssentialRiteIsolated : Prop)
    (adoptedSonOfGod adoptedSonOfFather : Person → Prop)
    (memberOfChrist memberOfBodyOfChrist incorporatedIntoChurchPerson : Person → Prop)
    (hasIndelibleCharacter characterInheresInSoul : Person → Prop)
    (cannotBeRepeated becauseOfCharacterCannotBeRepeated : Person → Prop)
    (receivesFruitsOfBaptismWithoutSacrament canBeSaved : Person → Prop)
    (isCatechumenDiedBeforeBaptism hasExplicitDesireRepentanceCharity : Person → Prop)
    (spiritOffersPaschalPossibility : Prop)
    (graceInspiredSincereSeeker ignorantTruthSeekerDoingGodsWill : Person → Prop)
    (immemorialTradition secondCenturyAndPossibleApostolic
     administeredToChildrenSinceEarliestTimes : Prop)
    (conferredOnThoseBringingNothingOfOwn sheerGratuitousnessOfGrace freedomOfChildrenOfGod
     doesNotPresupposeHumanMerit givesAccessToTrueFreedom : Prop)
    (believingRequiresEcclesialFaith : Prop)
    (isChild isBaptized childrenBaptizedInFaithOfChurch : Person → Prop)
    (entrustedToMercyInFuneralRites hopedWayOfSalvation
     liturgyInvitesPrayerForSalvation : Person → Prop)
    (emergencyTripleNamedValid emergencyGeneralPouringUnnamedValid :
      MinisterialRole → MinisterialIntention → Prop) : Prop where
  ip020 : IP020_ConfirmationStrengthening
    confirmationCompletesAnointing confirmationStrengthensNewLife
  ip021 : IP021_EucharistTransformationAndTriadUnity
    eucharistFeedsBodyAndBlood triadAccomplishesInitiation
    eucharistTransformsInChrist triadTeleologicallyTogether
  ip022 : IP022_EcclesialNecessityAndEntry
    incorporationIntoChurch churchKnowsNoOtherAssuredOrdinaryMeans
    churchHerselfNecessaryForSalvation baptismIsEntryIntoChurch
  ip023 : IP023_NecessitySummaryScopeAbstraction
    necessaryForProclaimedHearersAbleToAsk godNotBoundBySacraments
    baptismNecessaryForSalvationSummary
  ip024 : IP024_EssentialRiteAbstraction
    tripleWaterRiteNorm trinitarianInvocationNorm complementaryRitesObserved
    minimalEssentialRiteIsolated
  ip025 : IP025_FilialAppropriationToFather
    Person adoptedSonOfGod adoptedSonOfFather
  ip026 : IP026_EoIpsoBodyChurchIdentity
    Person memberOfChrist memberOfBodyOfChrist incorporatedIntoChurchPerson
  ip027 : IP027_CharacterSoulInherence
    Person hasIndelibleCharacter characterInheresInSoul
  ip028 : IP028_CharacterCausesNonRepeatability
    Person hasIndelibleCharacter cannotBeRepeated becauseOfCharacterCannotBeRepeated
  ip029 : IP029_MartyrFruitsToSalvation
    Person receivesFruitsOfBaptismWithoutSacrament canBeSaved
  ip030 : IP030_CatechumenDispositionPresupposition
    Person isCatechumenDiedBeforeBaptism hasExplicitDesireRepentanceCharity canBeSaved
  ip031 : IP031_GraceInspiredSincereSeeker
    Person spiritOffersPaschalPossibility graceInspiredSincereSeeker
    ignorantTruthSeekerDoingGodsWill
  ip032 : IP032_InfantBaptismEarliestTimes
    immemorialTradition secondCenturyAndPossibleApostolic
    administeredToChildrenSinceEarliestTimes
  ip033 : IP033_GratuitousGraceNoMeritTrueFreedom
    conferredOnThoseBringingNothingOfOwn sheerGratuitousnessOfGrace freedomOfChildrenOfGod
    doesNotPresupposeHumanMerit givesAccessToTrueFreedom
  ip034 : IP034_EcclesialProxyFaithForInfants
    Person believingRequiresEcclesialFaith isChild isBaptized childrenBaptizedInFaithOfChurch
  ip035 : IP035_LexOrandiFuneralPrayer
    Person entrustedToMercyInFuneralRites hopedWayOfSalvation liturgyInvitesPrayerForSalvation
  ip036 : IP036_EmergencyMinimalRiteSimplification
    emergencyTripleNamedValid emergencyGeneralPouringUnnamedValid

end FormalCCC.ImplicitPremises.Baptism
