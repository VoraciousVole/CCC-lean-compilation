import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of explicit philosophical, biblical-theological, Thomistic, conciliar, pastoral,
and cross-cluster bridge premises (`IP-2200 .. IP-2208`, reserved block `2200..2219`)
isolated during dual-blind adjudication of Cluster `P3_13_MoralLaw` (`CCC 1949..1986`,
`inBriefBlock_57` / `B57`).

Every premise is encoded as a `Prop`-valued `structure` (never a global Lean postulate)
accompanied by a constructive non-redundancy countermodel theorem proving that dropping the
premise leaves its target conclusion unprovable. All comments use original paraphrased prose.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.MoralLaw

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2200 tradition="Biblical-Theological" bridges_ccc=[1950->1975] required_by=[MoralLawInBriefPredicates,body_entails_inBrief1975,body_entails_moralLaw_inBrief] rationale="Body paragraph 1950 describes moral law as wise paternal instruction marking paths to beatitude and barring evil without explicitly attaching the summary qualifier naming Scripture as its source. Closing 1950->1975 explicitly introduces the Scriptural-framing attribution predicate." -/
structure IP2200_ScripturalFramingAttributionBridge
    (paternalPedagogy : Prop)
    (prescribesBeatitude : Prop)
    (proscribesEvil : Prop)
    (framedAccordingToScripture : Prop) : Prop where
  pedagogyAttributedToScripture :
    paternalPedagogy →
    prescribesBeatitude →
    proscribesEvil →
    framedAccordingToScripture

/-! @implicit_premise id=IP-2201 tradition="Aristotelian-Thomistic" bridges_ccc=[1951->1976] required_by=[MoralLawInBriefPredicates,body_entails_inBrief1976,body_entails_moralLaw_inBrief] rationale="Body paragraph 1951 defines moral law as a rational rule for the common good from competent authority rooted in eternal law (citing STh I-II, 90, 1), whereas In Brief 1976 supplies the full four-part Thomistic formula explicitly adding promulgation and citing STh I-II, 90, 4. Closing 1951->1976 isolates that promulgation requirement." -/
structure IP2201_PromulgationAquinasBridge
    (ordinanceOfReason : Prop)
    (forCommonGood : Prop)
    (byCompetentAuthority : Prop)
    (promulgatedByCommunityHead : Prop) : Prop where
  competentAuthorityImpliesPromulgation :
    ordinanceOfReason →
    forCommonGood →
    byCompetentAuthority →
    promulgatedByCommunityHead

/-! @implicit_premise id=IP-2202 tradition="Thomistic-Anthropological" bridges_ccc=[1954,1956->1978] required_by=[MoralLawInBriefPredicates,body_entails_inBrief1978,body_entails_moralLaw_inBrief] rationale="Body paragraph 1954 affirms rational participation in the Creator's wisdom and goodness, and body 1956 asserts universal grounding of human dignity, rights, and duties, whereas In Brief 1978 fuses them via the imago Dei anthropological link. Closing 1954,1956->1978 isolates that image-of-Creator synthesis." -/
structure IP2202_ImagoDeiParticipationToDignityBridge
    (participatesInDivineWisdom : Prop)
    (expressesHumanDignityAndRights : Prop)
    (imagoDeiLinksParticipationToDignity : Prop) : Prop where
  participationAndDignityYieldImagoLink :
    participatesInDivineWisdom →
    expressesHumanDignityAndRights →
    imagoDeiLinksParticipationToDignity

/-! @implicit_premise id=IP-2203 tradition="Patristic-Augustinian" bridges_ccc=[1961,1962->1981] required_by=[MoralLawInBriefPredicates,body_entails_inBrief1981,body_entails_moralLaw_inBrief] rationale="Body paragraph 1961 notes that the Old Law contains truths accessible to natural reason, while 1962 observes that the Decalogue inscribes what human hearts failed to read. In Brief 1981 unites both into a causal claim that Mosaic revelation states rational truths because hearts neglected them; closing 1961,1962->1981 isolates that causal link." -/
structure IP2203_MosaicRevelationHeartNeglectBridge
    (containsNaturalRationalTruths : Prop)
    (inscribedUnheededInHeart : Prop)
    (revealedBecauseNeglectedInHeart : Prop) : Prop where
  rationalTruthsAndNeglectYieldCausalClaim :
    containsNaturalRationalTruths →
    inscribedUnheededInHeart →
    revealedBecauseNeglectedInHeart

/-! @implicit_premise id=IP-2204 tradition="Biblical-Thomistic" bridges_ccc=[1967,1968->1984] required_by=[MoralLawInBriefPredicates,body_entails_inBrief1984,body_entails_moralLaw_inBrief] rationale="Body pastoral paragraph 1967 (R4_PASTORAL) frames the Beatitudes as orienting divine promises toward heaven, while normative paragraph 1968 (R3_DEONTIC) depicts the Sermon on the Mount reforming the interior heart without abolishing Old Law precepts. In Brief 1984 combines both into a single fulfillment thesis; closing 1967,1968->1984 isolates that cross-register union." -/
structure IP2204_BeatitudesAndHeartFulfillmentBridge
    (beatitudesOrientPromises : Prop)
    (reformsHeartRootOfActs : Prop)
    (gospelFulfillsAndSurpassesOldLaw : Prop) : Prop where
  promisesAndHeartReformFulfillOldLaw :
    beatitudesOrientPromises →
    reformsHeartRootOfActs →
    gospelFulfillsAndSurpassesOldLaw

/-! @implicit_premise id=IP-2205 tradition="Conciliar-Ecclesiological" bridges_ccc=[1973,1974->1986] required_by=[MoralLawInBriefPredicates,body_entails_inBrief1986,body_entails_moralLaw_inBrief] rationale="Body paragraphs 1973 and 1974 distinguish precepts from evangelical counsels relative to charity and personal vocation, without quoting Lumen Gentium 42 § 2 on counsels specially fostering the holiness of the Church. Closing 1973,1974->1986 isolates that conciliar ecclesial-holiness claim." -/
structure IP2205_LumenGentiumEcclesialHolinessBridge
    (includesEvangelicalCounsels : Prop)
    (counselsAreReadierVocationMeans : Prop)
    (fostersHolinessOfChurch : Prop) : Prop where
  counselsFosterEcclesialHoliness :
    includesEvangelicalCounsels →
    counselsAreReadierVocationMeans →
    fostersHolinessOfChurch

/-! @implicit_premise id=IP-2206 tradition="Patristic-Pastoral" bridges_ccc=[1964->1982] required_by=[MoralLawInBriefPredicates,body_entails_inBrief1982,body_entails_moralLaw_inBrief] rationale="Pastoral body paragraph 1964 (R4_PASTORAL) unfolds Old Law typology, wisdom/prophetic completion, and inability to bestow the Spirit, whereas pastoral In Brief 1982 (R4_PASTORAL) condenses that entire witness into the summary statement that the Old Law prepares for the Gospel. Closing 1964->1982 isolates the sufficiency of that anchored pedagogical witness." -/
structure IP2206_OldLawPedagogySummaryBridge
    (preparesGospelLiberation : Bool)
    (suppliesTypesAndSymbols : Bool)
    (completedByWisdomAndProphets : Bool)
    (oldLawPreparesGospelSummary : Prop) : Prop where
  pedagogyAnchorSufficesForSummary :
    preparesGospelLiberation = true →
    suppliesTypesAndSymbols = true →
    completedByWisdomAndProphets = true →
    oldLawPreparesGospelSummary

/-! @implicit_premise id=IP-2207 tradition="NaturalLaw-Jurisprudential" bridges_ccc=[1956,1959->1979] required_by=[cross_cluster_civil_law_binding_bridge] rationale="Paragraphs 1956 and 1959 distinguish just positive civil statutes grounded in natural law from contrary unjust enactments, while Kernel.LawHierarchy encodes the abstract binding rule humanLawBindingIffConsistentWithNatural. Isolates the cross-cluster bridge connecting cluster Statute evaluations to Kernel.LawHierarchy bindingness and MoralAct evaluation of refusing unjust mandates." -/
structure IP2207_CivilStatuteKernelBindingBridge
    (Statute Act : Type)
    (lawHierarchy : LawHierarchy)
    (consistentWithNatural : Statute → Bool)
    (morallyBinding : Statute → Bool)
    (refusalActOf : Statute → Act)
    (toKernelAct : Act → MoralAct) : Prop where
  bindingRespectsKernelRule :
    ∀ s : Statute,
      lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      morallyBinding s = true →
      consistentWithNatural s = true
  unjustRefusalIsObjectivelyGood :
    ∀ s : Statute,
      consistentWithNatural s = false →
      (toKernelAct (refusalActOf s)).evaluateObjective = .morallyGood

/-! @implicit_premise id=IP-2208 tradition="Augustinian-Thomistic" bridges_ccc=[1965,1966,1972->1983,1985] required_by=[cross_cluster_newlaw_grace_justification_bridge] rationale="Paragraphs 1965, 1966, and 1972 define the New Law as interior Spirit-grace received through faith and sacraments, elevating believers from servitude to adopted filial status, whereas Kernel.JustificationOrder and Person ledgers track justified state and sanctifying grace. Isolates the cross-cluster bridge linking Gospel-Law reception to justified grace-state on shared Person carriers." -/
structure IP2208_NewLawGraceJustificationBridge
    (Person : Type)
    (justificationOrder : JustificationOrder)
    (receivesNewLawGrace : Person → Prop)
    (personHasSanctifyingGrace : Person → Prop)
    (personIsAdoptedChild : Person → Prop) : Prop where
  newLawGraceImpliesSanctifyingGraceAndAdoption :
    ∀ p : Person,
      justificationOrder.isCanonical = true →
      receivesNewLawGrace p →
      personHasSanctifyingGrace p ∧ personIsAdoptedChild p

/-! ### Non-Redundancy Countermodels (`IP-2200 .. IP-2208`) -/

theorem ip2200_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2200_ScripturalFramingAttributionBridge True True True tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.pedagogyAttributedToScripture trivial trivial trivial

theorem ip2201_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2201_PromulgationAquinasBridge True True True tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.competentAuthorityImpliesPromulgation trivial trivial trivial

theorem ip2202_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2202_ImagoDeiParticipationToDignityBridge True True tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.participationAndDignityYieldImagoLink trivial trivial

theorem ip2203_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2203_MosaicRevelationHeartNeglectBridge True True tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.rationalTruthsAndNeglectYieldCausalClaim trivial trivial

theorem ip2204_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2204_BeatitudesAndHeartFulfillmentBridge True True tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.promisesAndHeartReformFulfillOldLaw trivial trivial

theorem ip2205_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2205_LumenGentiumEcclesialHolinessBridge True True tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.counselsFosterEcclesialHoliness trivial trivial

theorem ip2206_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2206_OldLawPedagogySummaryBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.pedagogyAnchorSufficesForSummary rfl rfl rfl

theorem ip2207_non_redundant :
    ∃ (cons bind : Bool → Bool) (lh : LawHierarchy),
      lh.humanLawBindingIffConsistentWithNatural = true ∧
      cons false = false ∧ bind false = true ∧
      ¬ IP2207_CivilStatuteKernelBindingBridge Bool MoralAct lh cons bind
          (fun _ =>
            { isDeliberate := true
              followedConscienceJudgment := true
              conscience :=
                { attunedToObjectiveOrder := true
                  invincibleIgnorance := false
                  culpableNegligence := false
                  followsJudgmentInGoodFaith := true }
              object :=
                { objectLabel := "placeholder"
                  conformsToTrueGood := true
                  intrinsicallyEvil := false
                  intrinsicallyDisordered := false }
              intention :=
                { voluntary :=
                    { isDeliberate := true
                      primaryEnd :=
                        { targetLabel := "placeholder"
                          conformsToTrueGood := true
                          orderedToUltimateEnd := true
                          isIntrinsicallyEvil := false }
                      secondaryEnds := []
                      directedToEcclesialAct := false } }
              circumstances := [] }) id := by
  let lh : LawHierarchy :=
    { Law := MoralLawLevel
      eternalLaw := .eternalLaw
      naturalLaw := .naturalLaw
      oldLaw := .oldLaw
      newLaw := .newLaw
      eternalNeNatural := by intro h; cases h
      naturalNeOld := by intro h; cases h
      oldNeNew := by intro h; cases h
      eternalNeOld := by intro h; cases h
      eternalNeNew := by intro h; cases h
      naturalNeNew := by intro h; cases h
      naturalParticipatesInEternal := true
      naturalUniversalImmutable := true
      newLawFulfilsOldLaw := true
      newLawIsLawOfGraceAndCharity := true
      humanLawBindingIffConsistentWithNatural := true }
  refine ⟨fun b => b, fun _ => true, lh, rfl, rfl, rfl, fun hbr => ?_⟩
  have h := hbr.bindingRespectsKernelRule false rfl rfl
  cases h

theorem ip2208_non_redundant :
    ∃ (j : JustificationOrder) (hasGrace isAdopted : Bool → Prop),
      j.isCanonical = true ∧
      ¬ hasGrace true ∧
      ¬ IP2208_NewLawGraceJustificationBridge Bool j (fun _ => True) hasGrace isAdopted := by
  let g : GraceGift :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  let lf : SupernaturalLife :=
    { grace := g
      faith := true
      hope := true
      charity := true
      adoptedFilialStatus := true }
  let fr : HumanFreedom :=
    { hasReasonAndWill := true
      freeConsent := true
      cooperatingWithGrace := true
      coercedOrCompelled := false }
  let cp : GraceFreeWillCooperation :=
    { grace := g
      freedom := fr
      precedingDivineInitiative := true
      meritOrderEstablished := true }
  let j : JustificationOrder :=
    { State := JustificationStateKind
      unjustifiedState := .unjustified
      justifiedState := .justified
      distinctStates := by intro h; cases h
      cooperation := cp
      life := lf
      firstGraceStrictlyUnmerited := true
      precedingGraceInitiatesConversion := true
      justificationRemitsSinAndSanctifies := true
      meritPossibleOnlyWithinGrace := true
      noStrictClaimOverGod := true
      freedomCooperatesWithoutPelagianSelfSalvation := true }
  refine ⟨j, fun _ => False, fun _ => False, rfl, id, fun hbr => ?_⟩
  exact (hbr.newLawGraceImpliesSanctifyingGraceAndAdoption true rfl trivial).1

end FormalCCC.ImplicitPremises.Pillar3.MoralLaw
