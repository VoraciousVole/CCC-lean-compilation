import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of explicit personalist, natural-law, social-ethical, pastoral, and cross-cluster
bridge premises (`IP-2180 .. IP-2185`, reserved block `2180..2199`) isolated during
dual-blind adjudication of Cluster `P3_12_SocialJustice` (`CCC 1928..1948`,
`inBriefBlock_56` / `B56`).

Every premise is declared as a `Prop`-valued `structure` (never a global Lean postulate)
with a constructive non-redundancy countermodel theorem proving that omitting the bridge
leaves its target conclusion unprovable. All comments use original paraphrased prose.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.SocialJustice

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2180 tradition="Personalist-NaturalLaw" bridges_ccc=[1929,1930,1931->1944] required_by=[SocialJusticeInBriefPredicates,body_entails_inBrief1944,body_entails_socialJustice_inBrief] rationale="Body paragraph 1929 grounds society in transcendent dignity, 1930 derives prior rights from creaturely dignity, and 1931 commands treating every neighbor as another self, whereas In Brief 1944 condenses this into neighbor-regard presupposing fundamental rights grounded in intrinsic personal dignity. Closing 1929,1930,1931->1944 requires explicitly identifying creaturely/transcendent dignity with intrinsic personal dignity and asserting that neighbor-regard presupposes honoring those prior rights." -/
structure IP2180_CreaturelyToIntrinsicDignityBridge
    (rightsFlowFromCreaturelyDignity : Bool)
    (rightsPriorToSociety : Bool)
    (viewsNeighborAsAnotherSelf : Bool)
    (respectsTranscendentDignity : Bool)
    (ib1944PresupposesIntrinsicRights : Prop) : Prop where
  creaturelyAndNeighborPresupposeIntrinsicRights :
    rightsFlowFromCreaturelyDignity = true →
    rightsPriorToSociety = true →
    viewsNeighborAsAnotherSelf = true →
    respectsTranscendentDignity = true →
    ib1944PresupposesIntrinsicRights

/-! @implicit_premise id=IP-2181 tradition="Thomistic-Providential" bridges_ccc=[1936,1937->1946] required_by=[SocialJusticeInBriefPredicates,body_entails_inBrief1946,body_entails_socialJustice_inBrief] rationale="Body paragraph 1936 describes mutual need and unequal endowments, and 1937 situates diverse gifts inside God's providential plan inviting sharing and stewardship, whereas In Brief 1946 elevates this into the summary ontology-norm bridge that personal differences pertain to God's plan and ought to encourage mutual charity. Closing 1936,1937->1946 isolates the normative step from diverse providential endowments to encouraging charity." -/
structure IP2181_DiversityAndNeedToCharityBridge
    (requiresOthersForGrowth : Bool)
    (differencesBelongToGodsPlan : Bool)
    (mutualReceptionWilledByGod : Bool)
    (ib1946EncouragesCharity : Prop) : Prop where
  diversityAndNeedEncourageCharity :
    requiresOthersForGrowth = true →
    differencesBelongToGodsPlan = true →
    mutualReceptionWilledByGod = true →
    ib1946EncouragesCharity

/-! @implicit_premise id=IP-2182 tradition="Social-Ethical" bridges_ccc=[1934,1938->1947] required_by=[SocialJusticeInBriefPredicates,body_entails_inBrief1947,body_entails_socialJustice_inBrief] rationale="Body paragraph 1934 affirms equal personal dignity and 1938 observes that sinful inequalities contradict the Gospel and demand fairer conditions, whereas In Brief 1947 explicitly commands effort to reduce excessive disparities and imparts urgency to eliminating sinful inequalities. Closing 1934,1938->1947 isolates the deontic move from Gospel contradiction and equal dignity to an urgent elimination obligation." -/
structure IP2182_GospelContradictionToUrgentEliminationBridge
    (allEnjoyEqualDignity : Bool)
    (sinfulInequalitiesContradictGospel : Bool)
    (demandsFairerConditions : Bool)
    (militatesAgainstJusticeAndPeace : Bool)
    (ib1947UrgentEliminationRequired : Prop) : Prop where
  contradictionImpliesUrgentElimination :
    allEnjoyEqualDignity = true →
    sinfulInequalitiesContradictGospel = true →
    demandsFairerConditions = true →
    militatesAgainstJusticeAndPeace = true →
    ib1947UrgentEliminationRequired

/-! @implicit_premise id=IP-2183 tradition="Pastoral-Virtual" bridges_ccc=[1939,1942->1948] required_by=[SocialJusticeInBriefPredicates,body_entails_inBrief1948,body_entails_socialJustice_inBrief] rationale="Body paragraph 1939 presents solidarity as social charity rooted in brotherhood and Christ's redemption, while pastoral paragraph 1942 witnesses historically to faith-driven works transmitting spiritual goods alongside temporal renewal; In Brief 1948 elevates both into the normative thesis that solidarity is an eminently Christian virtue giving strict rank priority to spiritual goods over material ones. Closing 1939,1942->1948 requires explicit virtue-classification and strict good-ordering premises." -/
structure IP2183_SolidarityVirtueAndSpiritualPriorityBridge
    (GoodTier : Type)
    (spiritualTag : GoodTier)
    (materialTag : GoodTier)
    (articulatedAsSocialCharity : Bool)
    (sealedByChristsRedemption : Bool)
    (pastoralEvangelizationPromotesProgress : Bool)
    (pastoralKingdomFirst : Bool)
    (ib1948IsChristianVirtue : Prop)
    (goodRank : GoodTier → Nat) : Prop where
  socialCharityIsChristianVirtue :
    articulatedAsSocialCharity = true →
    sealedByChristsRedemption = true →
    ib1948IsChristianVirtue
  pastoralWitnessEstablishesSpiritualPriority :
    pastoralEvangelizationPromotesProgress = true →
    pastoralKingdomFirst = true →
    goodRank spiritualTag > goodRank materialTag

/-! @implicit_premise id=IP-2184 tradition="NaturalLaw-Deontic" bridges_ccc=[1930->1930] required_by=[cross_cluster_authority_lawHierarchy_bridge] rationale="CCC 1930 asserts that civil authority forfeits moral legitimacy and resorts to coercion when it flouts prior creaturely rights, while Kernel.LawHierarchy models human statute binding force via consistency with natural law (CCC 1954..1956, 1902). Isolates the cross-cluster bridge linking flouted human rights to non-binding unjust human law." -/
structure IP2184_RightsRecognitionToNaturalLawBindingBridge
    (Act : Type)
    (lawHierarchy : LawHierarchy)
    (civicRuleRespectsRights : Act → Bool)
    (ruleIsMorallyBinding : Act → Prop) : Prop where
  floutedRightsVoidMoralBinding :
    ∀ a : Act,
      lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      civicRuleRespectsRights a = false →
      ¬ ruleIsMorallyBinding a

/-! @implicit_premise id=IP-2185 tradition="CatholicSocialTeaching" bridges_ccc=[1939,1940->1940] required_by=[cross_cluster_solidarity_economicOrder_bridge] rationale="CCC 1939..1940 articulate solidarity in equitable goods distribution and just remuneration, while Kernel.VirtueHabit records charity as the form of virtues and Kernel.SocialJusticePrinciples subordinates private ownership to the universal destination of goods. Isolates the cross-cluster bridge tying social-charity distribution practices on concrete Kernel.MoralAct witnesses to the subordinated-property economic norm." -/
structure IP2185_SocialCharityToKernelVirtueOrderBridge
    (Act : Type)
    (virtueHabit : VirtueHabit)
    (socialJusticePrinciples : SocialJusticePrinciples)
    (toKernelAct : Act → MoralAct)
    (isJustWageExemplar : Act → Prop)
    (actHonorsSubordinatedEconomicOrder : Act → Prop) : Prop where
  justWageActHonorsEconomicOrder :
    ∀ a : Act,
      virtueHabit.charityIsFormOfVirtues = true →
      socialJusticePrinciples.propertyMode = .privatePropertySubordinated →
      isJustWageExemplar a →
      (toKernelAct a).evaluateObjective = .morallyGood →
      actHonorsSubordinatedEconomicOrder a

/-! ### Non-Redundancy Countermodels (`IP-2180 .. IP-2185`) -/

theorem ip2180_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2180_CreaturelyToIntrinsicDignityBridge true true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.creaturelyAndNeighborPresupposeIntrinsicRights rfl rfl rfl rfl

theorem ip2181_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2181_DiversityAndNeedToCharityBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.diversityAndNeedEncourageCharity rfl rfl rfl

theorem ip2182_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2182_GospelContradictionToUrgentEliminationBridge true true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.contradictionImpliesUrgentElimination rfl rfl rfl rfl

theorem ip2183_non_redundant :
    ∃ (tgt : Prop) (rk : Bool → Nat),
      ¬ tgt ∧
      ¬ (rk true > rk false) ∧
      ¬ IP2183_SolidarityVirtueAndSpiritualPriorityBridge Bool true false
          true true true true tgt rk := by
  refine ⟨False, fun _ => 0, id, by decide, fun hbr => ?_⟩
  exact hbr.socialCharityIsChristianVirtue rfl rfl

theorem ip2184_non_redundant :
    let lh : LawHierarchy :=
      { Law := Fin 4
        eternalLaw := 0
        naturalLaw := 1
        oldLaw := 2
        newLaw := 3
        eternalNeNatural := by decide
        naturalNeOld := by decide
        oldNeNew := by decide
        eternalNeOld := by decide
        eternalNeNew := by decide
        naturalNeNew := by decide
        naturalParticipatesInEternal := true
        naturalUniversalImmutable := true
        newLawFulfilsOldLaw := true
        newLawIsLawOfGraceAndCharity := true
        humanLawBindingIffConsistentWithNatural := true }
    ∃ (binding : Bool → Prop),
      binding true ∧
      ¬ IP2184_RightsRecognitionToNaturalLawBindingBridge Bool lh (fun _ => false) binding := by
  intro lh
  refine ⟨fun _ => True, trivial, fun hbr => ?_⟩
  exact hbr.floutedRightsVoidMoralBinding true rfl rfl trivial

theorem ip2185_non_redundant :
    let sampleGrace : GraceGift :=
      { sanctifyingGrace := true
        actualGrace := true
        gratuitouslyGiven := true
        indwellingTrinity := true }
    let sampleLife : SupernaturalLife :=
      { grace := sampleGrace
        faith := true
        hope := true
        charity := true
        adoptedFilialStatus := true }
    let vh : VirtueHabit :=
      { Virtue := Bool
        cardinalExemplar := false
        theologicalExemplar := true
        distinctVirtueOrders := by decide
        originOf := fun b => if b then .infusedByGod else .acquiredByHumanEffort
        originCardinal := rfl
        originTheological := rfl
        isFirmHabitualDisposition := true
        prudenceGovernsOtherCardinals := true
        charityIsFormOfVirtues := true
        rootedInSupernaturalLife := sampleLife }
    let sj : SocialJusticePrinciples :=
      { commonGoodHasThreeElements := true
        subsidiarityProtectsLowerCommunities := true
        solidarityUnitesHumanFamily := true
        authorityDerivesFromMoralOrder := true
        propertyMode := .privatePropertySubordinated
        propertySubordinatedToUniversalDestination := rfl
        privatePropertyLegitimateYetNotAbsolute := true
        deathPenaltyInadmissibleInModernContext := true
        justWageOwedInJustice := true
        legitimateDefenseBoundedByDoubleEffect :=
          { chosenObjectGoodOrNeutral := true
            evilEffectUnintendedSideEffect := true
            goodEffectNotViaEvilMeans := true
            proportionatelyGraveReason := true } }
    let goodAct : MoralAct :=
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience :=
          { attunedToObjectiveOrder := true
            invincibleIgnorance := false
            culpableNegligence := false
            followsJudgmentInGoodFaith := true }
        object :=
          { objectLabel := "justWageSample"
            conformsToTrueGood := true
            intrinsicallyEvil := false
            intrinsicallyDisordered := false }
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd :=
                  { targetLabel := "equitableRemuneration"
                    conformsToTrueGood := true
                    orderedToUltimateEnd := true
                    isIntrinsicallyEvil := false }
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [] }
    ∃ (tgt : Bool → Prop),
      ¬ tgt true ∧
      ¬ IP2185_SocialCharityToKernelVirtueOrderBridge Bool vh sj (fun _ => goodAct)
          (fun _ => True) tgt := by
  intro sampleLife vh sj goodAct
  refine ⟨fun _ => False, id, fun hbr => ?_⟩
  exact hbr.justWageActHonorsEconomicOrder true rfl rfl trivial rfl

end FormalCCC.ImplicitPremises.Pillar3.SocialJustice
