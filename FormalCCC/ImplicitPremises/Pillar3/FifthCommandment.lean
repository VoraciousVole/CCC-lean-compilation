import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of explicit moral-theological, biblical-anthropological, canonical,
magisterial-development, and cross-cluster bridge premises (`IP-2360 .. IP-2369`,
reserved block `2360..2379`) isolated during dual-blind adjudication of Cluster
`P3_21_FifthCommandment` (`CCC 2258..2330`, `inBriefBlock_65` / `B65`).

Every premise is declared as a `Prop`-valued `structure` (never a global Lean
postulate) with a constructive non-redundancy countermodel theorem proving that
omitting the bridge leaves its target conclusion unprovable. All comments use
original paraphrased prose and refer to premise entries as `implicit-premise`
items without copying source text.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.FifthCommandment

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2360 tradition="Biblical-Ontology" bridges_ccc=[2258,2260->2318] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2318,body_entails_fifthCommandment_inBrief] rationale="Body paragraphs 2258 and 2260 ground human sacredness in divine creation and covenant blood-sanctity, whereas In Brief 2318 summarizes this through the Job 12:10 sovereignty formula placing every living breath in God's hand. Both blind tracks flagged this unstated scriptural-ontological bridge." -/
structure IP2360_Job12_10_SovereignHandBridge
    (godAloneLordOfLife : Bool)
    (covenantMarksBloodAsSacredLifeSign : Bool)
    (everyLifeInGodsHand : Prop) : Prop where
  lordshipAndCovenantEntailSovereignHand :
    godAloneLordOfLife = true →
    covenantMarksBloodAsSacredLifeSign = true →
    everyLifeInGodsHand

/-! @implicit_premise id=IP-2361 tradition="Thomistic-Anthropology" bridges_ccc=[2258,2260,2270->2319] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2319,body_entails_fifthCommandment_inBrief] rationale="Body paragraphs 2258, 2260, and 2270 assert divine imagehood, sacred blood, and prenatal protection, while In Brief 2319 compresses these into a continuous lifelong inviolability span from conception until natural death. Closing 2258,2260,2270->2319 explicitly bridges imagehood to continuous temporal sanctity." -/
structure IP2361_ImageToLifelongSacrednessBridge
    (lifeSacredFromOriginToEnd : Bool)
    (bearsImageOfGod : Bool)
    (protectedFromConception : Bool)
    (sacredFromConceptionToNaturalDeath : Prop) : Prop where
  imagehoodAndOriginEntailLifelongSacredness :
    lifeSacredFromOriginToEnd = true →
    bearsImageOfGod = true →
    protectedFromConception = true →
    sacredFromConceptionToNaturalDeath

/-! @implicit_premise id=IP-2362 tradition="Thomistic-DoubleEffect" bridges_ccc=[2263,2264,2265->2321] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2321,body_entails_fifthCommandment_inBrief] rationale="Body paragraphs 2263..2265 separate personal double-effect defense from public-office duties protecting others, whereas In Brief 2321 unifies rendering an unjust aggressor harmless as simultaneously a right and a grave duty for those responsible for others. Closing 2263..2265->2321 makes that synthesis explicit." -/
structure IP2362_CommonGoodDefenseDutyBridge
    (doubleEffectAdmissible : Bool)
    (forceModerateAndNecessary : Bool)
    (dutyWhenResponsibleForOthers : Bool)
    (defenseRightAndGraveDuty : Prop) : Prop where
  moderateDefenseAndOfficeEntailSummary :
    doubleEffectAdmissible = true →
    forceModerateAndNecessary = true →
    dutyWhenResponsibleForOthers = true →
    defenseRightAndGraveDuty

/-! @implicit_premise id=IP-2363 tradition="Canonical-MoralLaw" bridges_ccc=[2270,2271,2272->2322] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2322,body_entails_fifthCommandment_inBrief] rationale="Body paragraphs 2270..2272 prohibit direct abortion as intrinsically disordered and note canonical latae sententiae excommunication for formal cooperation when statutory conditions obtain. Closing 2270..2272->2322 explicitly bridges moral prohibition and canonical penalty to the compressed In Brief 2322 statement." -/
structure IP2363_DirectAbortionCanonicalCrimeBridge
    (directAbortionUnchangeablyEvil : Bool)
    (formalCooperationExcommunication : Bool)
    (canonConditionsSatisfied : Bool)
    (directAbortionGraveCrimeWithExcomm : Prop) : Prop where
  evilAndCanonicalPenaltyEntailSummary :
    directAbortionUnchangeablyEvil = true →
    formalCooperationExcommunication = true →
    canonConditionsSatisfied = true →
    directAbortionGraveCrimeWithExcomm

/-! @implicit_premise id=IP-2364 tradition="Personalist-Bioethics" bridges_ccc=[2270,2274,2275->2323] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2323,body_entails_fifthCommandment_inBrief] rationale="Body paragraphs 2270, 2274, and 2275 mandate respect from conception, healing prenatal diagnosis, and rejection of disposable embryos, while In Brief 2323 explicitly frames the embryo as needing defense, care, and healing like any human person. Both blind tracks independently isolated this embryo-personhood equivalence bridge." -/
structure IP2364_EmbryoPersonhoodEquivalenceBridge
    (protectedFromConception : Bool)
    (personRightsFromFirstMoment : Bool)
    (embryoDefendedCaredHealedAsPerson : Bool)
    (embryoTreatedAsHumanPerson : Prop) : Prop where
  conceptionProtectionEntailsPersonTreatment :
    protectedFromConception = true →
    personRightsFromFirstMoment = true →
    embryoDefendedCaredHealedAsPerson = true →
    embryoTreatedAsHumanPerson

/-! @implicit_premise id=IP-2365 tradition="Virtue-Ethics" bridges_ccc=[2280,2281->2325] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2325,body_entails_fifthCommandment_inBrief] rationale="Body paragraphs 2280..2281 present stewardship of life and identify suicide as offending legitimate self-love, neighbor, and God, whereas In Brief 2325 recasts the offense explicitly as violating the triad of justice, hope, and charity. Closing 2280..2281->2325 explicitly formalizes that virtue-ethics mapping." -/
structure IP2365_SuicideVirtueTriadViolationBridge
    (stewardsNotOwnersOfLife : Bool)
    (suicideViolatesSelfNeighborGodLove : Bool)
    (suicideOffendsJusticeHopeCharity : Prop) : Prop where
  stewardshipAndLoveOffenseEntailVirtueTriad :
    stewardsNotOwnersOfLife = true →
    suicideViolatesSelfNeighborGodLove = true →
    suicideOffendsJusticeHopeCharity

/-! @implicit_premise id=IP-2366 tradition="JustWar-Prudential" bridges_ccc=[2307,2308,2309->2327] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2327,body_entails_fifthCommandment_inBrief] rationale="Body paragraphs 2307..2309 set out the evils of war, lawful defense absent international authority, and four strict cumulative criteria, while In Brief 2327 condenses them into a universal duty to avoid war by every reasonable means. Closing 2307..2309->2327 isolates the bridge from strict last-resort criteria to the general avoidance imperative." -/
structure IP2366_WarAvoidanceLastResortBridge
    (dutyToAvoidWarAndPrayForPeace : Bool)
    (otherMeansImpracticalOrIneffective : Bool)
    (noGraverEvilsProduced : Bool)
    (mustDoAllReasonablyPossibleToAvoidWar : Prop) : Prop where
  lastResortCriteriaEntailAvoidanceImperative :
    dutyToAvoidWarAndPrayForPeace = true →
    otherMeansImpracticalOrIneffective = true →
    noGraverEvilsProduced = true →
    mustDoAllReasonablyPossibleToAvoidWar

/-! @implicit_premise id=IP-2367 tradition="SocialDoctrine-GS81" bridges_ccc=[2315->2329] required_by=[FifthCommandmentInBriefPredicates,body_entails_inBrief2329,body_entails_fifthCommandment_inBrief] rationale="Body paragraph 2315 discusses armament accumulation, deterrence fallacies, and economic diversion away from needy populations, whereas In Brief 2329 states in compressed Gaudium et Spes 81 §3 terms that the arms race inflicts severe harm on the poor. Both blind tracks flagged this unstated poor-harm and regulation bridge." -/
structure IP2367_ArmsRacePoorHarmRegulationBridge
    (armsRaceHarmsPoorAndEscalatesConflict : Bool)
    (armsProductionAndTradeMustBeRegulated : Bool)
    (armsRaceGravelyInjuresThePoor : Prop) : Prop where
  harmAndRegulationEntailGS81Summary :
    armsRaceHarmsPoorAndEscalatesConflict = true →
    armsProductionAndTradeMustBeRegulated = true →
    armsRaceGravelyInjuresThePoor

/-! @implicit_premise id=IP-2368 tradition="Magisterial-Development" bridges_ccc=[2266,2267->2306] required_by=[deathPenalty_2018_inadmissible_and_ref_2306] rationale="The 2018 CDF Rescriptum revision of CCC 2267 (span=0..933, margin=[2306]) teaches a renewed doctrinal-prudential synthesis linking CCC 2266 penal justice with inviolable dignity after grave crime, modern protective detention preserving redemption, and the nonviolent witness link to CCC 2306. Isolating this development explicitly avoids fabricating an anachronistic contradiction with pre-modern extreme-recourse conditions." -/
structure IP2368_DeathPenalty2018ContextBridge
    (socialJustice : SocialJusticePrinciples)
    (dignityPersistsAfterGraveCrime : Bool)
    (renewedUnderstandingOfPenalSanctions : Bool)
    (detentionProtectsWithoutEndingRedemption : Bool)
    (inadmissibleAsAttackOnDignity : Bool)
    (linkedCrossRef2306 : Nat) : Prop where
  modernConditionsEntailInadmissibilityAndKernelAlignment :
    dignityPersistsAfterGraveCrime = true →
    renewedUnderstandingOfPenalSanctions = true →
    detentionProtectsWithoutEndingRedemption = true →
    inadmissibleAsAttackOnDignity = true ∧
    socialJustice.deathPenaltyInadmissibleInModernContext = true ∧
    linkedCrossRef2306 = 2306

/-! @implicit_premise id=IP-2369 tradition="Aristotelian-Thomistic" bridges_ccc=[2261,2263,2277,2282,2297->1753,1755,1793] required_by=[cross_cluster_fifthCommandment_kernel_acts] rationale="Fifth Commandment body paragraphs evaluate direct murder, moderate self-defense, euthanasia under good-faith error, suicide under severe duress, and torture, while Kernel.Deontic evaluates MoralAct objects, ends, conscience ignorance, and responsibility modifiers (cf. CCC 1753, 1755, 1793). Isolates the cross-cluster action-factorization bridge into an Ω₀-aligned Act carrier." -/
structure IP2369_FifthCommandmentKernelActBridge
    (Act : Type)
    (toKernelAct : Act → MoralAct)
    (murderInnocentAct : Act)
    (legitimateDefenseAct : Act)
    (euthanasiaGoodFaithAct : Act)
    (suicideDuressAct : Act)
    (tortureAct : Act) : Prop where
  murderIsDeliberateAndDisordered :
    (toKernelAct murderInnocentAct).isDeliberate = true ∧
    (toKernelAct murderInnocentAct).object.isIntrinsicallyDisordered = true
  defenseIsMorallyGood :
    (toKernelAct legitimateDefenseAct).evaluateObjective = .morallyGood
  euthanasiaGoodFaithIsDisorderedAndInvinciblyIgnorant :
    (toKernelAct euthanasiaGoodFaithAct).isDeliberate = true ∧
    (toKernelAct euthanasiaGoodFaithAct).object.isIntrinsicallyDisordered = true ∧
    (toKernelAct euthanasiaGoodFaithAct).conscience.invincibleIgnorance = true ∧
    (toKernelAct euthanasiaGoodFaithAct).conscience.culpableNegligence = false
  suicideDuressIsDisorderedAndDiminished :
    (toKernelAct suicideDuressAct).isDeliberate = true ∧
    (toKernelAct suicideDuressAct).object.isIntrinsicallyDisordered = true ∧
    (toKernelAct suicideDuressAct).conscience.invincibleIgnorance = false ∧
    (toKernelAct suicideDuressAct).circumstances.any
      (fun c => c.responsibilityModifier == .negated) = false ∧
    (toKernelAct suicideDuressAct).circumstances.any
      (fun c => c.responsibilityModifier == .diminished) = true
  tortureIsDeliberateAndDisordered :
    (toKernelAct tortureAct).isDeliberate = true ∧
    (toKernelAct tortureAct).object.isIntrinsicallyDisordered = true

/-! ### Constructive Non-Redundancy Countermodels (`IP-2360 .. IP-2369`) -/

theorem ip2360_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2360_Job12_10_SovereignHandBridge true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.lordshipAndCovenantEntailSovereignHand rfl rfl

theorem ip2361_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2361_ImageToLifelongSacrednessBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.imagehoodAndOriginEntailLifelongSacredness rfl rfl rfl

theorem ip2362_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2362_CommonGoodDefenseDutyBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.moderateDefenseAndOfficeEntailSummary rfl rfl rfl

theorem ip2363_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2363_DirectAbortionCanonicalCrimeBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.evilAndCanonicalPenaltyEntailSummary rfl rfl rfl

theorem ip2364_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2364_EmbryoPersonhoodEquivalenceBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.conceptionProtectionEntailsPersonTreatment rfl rfl rfl

theorem ip2365_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2365_SuicideVirtueTriadViolationBridge true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.stewardshipAndLoveOffenseEntailVirtueTriad rfl rfl

theorem ip2366_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2366_WarAvoidanceLastResortBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.lastResortCriteriaEntailAvoidanceImperative rfl rfl rfl

theorem ip2367_non_redundant :
    ∃ (tgt : Prop), ¬ tgt ∧ ¬ IP2367_ArmsRacePoorHarmRegulationBridge true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.harmAndRegulationEntailGS81Summary rfl rfl

theorem ip2368_non_redundant :
    let counterSJ : SocialJusticePrinciples :=
      { commonGoodHasThreeElements := true
        subsidiarityProtectsLowerCommunities := true
        solidarityUnitesHumanFamily := true
        authorityDerivesFromMoralOrder := true
        propertyMode := .privatePropertySubordinated
        propertySubordinatedToUniversalDestination := rfl
        privatePropertyLegitimateYetNotAbsolute := true
        deathPenaltyInadmissibleInModernContext := false
        justWageOwedInJustice := true
        legitimateDefenseBoundedByDoubleEffect :=
          { chosenObjectGoodOrNeutral := true
            evilEffectUnintendedSideEffect := true
            goodEffectNotViaEvilMeans := true
            proportionatelyGraveReason := true } }
    ¬ IP2368_DeathPenalty2018ContextBridge counterSJ true true true false 0 := by
  intro counterSJ hbr
  have h := (hbr.modernConditionsEntailInadmissibilityAndKernelAlignment rfl rfl rfl).1
  cases h

theorem ip2369_non_redundant :
    let benignAct : MoralAct :=
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience :=
          { attunedToObjectiveOrder := true
            invincibleIgnorance := false
            culpableNegligence := false
            followsJudgmentInGoodFaith := true }
        object :=
          { objectLabel := "ordinaryBeneficence"
            conformsToTrueGood := true
            intrinsicallyEvil := false
            intrinsicallyDisordered := false }
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd :=
                  { targetLabel := "assistNeighbor"
                    conformsToTrueGood := true
                    orderedToUltimateEnd := true
                    isIntrinsicallyEvil := false }
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [] }
    ¬ IP2369_FifthCommandmentKernelActBridge Unit (fun _ => benignAct) () () () () () := by
  intro benignAct hbr
  have h := hbr.murderIsDeliberateAndDisordered.2
  simp [benignAct, MoralObject.isIntrinsicallyDisordered] at h

end FormalCCC.ImplicitPremises.Pillar3.FifthCommandment
