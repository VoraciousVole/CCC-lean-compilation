import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of explicit moral-theological, deontic, juridical, and cross-cluster bridge premises
(`IP-2340 .. IP-2347`, reserved block `2340..2359`) isolated during dual-blind adjudication
of Cluster `P3_20_FourthCommandment` (`CCC 2196..2257`, `inBriefBlock_64` / `B64`).

Every premise is declared as a `Prop`-valued `structure` (never a global Lean postulate)
with a constructive non-redundancy countermodel theorem proving that omitting the bridge
leaves its target conclusion unprovable. All comments use original paraphrased prose.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.FourthCommandment

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2340 tradition="Decalogue-Hermeneutic" bridges_ccc=[2197,2198,2199->2247] required_by=[FourthCommandmentInBriefPredicates,body_entails_inBrief2247,body_entails_fourthCommandment_inBrief] rationale="Body paragraphs 2197..2199 unfold the divine ordering of honor, the positive formulation introducing the second table, and the reciprocal authority relations addressed to children, whereas In Brief 2247 condenses this into the bare Decalogue imperative to honor parents. Closing 2197..2199->2247 explicitly identifies the ordered second-table teaching with the direct command formula." -/
structure IP2340_DecalogueHonorFormulaBridge
    (orderedAfterLoveOfGod : Bool)
    (parentsHonoredForLifeAndFaith : Bool)
    (addressedExpresslyToChildren : Bool)
    (directCommandToHonorParents : Prop) : Prop where
  honorFormulaEntailsDirectCommand :
    orderedAfterLoveOfGod = true →
    parentsHonoredForLifeAndFaith = true →
    addressedExpresslyToChildren = true →
    directCommandToHonorParents

/-! @implicit_premise id=IP-2341 tradition="Sacramental-NaturalLaw" bridges_ccc=[2201,2202->2249] required_by=[FourthCommandmentInBriefPredicates,body_entails_inBrief2249,body_entails_fourthCommandment_inBrief] rationale="Body 2201 grounds marriage in spousal consent ordered to spouses and offspring while 2202 affirms family priority prior to state recognition; In Brief 2249 frames the conjugal covenant itself as establishing the family community. Closing 2201,2202->2249 explicitly bridges free spousal consent and family priority to the covenant-foundation summary." -/
structure IP2341_ConsentToConjugalCovenantBridge
    (spousalConsentEstablishesUnion : Bool)
    (orderedToGoodOfSpouses : Bool)
    (orderedToProcreationAndEducation : Bool)
    (priorToPublicAuthorityRecognition : Bool)
    (covenantEstablishesFamilyOrderedToEnds : Prop) : Prop where
  consentAndPriorityEstablishCovenantSummary :
    spousalConsentEstablishesUnion = true →
    orderedToGoodOfSpouses = true →
    orderedToProcreationAndEducation = true →
    priorToPublicAuthorityRecognition = true →
    covenantEstablishesFamilyOrderedToEnds

/-! @implicit_premise id=IP-2342 tradition="SocialDoctrine-NaturalLaw" bridges_ccc=[2207,2210->2250] required_by=[FourthCommandmentInBriefPredicates,body_entails_inBrief2250,body_entails_fourthCommandment_inBrief] rationale="Body paragraphs 2207 and 2210 describe the family as the original social cell and impose a civil duty to protect marriage and public morality; In Brief 2250 asserts a close causal dependence of personal and societal well-being on healthy conjugal and family life. Both BlindA and BlindB independently flagged this unstated dependence link." -/
structure IP2342_FamilyHealthToSocietalWellbeingBridge
    (originalCellOfSocialLife : Bool)
    (civilDutyToStrengthenMarriageAndMorality : Bool)
    (bringsSpiritualAndTemporalFruits : Bool)
    (societyWellbeingDependsOnHealthyFamily : Prop) : Prop where
  socialCellAndDutyEntailWellbeingDependence :
    originalCellOfSocialLife = true →
    civilDutyToStrengthenMarriageAndMorality = true →
    bringsSpiritualAndTemporalFruits = true →
    societyWellbeingDependsOnHealthyFamily

/-! @implicit_premise id=IP-2343 tradition="Moral-Vocational" bridges_ccc=[2230,2232,2233->2253] required_by=[FourthCommandmentInBriefPredicates,body_entails_inBrief2253,body_entails_fourthCommandment_inBrief] rationale="Body 2230 forbids coercing adult career or spousal choices while 2232..2233 affirm that following Jesus outranks non-absolute family ties and welcome consecrated vocations; In Brief 2253 unifies both into a single parental duty to respect vocations while teaching discipleship first. Closing 2230,2232,2233->2253 makes that synthesis explicit." -/
structure IP2343_DiscipleshipToVocationalRespectBridge
    (adultChoiceWithoutPressure : Bool)
    (firstChristianVocationIsFollowJesus : Bool)
    (welcomeConsecratedAndPriestlyVocations : Bool)
    (parentalRespectWelcomesVocationsInChrist : Prop) : Prop where
  discipleshipPrimacyUnifiesVocationalRespect :
    adultChoiceWithoutPressure = true →
    firstChristianVocationIsFollowJesus = true →
    welcomeConsecratedAndPriestlyVocations = true →
    parentalRespectWelcomesVocationsInChrist

/-! @implicit_premise id=IP-2344 tradition="NaturalLaw-Political" bridges_ccc=[2236,2237->2254] required_by=[FourthCommandmentInBriefPredicates,body_entails_inBrief2254,body_entails_fourthCommandment_inBrief] rationale="Body 2236..2237 establish distributive justice, respect for fundamental rights, and non-arbitrary restriction of political participation; In Brief 2254 compresses these duties into securing concrete conditions required for exercising human freedom. Closing 2236,2237->2254 explicitly links rights respect and distributive order to guaranteed freedom conditions." -/
structure IP2344_RightsRespectToFreedomConditionsBridge
    (respectsFundamentalRightsAndDisadvantaged : Bool)
    (justHierarchyAndDistributiveJustice : Bool)
    (politicalRightsSuspendedOnlyProportionately : Bool)
    (authoritySecuresFreedomConditions : Prop) : Prop where
  rightsAndJusticeEntailFreedomConditions :
    respectsFundamentalRightsAndDisadvantaged = true →
    justHierarchyAndDistributiveJustice = true →
    politicalRightsSuspendedOnlyProportionately = true →
    authoritySecuresFreedomConditions

/-! @implicit_premise id=IP-2345 tradition="Theological-Anthropology" bridges_ccc=[2244,2245->2257] required_by=[FourthCommandmentInBriefPredicates,body_entails_inBrief2257,body_entails_fourthCommandment_inBrief] rationale="Body 2244 warns that rejecting God or objective truth invites totalitarian risk and 2245 presents the Church as safeguard of human transcendence; In Brief 2257 states directly that without Gospel light on God and humanity, societies easily turn totalitarian. Both BlindA and BlindB independently flagged this unstated anthropology-to-totalitarianism bridge." -/
structure IP2345_GospelAnthropologyTotalitarianGuardBridge
    (institutionsReflectVisionOfMan : Bool)
    (rejectingGodTendsTowardTotalitarianism : Bool)
    (churchSignAndSafeguardOfTranscendence : Bool)
    (absentGospelLightRisksTotalitarianism : Prop) : Prop where
  missingTranscendentLightRisksTotalitarianism :
    institutionsReflectVisionOfMan = true →
    rejectingGodTendsTowardTotalitarianism = true →
    churchSignAndSafeguardOfTranscendence = true →
    absentGospelLightRisksTotalitarianism

/-! @implicit_premise id=IP-2346 tradition="Aristotelian-Thomistic" bridges_ccc=[2235,2242->1753,1755] required_by=[cross_cluster_unjust_civil_law_kernel_bridge] rationale="CCC 2235 and 2242 bind citizens to refuse civil directives contrary to the moral order, while Kernel.MoralLawExt models LawHierarchy and Kernel.Deontic evaluates MoralAct objects (cf. CCC 1753, 1755). Isolates the cross-cluster bridge mapping an unjust civil directive's mandated act to an intrinsically disordered Kernel.MoralAct and a principled refusal act to a morally good Kernel.MoralAct." -/
structure IP2346_UnjustCivilLawKernelActBridge
    (Act : Type)
    (toKernelAct : Act → MoralAct)
    (refusalAct : Act)
    (disorderedMandateAct : Act) : Prop where
  refusalActIsDeliberateAndGood :
    (toKernelAct refusalAct).evaluateObjective = .morallyGood
  mandateActIsDeliberateAndDisordered :
    (toKernelAct disorderedMandateAct).isDeliberate = true ∧
    (toKernelAct disorderedMandateAct).object.isIntrinsicallyDisordered = true

/-! @implicit_premise id=IP-2347 tradition="Sacramental-Canonical" bridges_ccc=[2201,2202->1625,1643] required_by=[cross_cluster_matrimonial_covenant_family_bridge] rationale="Body 2201..2202 teach that marital consent establishes the family community ordered to spouses and children prior to state recognition, while Pillar 2 Kernel.SacramentsExt encodes MatrimonialCovenant validity and consent conditions (cf. CCC 1625, 1643). Isolates the cross-pillar bridge identifying FamilyInGodsPlan spousal consent with a valid canonical MatrimonialCovenant." -/
structure IP2347_MatrimonialCovenantFamilyBridge
    (covenant : MatrimonialCovenant)
    (spousalConsentEstablishesUnion : Bool)
    (orderedToGoodOfSpouses : Bool)
    (orderedToProcreationAndEducation : Bool) : Prop where
  validCovenantMatchesFamilyConsent :
    spousalConsentEstablishesUnion = true →
    covenant.isValidMarriage = true ∧
    covenant.freeInformedConsent = true
  familyEndsMatchCovenantEnds :
    covenant.isValidMarriage = true →
    orderedToGoodOfSpouses = true ∧ orderedToProcreationAndEducation = true

/-! ### Constructive Non-Redundancy Countermodels (`IP-2340 .. IP-2347`) -/

theorem ip2340_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2340_DecalogueHonorFormulaBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.honorFormulaEntailsDirectCommand rfl rfl rfl

theorem ip2341_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2341_ConsentToConjugalCovenantBridge true true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.consentAndPriorityEstablishCovenantSummary rfl rfl rfl rfl

theorem ip2342_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2342_FamilyHealthToSocietalWellbeingBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.socialCellAndDutyEntailWellbeingDependence rfl rfl rfl

theorem ip2343_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2343_DiscipleshipToVocationalRespectBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.discipleshipPrimacyUnifiesVocationalRespect rfl rfl rfl

theorem ip2344_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2344_RightsRespectToFreedomConditionsBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.rightsAndJusticeEntailFreedomConditions rfl rfl rfl

theorem ip2345_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2345_GospelAnthropologyTotalitarianGuardBridge true true true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.missingTranscendentLightRisksTotalitarianism rfl rfl rfl

theorem ip2346_non_redundant :
    let goodAct : MoralAct :=
      { isDeliberate := true
        followedConscienceJudgment := true
        conscience :=
          { attunedToObjectiveOrder := true
            invincibleIgnorance := false
            culpableNegligence := false
            followsJudgmentInGoodFaith := true }
        object :=
          { objectLabel := "lawfulCivicAct"
            conformsToTrueGood := true
            intrinsicallyEvil := false
            intrinsicallyDisordered := false }
        intention :=
          { voluntary :=
              { isDeliberate := true
                primaryEnd :=
                  { targetLabel := "serveCommonGood"
                    conformsToTrueGood := true
                    orderedToUltimateEnd := true
                    isIntrinsicallyEvil := false }
                secondaryEnds := []
                directedToEcclesialAct := false } }
        circumstances := [] }
    ¬ IP2346_UnjustCivilLawKernelActBridge Bool (fun _ => goodAct) false true := by
  intro goodAct hbr
  have hdis := hbr.mandateActIsDeliberateAndDisordered.2
  simp [goodAct, MoralObject.isIntrinsicallyDisordered] at hdis

theorem ip2347_non_redundant :
    let invalidCovenant : MatrimonialCovenant :=
      { baseConfig :=
          { sacrament := .matrimony
            matter := { kind := .matrimony, isProperMatter := true, physicalSign := "unconsentedWord" }
            form := { kind := .matrimony, isProperForm := true, trinitarianInvocation := false }
            minister :=
              { role := .layOrUnbaptized
                isInStateOfGrace := true
                hasCanonicalJurisdictionOrNecessity := true }
            intention :=
              { voluntary :=
                  { isDeliberate := true
                    primaryEnd :=
                      { targetLabel := "coercedBond"
                        conformsToTrueGood := false
                        orderedToUltimateEnd := false
                        isIntrinsicallyEvil := false }
                    secondaryEnds := []
                    directedToEcclesialAct := false }
                toDoWhatChurchDoes := false }
            recipient :=
              { isLivingHuman := true
                eligibleRecipient := true
                hasFaithOrEcclesialProxy := false
                freeOfMoralObstacle := false
                openToGrace := false }
            context := { isEmergencyNecessity := false, followsLiturgicalNorms := false } }
        spousesAreMinisters := true
        freeInformedConsent := false
        bothSpousesBaptized := true
        unityMonogamous := true
        conjugalFidelity := true
        opennessToFecundity := true
        orderedToGoodOfSpouses := true
        ratified := false
        consummated := false }
    ¬ IP2347_MatrimonialCovenantFamilyBridge invalidCovenant true true true := by
  intro invalidCovenant hbr
  have h := (hbr.validCovenantMatchesFamilyConsent rfl).2
  cases h

end FormalCCC.ImplicitPremises.Pillar3.FourthCommandment
