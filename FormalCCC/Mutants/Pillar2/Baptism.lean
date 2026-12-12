import FormalCCC.Kernel
import FormalCCC.BlindA.Pillar2.Baptism
import FormalCCC.Adjudicated.Pillar2.Baptism

/-!
Adversarial Red-Team Mutant Suite for Pilot 2 (`P2_07_SacramentOfBaptism`,
`CCC 1213..1284`, *In Brief* `1275..1284`).

Each historical counter-position or structural relaxation (`MUT-020 .. MUT-028`,
within reserved `MUT-020..MUT-039`) is encoded as an explicit predicate
`Mutant_<Name>` and positively refuted via `theorem refutes_...` against
`FormalCCC.Kernel.Sacramental`, `FormalCCC.BlindA.Pillar2.Baptism`,
`FormalCCC.BlindB.Pillar2.Baptism`, and `CanonicalBaptismModel` (`T5-ADV-03`)
with zero incomplete proofs and zero disallowed axioms.
-/

namespace FormalCCC.Mutants.Pillar2.Baptism

open FormalCCC.Kernel
open FormalCCC.Adjudicated.Pillar2.Baptism

/--
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1271 span=0..595 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
Donatism mutant (`CCC 1256, 1271, 1272, 1280`): asserts sacramental validity
depends on the minister's personal state of grace, varies when toggling ministerial
holiness, or claims sin erases the baptismal character, allows rebaptism, or breaks
sacramental communion among validly baptized Christians.
-/
def Mutant_Donatism (M : CanonicalBaptismModel) : Prop :=
  (∀ cfg : SacramentalConfig,
    cfg.sacrament = .baptism → cfg.isValid = true → cfg.minister.isInStateOfGrace = true) ∨
  (∃ cfg : SacramentalConfig, ∃ g : Bool,
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g } }).isValid ≠ cfg.isValid) ∨
  (∃ p : M.Person, M.isBaptized p ∧
    (¬ M.noSinErasesCharacterDespiteBlockingFruit p ∨
     ¬ M.cannotBeRepeated p ∨
     M.isAbleToBeBaptized p ∨
     (M.communionStatus p ≠ .fullCatholicCommunion ∧
      M.communionStatus p ≠ .imperfectBaptismalCommunion))) ∨
  M.characterB.noSinErasesCharacterEvenWhenSinBlocksFruits = false ∨
  M.characterB.givenOnceForAllCannotBeRepeated = false

/-- @mutant id=MUT-020 target=Donatism target_ccc=[1256,1271,1272,1280] -/
theorem refutes_donatism (M : CanonicalBaptismModel) : ¬ Mutant_Donatism M := by
  intro hMut
  rcases hMut with hgrace | ⟨cfg, g, htoggle⟩ | ⟨p, hbap, hbad⟩ | hnoerase | hrepeat
  · let unholyMinisterCfg : SacramentalConfig :=
      FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
        .tripleImmersion (.latinActive true)
        { role := .priest, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
        true true false true true true
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
    have hval : unholyMinisterCfg.isValid = true := by decide
    have hst := hgrace unholyMinisterCfg rfl hval
    cases hst
  · exact htoggle (valid_independent_of_minister_holiness cfg g)
  · rcases hbad with hsin | hrep | hable | hcomm
    · exact hsin (M.baptizedCharacterEffects p hbap).2.1
    · exact hrep (M.baptizedCharacterEffects p hbap).2.2.1
    · exact ((M.eligibilityRule p).mp hable).2 hbap
    · rcases M.ecumenicalSacramentalBondOfUnity p hbap with hfull | himp
      · exact hcomm.1 hfull
      · exact hcomm.2 himp
  · have hch := M.blindBFlagsComplete.2.2.2.2.2.2.2
    simp only [FormalCCC.BlindB.Pillar2.Baptism.BaptismalCharacterEffects.isComplete,
      Bool.and_eq_true] at hch
    rw [hch.1.1.1.2] at hnoerase
    cases hnoerase
  · have hch := M.blindBFlagsComplete.2.2.2.2.2.2.2
    simp only [FormalCCC.BlindB.Pillar2.Baptism.BaptismalCharacterEffects.isComplete,
      Bool.and_eq_true] at hch
    rw [hch.1.1.2] at hrepeat
    cases hrepeat

/--
@provenance ccc_id=1215 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1216 span=508..908 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1250 span=247..487 register=R2_SACRAMENTAL
@provenance ccc_id=1253 span=160..268 register=R2_SACRAMENTAL
@provenance ccc_id=1282 span=0..252 register=R2_SACRAMENTAL
*Ex opere operantis*-only mutant (`CCC 1215, 1216, 1239, 1250, 1282`): asserts Baptism
validity requires the recipient's personal faith/openness/absence of moral obstacle,
or fails when the minister lacks sanctifying grace despite proper matter, form,
capability, ecclesial intention, and living eligible recipient, or asserts Baptism
presupposes prior human merit or mature personal faith.
-/
def Mutant_ExOpereOperantisOnly (M : CanonicalBaptismModel) : Prop :=
  (∀ cfg : SacramentalConfig,
    cfg.sacrament = .baptism → cfg.isValid = true →
      cfg.recipient.hasFaithOrEcclesialProxy = true ∧
      cfg.recipient.freeOfMoralObstacle = true ∧
      cfg.recipient.openToGrace = true) ∨
  (∃ cfg : SacramentalConfig,
    cfg.sacrament = .baptism ∧
    cfg.matter.kind = .baptism ∧
    cfg.matter.isProperMatter = true ∧
    cfg.form.kind = .baptism ∧
    cfg.form.isProperForm = true ∧
    cfg.form.trinitarianInvocation = true ∧
    cfg.ministerCapable = true ∧
    cfg.intention.isSufficient = true ∧
    cfg.recipient.isLivingHuman = true ∧
    cfg.recipient.eligibleRecipient = true ∧
    cfg.minister.isInStateOfGrace = false ∧
    cfg.isValid = false) ∨
  ¬ M.origins.conferredOnThoseBringingNothingOfOwn ∨
  ¬ M.origins.washingOfRegenerationRequiredForKingdom ∨
  ¬ M.origins.essentialWaterValid .tripleImmersion ∨
  ¬ M.infantBaptismManifestsGratuitousGrace ∨
  ¬ M.faithRequiredIsBeginningNotMature ∨
  M.institution.enlightenmentAndGratuitousGiftWithoutPriorMerit = false ∨
  M.infantDoctrine.sheerGratuitousnessOfGraceManifestInInfants = false

/-- @mutant id=MUT-021 target=ExOpereOperantisOnly target_ccc=[1215,1216,1239,1250,1282] -/
theorem refutes_ex_opere_operantis_only (M : CanonicalBaptismModel) :
    ¬ Mutant_ExOpereOperantisOnly M := by
  intro hMut
  rcases hMut with hsub | ⟨cfg, hsac, hmk, hmp, hfk, hfp, hftr, hmin, hint, hliv, helig, _, hinv⟩ |
    hnoth | hwash | hwat | hgrat | hbeg | hmerit | hinf
  · let unopenCfg : SacramentalConfig :=
      FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
        .tripleImmersion (.latinActive true)
        { role := .priest, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
        true true false false false false
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
    have hval : unopenCfg.isValid = true := by decide
    have hreq := hsub unopenCfg rfl hval
    have hfaith : unopenCfg.recipient.hasFaithOrEcclesialProxy = false := rfl
    rw [hfaith] at hreq
    cases hreq.1
  · have hcalc : cfg.isValid = true := by
      simp [SacramentalConfig.isValid, hsac, hmk, hmp, hfk, hfp, hftr, hmin, hint, hliv, helig]
      rfl
    rw [hcalc] at hinv
    cases hinv
  · exact hnoth M.origins.basisAndNewLifeHold.2.2.2.2.2.2
  · exact hwash M.origins.basisAndNewLifeHold.2.2.2.2.1
  · exact hwat M.origins.tripleWaterModesValid.1
  · exact hgrat M.formationAndInfantDoctrineHold.2.2.1
  · exact hbeg M.formationAndInfantDoctrineHold.2.2.2.2.2.2.2.2.1
  · have hinst := M.blindBFlagsComplete.1
    simp only [FormalCCC.BlindB.Pillar2.Baptism.BaptismalInstitutionAndMeaning.isComplete,
      Bool.and_eq_true] at hinst
    rw [hinst.1.1.1.1.1.1.1.1.2] at hmerit
    cases hmerit
  · have hinfB := M.blindBFlagsComplete.2.2.2.1
    simp only [FormalCCC.BlindB.Pillar2.Baptism.InfantBaptismAndFaithEconomy.isComplete,
      Bool.and_eq_true] at hinfB
    rw [hinfB.1.1.1.1.1.1.2] at hinf
    cases hinf

/--
@provenance ccc_id=1228 span=0..223 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
Invalid matter mutant (`CCC 1228, 1239, 1278`): asserts defective non-water matter
or mismatched sacramental matter produces valid Baptism, or denies the water-word
sacramental constitution and canonical triple immersion/pouring water modes.
-/
def Mutant_InvalidMatterBaptism (M : CanonicalBaptismModel) : Prop :=
  (∃ cfg : SacramentalConfig,
    cfg.sacrament = .baptism ∧
    (cfg.matter.isProperMatter = false ∨ cfg.matter.kind ≠ .baptism) ∧
    cfg.isValid = true) ∨
  (∃ cfgB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig,
    cfgB.waterUsed = false ∧ cfgB.toKernelConfig.isValid = true) ∨
  ¬ M.origins.wordBroughtToWaterBecomesSacrament ∨
  ¬ M.origins.essentialWaterValid .tripleImmersion ∨
  ¬ M.origins.essentialWaterValid .triplePouring ∨
  M.institution.wordJoinedToMaterialWaterMakesSacrament = false

/-- @mutant id=MUT-022 target=InvalidMatterBaptism target_ccc=[1228,1239,1278] -/
theorem refutes_invalid_matter_baptism (M : CanonicalBaptismModel) :
    ¬ Mutant_InvalidMatterBaptism M := by
  intro hMut
  rcases hMut with ⟨cfg, hsac, hmat, hval⟩ | ⟨cfgB, hwater, hvalB⟩ | hword | himm | hpour | hjoin
  · rcases hmat with hprop | hkind
    · simp [SacramentalConfig.isValid, hprop] at hval
    · simp only [SacramentalConfig.isValid, hsac, Bool.and_eq_true] at hval
      have hbeq : (cfg.matter.kind == SacramentKind.baptism) = true := hval.1.1.1.1.1.1
      cases hmk : cfg.matter.kind <;> rw [hmk] at hbeq hkind
      · exact hkind rfl
      all_goals exact Bool.noConfusion hbeq
  · simp [FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig.toKernelConfig,
      SacramentalConfig.isValid, hwater] at hvalB
  · exact hword M.origins.institutionAndGreatCommissionHold.2.2.2.2.2.2.2.2
  · exact himm M.origins.tripleWaterModesValid.1
  · exact hpour M.origins.tripleWaterModesValid.2
  · have hinst := M.blindBFlagsComplete.1
    simp only [FormalCCC.BlindB.Pillar2.Baptism.BaptismalInstitutionAndMeaning.isComplete,
      Bool.and_eq_true] at hinst
    rw [hinst.2] at hjoin
    cases hjoin

/--
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=103..247 register=R2_SACRAMENTAL
@provenance ccc_id=1278 span=0..205 register=R2_SACRAMENTAL
Invalid formula mutant (`CCC 1240, 1256, 1278`): asserts a defective non-Trinitarian
or improper verbal formula yields valid Baptism (even in emergency necessity), or
denies the Trinitarian baptismal mandate.
-/
def Mutant_InvalidFormulaBaptism (M : CanonicalBaptismModel) : Prop :=
  (∃ cfg : SacramentalConfig,
    cfg.sacrament = .baptism ∧
    (cfg.form.trinitarianInvocation = false ∨
     cfg.form.isProperForm = false ∨
     cfg.form.kind ≠ .baptism) ∧
    cfg.isValid = true) ∨
  (∃ (waterMode : FormalCCC.BlindA.Pillar2.Baptism.BaptismWaterMode)
     (minister : SacramentalMinister)
     (wills liv already proxy obs openG : Bool)
     (ctx : EcclesialContext) (allowGen : Bool),
    (FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
      waterMode .nonTrinitarian minister wills liv already proxy obs openG ctx allowGen).isValid = true) ∨
  (∃ cfgB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig,
    cfgB.verbalForm = .defectiveNonTrinitarian ∧ cfgB.toKernelConfig.isValid = true) ∨
  (∃ tr : FormalCCC.BlindA.Pillar2.Baptism.EcclesialTradition,
    M.origins.essentialFormulaValid tr .nonTrinitarian) ∨
  ¬ M.origins.greatCommissionBaptizeInTrinitarianName

/-- @mutant id=MUT-023 target=InvalidFormulaBaptism target_ccc=[1240,1256,1278] -/
theorem refutes_invalid_formula_baptism (M : CanonicalBaptismModel) :
    ¬ Mutant_InvalidFormulaBaptism M := by
  intro hMut
  rcases hMut with ⟨cfg, hsac, hfrm, hval⟩ |
    ⟨waterMode, minister, wills, liv, already, proxy, obs, openG, ctx, allowGen, hvalA⟩ |
    ⟨cfgB, hdef, hvalB⟩ | ⟨tr, hnt⟩ | hmnd
  · rcases hfrm with htrin | hprop | hkind
    · have hbs : (SacramentKind.baptism == SacramentKind.baptism) = true := rfl
      simp [SacramentalConfig.isValid, hsac, htrin, hbs] at hval
    · simp [SacramentalConfig.isValid, hprop] at hval
    · simp only [SacramentalConfig.isValid, hsac, Bool.and_eq_true] at hval
      have hbeq : (cfg.form.kind == SacramentKind.baptism) = true := hval.1.1.1.1.2.1.1
      cases hfk : cfg.form.kind <;> rw [hfk] at hbeq hkind
      · exact hkind rfl
      all_goals exact Bool.noConfusion hbeq
  · have hinv := FormalCCC.BlindA.Pillar2.Baptism.non_trinitarian_formula_invalid
      waterMode minister wills liv already proxy obs openG ctx allowGen
    rw [hinv] at hvalA
    cases hvalA
  · simp only [FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig.toKernelConfig,
      FormalCCC.BlindB.Pillar2.Baptism.BaptismalVerbalForm.toSacramentalForm,
      SacramentalConfig.isValid, hdef,
      FormalCCC.BlindB.Pillar2.Baptism.BaptismalVerbalForm.invokesTrinity] at hvalB
    simp at hvalB
  · exact M.origins.trinitarianFormulasValid.2.2 tr hnt
  · exact hmnd M.origins.institutionAndGreatCommissionHold.2.2.1

/--
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
Validity-equals-fruitfulness mutant (`CCC 1258, 1272`): collapses valid Baptism into
automatic grace fruitfulness despite recipient moral obstacles (*obex*), or forces every
extraordinary grace channel (such as martyrdom) to be a sacrament or imprint character.
-/
def Mutant_ValidityEqualsFruitfulness (M : CanonicalBaptismModel) : Prop :=
  (∀ cfg : SacramentalConfig,
    cfg.sacrament = .baptism → cfg.isValid = true → cfg.isFruitful = true) ∨
  (∀ cfgB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig,
    cfgB.toKernelConfig.isValid = true → cfgB.toKernelConfig.isFruitful = true) ∨
  (∀ w : ExtraordinaryGraceWitness,
    w.isCanonical = true → w.confersFruitsOfBaptism = true → w.isSacrament = true) ∨
  M.bloodWitness.isSacrament = true ∨
  M.bloodWitness.confersFruitsOfBaptism = false ∨
  M.bloodWitness.imprintsCharacter = true ∨
  (∃ p : M.Person, M.isBaptized p ∧ ¬ M.noSinErasesCharacterDespiteBlockingFruit p)

/-- @mutant id=MUT-024 target=ValidityEqualsFruitfulness target_ccc=[1258,1272] -/
theorem refutes_validity_equals_fruitfulness (M : CanonicalBaptismModel) :
    ¬ Mutant_ValidityEqualsFruitfulness M := by
  intro hMut
  rcases hMut with hkern | hblindB | hextr | hbsac | hbfr | hbchar | ⟨p, hbap, hnoerase⟩
  · let obexCfg : SacramentalConfig :=
      FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
        .triplePouring .easternPassive
        { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
        true true false true false false
        { isEmergencyNecessity := false, followsLiturgicalNorms := true }
    have hval : obexCfg.isValid = true := by decide
    have hfr := hkern obexCfg rfl hval
    have hnotfr : obexCfg.isFruitful = false := by decide
    rw [hnotfr] at hfr
    cases hfr
  · have hval : FormalCCC.BlindB.Pillar2.Baptism.witnessValidUnfruitfulBaptism.toKernelConfig.isValid = true := by
      decide
    have hfr := hblindB FormalCCC.BlindB.Pillar2.Baptism.witnessValidUnfruitfulBaptism hval
    have hnotfr : FormalCCC.BlindB.Pillar2.Baptism.witnessValidUnfruitfulBaptism.toKernelConfig.isFruitful = false := by
      decide
    rw [hnotfr] at hfr
    cases hfr
  · have hcan := M.bloodWitnessCanonical.2
    have hcanSplit := hcan
    simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcanSplit
    have hsac := hextr M.bloodWitness hcan hcanSplit.1.1.2
    rw [hcanSplit.1.1.1] at hsac
    cases hsac
  · have hcan := M.bloodWitnessCanonical.2
    simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
    rw [hcan.1.1.1] at hbsac
    cases hbsac
  · have hcan := M.bloodWitnessCanonical.2
    simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
    rw [hcan.1.1.2] at hbfr
    cases hbfr
  · have hcan := M.bloodWitnessCanonical.2
    simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
    rw [hcan.1.2] at hbchar
    cases hbchar
  · exact hnoerase (M.baptizedCharacterEffects p hbap).2.1

/--
@provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
@provenance ccc_id=1281 span=0..260 register=R2_SACRAMENTAL
Unqualified water rigorism mutant (`CCC 1257, 1258, 1259, 1260, 1281`): asserts that
sacramental Baptism is an unqualified necessary condition for any person's salvation
(`∀ q, M.canBeSaved q → M.isBaptized q`), excluding martyrs, catechumens with desire,
and grace-moved sincere seekers.
-/
def Mutant_UnqualifiedWaterRigorism (M : CanonicalBaptismModel) : Prop :=
  ∀ q : M.Person, M.canBeSaved q → M.isBaptized q

/-- @mutant id=MUT-025 target=UnqualifiedWaterRigorism target_ccc=[1257,1258,1259,1260,1281] -/
theorem refutes_unqualified_water_rigorism
    (M : CanonicalBaptismModel) {p : M.Person}
    (hunbap : ¬ M.isBaptized p)
    (hextr : M.sufferedDeathForFaithUnbaptized p ∨
             M.diedCatechumenWithExplicitDesireRepentanceCharity p ∨
             M.ignorantOfGospelAndChurchSeeksTruthDoesGodWill p)
    (hfruits : ∀ q, M.receivesFruitsOfBaptismWithoutSacrament q → M.canBeSaved q) :
    ¬ Mutant_UnqualifiedWaterRigorism M :=
  adjudicated_unqualified_rigorism_refuted M hunbap hextr hfruits

/--
@provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=0..527 register=R2_SACRAMENTAL
Divine sacramental-bondage mutant (`CCC 1257, 1258, 1260`): denies God's freedom from
being bound by His sacraments, denies the Spirit's universal offer of the Paschal
mystery, or denies that unbaptized martyrdom confers baptismal fruits.
-/
def Mutant_DivineBoundBySacraments (M : CanonicalBaptismModel) : Prop :=
  ¬ M.godBoundSalvationToBaptismYetNotBoundBySacraments ∨
  ¬ M.spiritOffersPaschalPossibilityToAll ∨
  M.bloodWitness.divineFreedomNotBound = false ∨
  (∃ p : M.Person, M.sufferedDeathForFaithUnbaptized p ∧
    ¬ M.receivesFruitsOfBaptismWithoutSacrament p)

/-- @mutant id=MUT-026 target=DivineBoundBySacraments target_ccc=[1257,1258,1260] -/
theorem refutes_divine_bound_by_sacraments (M : CanonicalBaptismModel) :
    ¬ Mutant_DivineBoundBySacraments M := by
  intro hMut
  rcases hMut with hnotb | hsp | hdiv | ⟨p, hmart, hnofruit⟩
  · exact hnotb M.necessityAndMercyPrinciplesHold.2.2.2.1
  · exact hsp M.necessityAndMercyPrinciplesHold.2.2.2.2.1
  · have hcan := M.bloodWitnessCanonical.2
    simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true] at hcan
    rw [hcan.2] at hdiv
    cases hdiv
  · exact hnofruit (M.baptismOfBloodConfersFruits p hmart)

/--
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=279..326 register=R2_SACRAMENTAL
@provenance ccc_id=1280 span=0..212 register=R2_SACRAMENTAL
Rebaptism and non-living recipient mutant (`CCC 1246, 1272, 1280`): asserts an already
baptized person or non-living human can receive a valid Baptism.
-/
def Mutant_RepeatBaptismOrDeadRecipient (M : CanonicalBaptismModel) : Prop :=
  (∃ (waterMode : FormalCCC.BlindA.Pillar2.Baptism.BaptismWaterMode)
     (formula : FormalCCC.BlindA.Pillar2.Baptism.BaptismVerbalFormula)
     (minister : SacramentalMinister)
     (wills liv proxy obs openG : Bool)
     (ctx : EcclesialContext) (allowGen : Bool),
    (FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
      waterMode formula minister wills liv true proxy obs openG ctx allowGen).isValid = true) ∨
  (∃ cfgB : FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig,
    (cfgB.alreadyBaptized = true ∨ cfgB.isLivingHuman = false) ∧
    cfgB.toKernelConfig.isValid = true) ∨
  (∃ p : M.Person, M.isAbleToBeBaptized p ∧ (¬ M.isLivingPerson p ∨ M.isBaptized p))

/-- @mutant id=MUT-027 target=RepeatBaptismOrDeadRecipient target_ccc=[1246,1272,1280] -/
theorem refutes_repeat_baptism_or_dead_recipient (M : CanonicalBaptismModel) :
    ¬ Mutant_RepeatBaptismOrDeadRecipient M := by
  intro hMut
  rcases hMut with ⟨waterMode, formula, minister, wills, liv, proxy, obs, openG, ctx, allowGen, hvalA⟩ |
    ⟨cfgB, hcond, hvalB⟩ | ⟨p, hable, hbad⟩
  · have hinv := FormalCCC.BlindA.Pillar2.Baptism.already_baptized_invalid
      waterMode formula minister wills liv proxy obs openG ctx allowGen
    rw [hinv] at hvalA
    cases hvalA
  · rcases hcond with halr | hdead
    · simp [FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig.toKernelConfig,
        SacramentalConfig.isValid, halr] at hvalB
    · simp [FormalCCC.BlindB.Pillar2.Baptism.BaptismalCelebrationConfig.toKernelConfig,
        SacramentalConfig.isValid, hdead] at hvalB
  · have helig := (M.eligibilityRule p).mp hable
    rcases hbad with hnliv | hbap
    · exact hnliv helig.1
    · exact helig.2 hbap

/--
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1284 span=0..270 register=R2_SACRAMENTAL
Ministerial-intention and emergency-rule mutant (`CCC 1256, 1284`): asserts Baptism
is valid without sufficient ecclesial intention (`toDoWhatChurchDoes`), or valid outside
emergency necessity for an unbaptized/lay minister, or denies emergency Baptism
validity for any person holding sufficient ecclesial intention.
-/
def Mutant_MissingChurchIntentionOrNonEmergencyLay (M : CanonicalBaptismModel) : Prop :=
  (∃ cfg : SacramentalConfig,
    cfg.sacrament = .baptism ∧ cfg.intention.isSufficient = false ∧ cfg.isValid = true) ∨
  (∃ (waterMode : FormalCCC.BlindA.Pillar2.Baptism.BaptismWaterMode)
     (formula : FormalCCC.BlindA.Pillar2.Baptism.BaptismVerbalFormula)
     (grace auth wills liv already proxy obs openG followsLit allowGen : Bool),
    (FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig
      waterMode formula
      { role := .layOrUnbaptized, isInStateOfGrace := grace, hasCanonicalJurisdictionOrNecessity := auth }
      wills liv already proxy obs openG
      { isEmergencyNecessity := false, followsLiturgicalNorms := followsLit } allowGen).isValid = true) ∨
  (∃ intent : MinisterialIntention,
    intent.isSufficient = true ∧
    ¬ M.emergencyValidlyBaptizes .layOrUnbaptized .triplePouring (.latinActive true) intent)

/-- @mutant id=MUT-028 target=MissingChurchIntentionOrNonEmergencyLay target_ccc=[1256,1284] -/
theorem refutes_missing_church_intention_or_non_emergency_lay (M : CanonicalBaptismModel) :
    ¬ Mutant_MissingChurchIntentionOrNonEmergencyLay M := by
  intro hMut
  rcases hMut with ⟨cfg, _, hint, hval⟩ |
    ⟨waterMode, formula, grace, auth, wills, liv, already, proxy, obs, openG, followsLit, allowGen, hvalLay⟩ |
    ⟨intent, hint, hnoemg⟩
  · simp [SacramentalConfig.isValid, hint] at hval
  · simp [FormalCCC.BlindA.Pillar2.Baptism.mkBaptismSacramentalConfig,
      SacramentalConfig.isValid, SacramentalConfig.ministerCapable,
      SacramentalMinister.isOrdinaryMinisterForBaptism] at hvalLay
  · exact hnoemg (M.emergencyRuleAnyPerson .layOrUnbaptized .triplePouring (.latinActive true) intent rfl rfl hint)

end FormalCCC.Mutants.Pillar2.Baptism
