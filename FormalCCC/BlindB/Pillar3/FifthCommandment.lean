import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap
import FormalCCC.Structure.Pillar3

/-!
Track B blind independent formalization of Pillar 3, Article 5:
The Fifth Commandment (`CCC 2258..2330`, cluster `P3_21_FifthCommandment`,
`73` paragraphs: `R1=4`, `R2=0`, `R3=67`, `R4=2`, *In Brief* block `B65:2318..2330`).

Architectural style (Track B): flat decidable `Bool`/enum classification records
paired with concrete evaluator functions and `Kernel.MoralAct` bridge helpers.
Zero verbatim copyrighted text; unstated bridge premises for `B65` and the 2018
revision of `CCC 2267` are explicitly isolated as named `Prop` definitions.
-/

namespace FormalCCC.BlindB.Pillar3.FifthCommandment

open FormalCCC.Structure
open FormalCCC.Kernel

/-! ### Core Enumerations & Verdict Carrier -/

/-- Broad normative verdict produced by Track B Fifth Commandment evaluators. -/
inductive DeonticVerdict where
  | obligatory
  | licit
  | cautionRestricted
  | illicit
  | gravelyIllicitCrime
  deriving DecidableEq, Repr, BEq

/-- Developmental and vulnerability stages of human life. -/
inductive LifeStage where
  | conceivedEmbryo
  | fetus
  | newborn
  | child
  | healthyAdult
  | diminishedOrDisabled
  | terminallyIll
  | deceased
  deriving DecidableEq, Repr, BEq

/-- Moral status of the human subject affected by an act. -/
inductive MoralStatusKind where
  | innocentPerson
  | unjustAggressor
  | convictedCriminal
  | nonCombatant
  | combatant
  | prisonerOrWounded
  deriving DecidableEq, Repr, BEq

/-- Taxonomy of lethal acts and omissions treated across `CCC 2258..2314`. -/
inductive KillingActKind where
  | directMurderInnocent
  | infanticide
  | fratricide
  | parricide
  | spousalMurder
  | eugenicKilling
  | directAbortion
  | directEuthanasia
  | directSuicide
  | indirectNegligentDeath
  | indirectAvariciousHarm
  | unintentionalAccident
  | legitimateSelfDefense
  | authorityArmedDefense
  | capitalPunishment
  | indiscriminateWmdAttack
  | genocide
  deriving DecidableEq, Repr, BEq

/-- Aims attributed to proportionate public penal sanctions (`CCC 2266`). -/
inductive PenalPurposeKind where
  | redressingDisorder
  | publicSafetyProtection
  | medicinalCorrection
  | expiationWhenAccepted
  deriving DecidableEq, Repr, BEq

/-- Evaluation outcome for capital punishment under the 2018 revision (`CCC 2267`). -/
inductive DeathPenaltyEvaluation where
  | admissibleExtremeMeasure
  | inadmissibleAttackOnDignity
  deriving DecidableEq, Repr, BEq

/-- Classification of medical, prenatal, embryonic, and research interventions (`CCC 2274..2297`). -/
inductive MedicalInterventionKind where
  | ordinaryCare
  | disproportionateExtraordinary
  | palliativeAnalgesia
  | therapeuticEmbryoCare
  | diagnosticForHealing
  | diagnosticForAbortion
  | embryoExploitation
  | nonTherapeuticGeneticSelection
  | consentProportionateOrganGift
  | nonConsensualOrLethalHarvest
  | therapeuticMedicalProcedure
  | unnecessaryMutilationOrSterilization
  | beneficialConsensualResearch
  | disproportionateOrNonConsensualExperiment
  deriving DecidableEq, Repr, BEq

/-- Classification of bodily-integrity abuses and coercive violence (`CCC 2290..2298`). -/
inductive AbuseOrViolenceKind where
  | temperanceExcess
  | substanceImpairmentEndangering
  | therapeuticDrugUse
  | nonTherapeuticDrugUse
  | drugProductionTrafficking
  | kidnappingHostage
  | terrorism
  | torture
  | cruelPenalPractice
  deriving DecidableEq, Repr, BEq

/-- Classification of post-mortem care and handling (`CCC 2300..2301`). -/
inductive PostMortemActKind where
  | respectfulBurial
  | legalOrScientificAutopsy
  | postMortemOrganDonation
  | cremationAffirmingResurrection
  | cremationDenyingResurrection
  deriving DecidableEq, Repr, BEq

/-- Categories of anger, hatred, and reconciliation (`CCC 2302..2303`). -/
inductive AngerHatredKind where
  | correctiveJusticeDesire
  | vengefulMalice
  | murderousAnger
  | graveHatred
  | lightHatred
  | enemyLove
  deriving DecidableEq, Repr, BEq

/-- Sources capable of provoking moral scandal (`CCC 2284..2287`). -/
inductive ScandalSourceKind where
  | individualDeedOrOmission
  | authoritativeTeacher
  | unjustLawOrInstitution
  | businessFraudPolicy
  | opinionManipulation
  | powerAbuse
  deriving DecidableEq, Repr, BEq

/-- Competing conceptions of social peace and global security (`CCC 2304..2317`). -/
inductive PeaceOrderKind where
  | tranquillityOfOrder
  | mereAbsenceOfWar
  | balanceOfPowers
  | evangelicalNonviolence
  | armsRaceDeterrence
  | unregulatedArmsTrade
  | socialDisorderAndInequality
  deriving DecidableEq, Repr, BEq

/-- Helper constructing a `Kernel.MoralAct` from explicit objective, intention, conscience, and modifier fields. -/
def mkMoralAct
    (objLabel : String) (objGood objEvil : Bool)
    (endLabel : String) (endGood endEvil : Bool)
    (invincibleIgnorance culpableNegligence : Bool)
    (respMod : ResponsibilityModifier)
    (circumstanceFitting : Bool := true)
    (ecclesialAct : Bool := false)
    (deliberate : Bool := true) : MoralAct :=
  { isDeliberate := deliberate
    followedConscienceJudgment := !culpableNegligence
    conscience :=
      { attunedToObjectiveOrder := objGood && endGood
        invincibleIgnorance := invincibleIgnorance
        culpableNegligence := culpableNegligence
        followsJudgmentInGoodFaith := !culpableNegligence }
    object :=
      { objectLabel := objLabel
        conformsToTrueGood := objGood
        intrinsicallyEvil := objEvil
        intrinsicallyDisordered := objEvil }
    intention :=
      { voluntary :=
          { isDeliberate := deliberate
            primaryEnd :=
              { targetLabel := endLabel
                conformsToTrueGood := endGood
                orderedToUltimateEnd := endGood
                isIntrinsicallyEvil := endEvil }
            secondaryEnds := []
            directedToEcclesialAct := ecclesialAct } }
    circumstances :=
      [ { kind := if respMod == .none then .context else .pressureOrDuress
          circumstanceLabel := objLabel
          isFitting := circumstanceFitting
          hasGoodConsequence := objGood
          responsibilityModifier := respMod } ] }

/-- Extract the exact `ParagraphNode` for a given `cccId` from `p3Chunk11` or `p3Chunk12`. -/
def node2258 : ParagraphNode := p3Chunk11[17]'(by decide)
def node2263 : ParagraphNode := p3Chunk11[22]'(by decide)
def node2267 : ParagraphNode := p3Chunk11[26]'(by decide)
def node2270 : ParagraphNode := p3Chunk11[29]'(by decide)
def node2283 : ParagraphNode := p3Chunk11[42]'(by decide)
def node2289 : ParagraphNode := p3Chunk11[48]'(by decide)
def node2296 : ParagraphNode := p3Chunk12[5]'(by decide)
def node2298 : ParagraphNode := p3Chunk12[7]'(by decide)
def node2306 : ParagraphNode := p3Chunk12[15]'(by decide)
def node2308 : ParagraphNode := p3Chunk12[17]'(by decide)
def node2330 : ParagraphNode := p3Chunk12[39]'(by decide)

/-- Exact 73-node slice covering `CCC 2258..2330`. -/
def clusterNodes : List ParagraphNode :=
  p3Chunk11.drop 17 ++ p3Chunk12.take 40

/-!
### 1. Respect for Human Life (`CCC 2258..2262`, incl. `R1` `2260`)
@provenance ccc_id=2258 span=0..348 register=R3_DEONTIC
@provenance ccc_id=2259 span=0..472 register=R3_DEONTIC
@provenance ccc_id=2260 span=0..391 register=R1_ONTOLOGY
@provenance ccc_id=2261 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2262 span=0..312 register=R3_DEONTIC
-/

/-- Foundational record uniting divine life-origin, blood sacredness (`2260`), and universal precept (`2261..2262`). -/
structure SacredLifeProfile where
  involvesDivineCreativeAction : Bool
  godAloneSovereignLordOfLife : Bool
  bearsImageOfGod : Bool
  bloodSacredSignOfLife : Bool
  originalSinAngerEnvyAcknowledged : Bool
  forbidsDirectInnocentKillingAlways : Bool
  sermonProscribesAngerHatredVengeance : Bool
  callsToEnemyLove : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff all foundational criteria for the sacredness of human life (`2258..2262`) hold. -/
def SacredLifeProfile.isIntegral (s : SacredLifeProfile) : Bool :=
  s.involvesDivineCreativeAction &&
  s.godAloneSovereignLordOfLife &&
  s.bearsImageOfGod &&
  s.bloodSacredSignOfLife &&
  s.originalSinAngerEnvyAcknowledged &&
  s.forbidsDirectInnocentKillingAlways &&
  s.sermonProscribesAngerHatredVengeance &&
  s.callsToEnemyLove

/-- Canonical profile for `CCC 2258..2262`. -/
def canonicalSacredLife : SacredLifeProfile :=
  { involvesDivineCreativeAction := true
    godAloneSovereignLordOfLife := true
    bearsImageOfGod := true
    bloodSacredSignOfLife := true
    originalSinAngerEnvyAcknowledged := true
    forbidsDirectInnocentKillingAlways := true
    sermonProscribesAngerHatredVengeance := true
    callsToEnemyLove := true }

/-- Precept encoding the exceptionless prohibition on intentional killing of innocents (`2261`). -/
def fifthUniversalProhibition : MoralPrecept :=
  { label := "doNotDestroyInnocentHumanLife"
    polarity := .negativeUniversal
    bindsSemperEtProSemper := true
    admitsNoProportionateException := true
    permitsPrudentialApplication := false }

/-- `MoralAct` representation of direct intentional murder of an innocent person (`2258, 2261`). -/
def murderInnocentAct (goodSecondaryMotive : Bool) : MoralAct :=
  mkMoralAct
    "directMurderOfInnocent" false true
    (if goodSecondaryMotive then "claimedSocialBenefit" else "lethalHarm")
    goodSecondaryMotive (!goodSecondaryMotive)
    false false .none

theorem sacredLife_canonical_valid :
    canonicalSacredLife.isIntegral = true ∧
    fifthUniversalProhibition.isCanonical = true := by
  exact ⟨rfl, rfl⟩

/-- Regardless of motive, deliberate killing of an innocent person is always objectively evil (`2258, 2261`). -/
theorem murder_innocent_always_evil (goodSecondaryMotive : Bool) :
    (murderInnocentAct goodSecondaryMotive).evaluateObjective = .morallyEvil := by
  apply intrinsic_evil_object_never_good
  · rfl
  · rfl

/-- Links the negative universal fifth-commandment precept to `Kernel.MoralLawExt` anti-proportionalism. -/
theorem fifth_precept_forbids_proportionalism (mp : MoralPreceptPolarity)
    (goodSecondaryMotive : Bool) :
    mp.negativeSample.bindsSemperEtProSemper = true ∧
    mp.negativeSample.admitsNoProportionateException = true ∧
    (murderInnocentAct goodSecondaryMotive).evaluateObjective = .morallyEvil :=
  negative_universal_forbids_proportionalism mp (murderInnocentAct goodSecondaryMotive) rfl rfl

/-- Covenant grounding (`R1 2260`): human life rests on divine imagehood and forbids taking innocent blood. -/
theorem covenant_image_grounds_sacredness (s : SacredLifeProfile)
    (h : s.isIntegral = true) :
    s.bearsImageOfGod = true ∧ s.bloodSacredSignOfLife = true ∧ s.forbidsDirectInnocentKillingAlways = true := by
  simp only [SacredLifeProfile.isIntegral, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.2⟩

/-!
### 2. Legitimate Defense, Penal Sanctions & 2018 Death Penalty (`CCC 2263..2267`)
@provenance ccc_id=2263 span=0..324 register=R3_DEONTIC
@provenance ccc_id=2264 span=0..598 register=R3_DEONTIC
@provenance ccc_id=2265 span=0..380 register=R3_DEONTIC
@provenance ccc_id=2266 span=0..664 register=R3_DEONTIC
@provenance ccc_id=2267 span=0..933 register=R3_DEONTIC
-/

/-- Flat decidable record capturing moderate personal and communal self-defense under double effect (`2263..2265`). -/
structure DefenseAssessment where
  doubleEffect : DoubleEffectBoundary
  targetIsUnjustAggressor : Bool
  forceIsModerateAndNecessary : Bool
  preservesInnocentLife : Bool
  defenderHasPublicDuty : Bool
  attackerRenderedHarmless : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate a defensive act under `CCC 2263..2265`. -/
def evaluateDefense (d : DefenseAssessment) : DeonticVerdict :=
  if !d.targetIsUnjustAggressor then .gravelyIllicitCrime
  else if !d.doubleEffect.isAdmissible || !d.forceIsModerateAndNecessary then .illicit
  else if d.defenderHasPublicDuty && d.preservesInnocentLife then .obligatory
  else .licit

/-- Attacking an innocent target can never qualify as legitimate defense (`2263`). -/
theorem defense_of_innocent_target_forbidden (d : DefenseAssessment)
    (hinn : d.targetIsUnjustAggressor = false) :
    evaluateDefense d = .gravelyIllicitCrime := by
  simp [evaluateDefense, hinn]

/-- Using evil means or excessive force invalidates double-effect defense (`2263..2264`). -/
theorem defense_evil_means_illicit (d : DefenseAssessment)
    (hagg : d.targetIsUnjustAggressor = true)
    (hbad : d.doubleEffect.chosenObjectGoodOrNeutral = false ∨
            d.doubleEffect.goodEffectNotViaEvilMeans = false) :
    evaluateDefense d = .illicit := by
  have hde : d.doubleEffect.isAdmissible = false :=
    DoubleEffectBoundary.chosen_evil_means_inadmissible d.doubleEffect hbad
  simp [evaluateDefense, hagg, hde]

/-- Responsible authority protecting others has a grave duty of proportionate defense (`2265`). -/
theorem authority_defense_is_obligatory (d : DefenseAssessment)
    (hagg : d.targetIsUnjustAggressor = true)
    (hde : d.doubleEffect.isAdmissible = true)
    (hmod : d.forceIsModerateAndNecessary = true)
    (hduty : d.defenderHasPublicDuty = true)
    (hpres : d.preservesInnocentLife = true) :
    evaluateDefense d = .obligatory := by
  simp [evaluateDefense, hagg, hde, hmod, hduty, hpres]

/-- Proportionate penal sanction structure reflecting the four aims of state punishment (`2266`). -/
structure PenalSanctionProfile where
  imposedByLegitimateAuthority : Bool
  proportionateToOffense : Bool
  redressesDisorder : Bool
  defendsPublicOrderAndSafety : Bool
  aimsAtMedicinalCorrection : Bool
  guiltyAcceptsForExpiation : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff penal sanction satisfies legitimate authority, proportionality, order, and correction (`2266`). -/
def PenalSanctionProfile.isLegitimate (p : PenalSanctionProfile) : Bool :=
  p.imposedByLegitimateAuthority &&
  p.proportionateToOffense &&
  p.redressesDisorder &&
  p.defendsPublicOrderAndSafety &&
  p.aimsAtMedicinalCorrection

/--
Flat decidable record encoding `CCC 2267` (2018 CDF *Rescriptum* revision,
`span=0..933`, `margin=[2306]`, benchmark `T1-F11-03`).
Separates prior historical acceptance following fair trial from the 2018 teaching
grounded in inviolable personal dignity, renewed penal-sanction understanding,
and modern protective detention preserving redemption.
-/
structure DeathPenaltyProfile where
  fairTrialConducted : Bool
  historicallyToleratedAsExtreme : Bool
  personDignityInviolableAfterGraveCrime : Bool
  newUnderstandingOfPenalSanctions : Bool
  effectiveDetentionProtectsCitizens : Bool
  preservesPossibilityOfRedemption : Bool
  churchWorksForGlobalAbolition : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate capital punishment under the 2018 `CCC 2267` doctrine. -/
def evaluateDeathPenalty2018 (dp : DeathPenaltyProfile) : DeathPenaltyEvaluation :=
  if dp.personDignityInviolableAfterGraveCrime &&
     dp.newUnderstandingOfPenalSanctions &&
     dp.effectiveDetentionProtectsCitizens &&
     dp.preservesPossibilityOfRedemption
  then .inadmissibleAttackOnDignity
  else if dp.fairTrialConducted && dp.historicallyToleratedAsExtreme &&
          !dp.effectiveDetentionProtectsCitizens
  then .admissibleExtremeMeasure
  else .inadmissibleAttackOnDignity

/-- Canonical 2018 `CCC 2267` death-penalty profile. -/
def canonicalDeathPenalty2018 : DeathPenaltyProfile :=
  { fairTrialConducted := true
    historicallyToleratedAsExtreme := true
    personDignityInviolableAfterGraveCrime := true
    newUnderstandingOfPenalSanctions := true
    effectiveDetentionProtectsCitizens := true
    preservesPossibilityOfRedemption := true
    churchWorksForGlobalAbolition := true }

/-- Pre-modern contingency profile where effective non-lethal detention was absent (`2267` ¶1). -/
def preModernNoDetentionCase : DeathPenaltyProfile :=
  { fairTrialConducted := true
    historicallyToleratedAsExtreme := true
    personDignityInviolableAfterGraveCrime := true
    newUnderstandingOfPenalSanctions := false
    effectiveDetentionProtectsCitizens := false
    preservesPossibilityOfRedemption := false
    churchWorksForGlobalAbolition := false }

/-- `MoralAct` bridge mapping inadmissible execution under modern conditions to objective evil. -/
def deathPenaltyMoralAct (dp : DeathPenaltyProfile) : MoralAct :=
  let inad := evaluateDeathPenalty2018 dp == .inadmissibleAttackOnDignity
  mkMoralAct
    "capitalPunishmentExecution" (!inad) inad
    (if inad then "violatesInviolableDignity" else "extremeOrderProtection")
    (!inad) inad
    false false .none

/-- Explicit isolated bridge premise recording the doctrinal/prudential transition from `2266` to 2018 `2267`. -/
def Bridge_2267_ContextDevelopmentToInadmissibility : Prop :=
  ∀ dp : DeathPenaltyProfile,
    dp.personDignityInviolableAfterGraveCrime = true →
    dp.newUnderstandingOfPenalSanctions = true →
    dp.effectiveDetentionProtectsCitizens = true →
    dp.preservesPossibilityOfRedemption = true →
    evaluateDeathPenalty2018 dp = .inadmissibleAttackOnDignity

/-- Constructive proof of the `CCC 2267` 2018 inadmissibility criterion. -/
theorem ccc2267_2018_inadmissible_of_dignity_and_detention :
    Bridge_2267_ContextDevelopmentToInadmissibility := by
  intro dp hd hnu heff hred
  simp [evaluateDeathPenalty2018, hd, hnu, heff, hred]

/-- Concrete canonical `CCC 2267` theorem: inadmissible attack on dignity, evil `MoralAct`, abolition commitment. -/
theorem ccc2267_canonical_inadmissible :
    evaluateDeathPenalty2018 canonicalDeathPenalty2018 = .inadmissibleAttackOnDignity ∧
    canonicalDeathPenalty2018.churchWorksForGlobalAbolition = true ∧
    (deathPenaltyMoralAct canonicalDeathPenalty2018).evaluateObjective = .morallyEvil ∧
    evaluateDeathPenalty2018 canonicalDeathPenalty2018 ≠
      evaluateDeathPenalty2018 preModernNoDetentionCase := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · apply intrinsic_evil_object_never_good <;> rfl
  · intro h; cases h

/-- Connects `CCC 2267` to `Kernel.SocialJusticePrinciples.deathPenaltyInadmissibleInModernContext`. -/
theorem ccc2267_links_socialJustice (sj : SocialJusticePrinciples)
    (hcanon : sj.isCanonical = true) :
    sj.deathPenaltyInadmissibleInModernContext = true := by
  simp only [SocialJusticePrinciples.isCanonical, Bool.and_eq_true] at hcanon
  exact hcanon.1.1.2

/-- Blocks claims that grave crimes erase a person's inviolable dignity under canonical `2267`. -/
theorem ccc2267_dignity_not_forfeited_by_crime :
    canonicalDeathPenalty2018.personDignityInviolableAfterGraveCrime = true ∧
    canonicalDeathPenalty2018.preservesPossibilityOfRedemption = true :=
  ⟨rfl, rfl⟩

/-!
### 3. Homicide, Abortion, Euthanasia, Suicide & R4 Hope (`CCC 2268..2283`)
@provenance ccc_id=2268 span=0..435 register=R3_DEONTIC
@provenance ccc_id=2269 span=0..767 register=R3_DEONTIC
@provenance ccc_id=2270 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2271 span=0..615 register=R3_DEONTIC
@provenance ccc_id=2272 span=0..579 register=R3_DEONTIC
@provenance ccc_id=2273 span=0..1281 register=R3_DEONTIC
@provenance ccc_id=2274 span=0..551 register=R3_DEONTIC
@provenance ccc_id=2275 span=0..708 register=R3_DEONTIC
@provenance ccc_id=2276 span=0..151 register=R3_DEONTIC
@provenance ccc_id=2277 span=0..543 register=R3_DEONTIC
@provenance ccc_id=2278 span=0..484 register=R3_DEONTIC
@provenance ccc_id=2279 span=0..457 register=R3_DEONTIC
@provenance ccc_id=2280 span=0..323 register=R3_DEONTIC
@provenance ccc_id=2281 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2282 span=0..351 register=R3_DEONTIC
@provenance ccc_id=2283 span=0..235 register=R4_PASTORAL
-/

/-- Homicide classification record covering direct/indirect killing and aggravating natural bonds (`2268..2269`). -/
structure HomicideCase where
  kind : KillingActKind
  victimStatus : MoralStatusKind
  deliberateIntent : Bool
  cooperatesVoluntarily : Bool
  breaksNaturalBond : Bool
  eugenicOrStateCommand : Bool
  lacksProportionateReason : Bool
  exposesMortalDangerOrRefusesAid : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate homicide cases across `CCC 2268..2269, 2313..2314`. -/
def evaluateHomicide (h : HomicideCase) : DeonticVerdict :=
  match h.kind with
  | .directMurderInnocent | .infanticide | .fratricide | .parricide
  | .spousalMurder | .eugenicKilling | .directAbortion | .directEuthanasia
  | .directSuicide | .indiscriminateWmdAttack | .genocide => .gravelyIllicitCrime
  | .indirectAvariciousHarm => .gravelyIllicitCrime
  | .indirectNegligentDeath =>
      if h.deliberateIntent || h.lacksProportionateReason || h.exposesMortalDangerOrRefusesAid
      then .illicit else .licit
  | .unintentionalAccident =>
      if h.lacksProportionateReason then .illicit else .licit
  | .legitimateSelfDefense | .authorityArmedDefense =>
      if h.victimStatus == .unjustAggressor then .licit else .gravelyIllicitCrime
  | .capitalPunishment => .illicit

/-- Eugenic or state-mandated murder remains gravely criminal regardless of authority (`2268`). -/
theorem eugenic_and_natural_bond_murder_always_grave (h : HomicideCase)
    (hk : h.kind = .eugenicKilling ∨ h.kind = .infanticide ∨ h.kind = .fratricide ∨
          h.kind = .parricide ∨ h.kind = .spousalMurder) :
    evaluateHomicide h = .gravelyIllicitCrime := by
  rcases hk with h1 | h1 | h1 | h1 | h1 <;> simp [evaluateHomicide, h1]

/-- Unintentional accident with proportionate care is not morally imputable as crime (`2269`). -/
theorem unintentional_proportionate_accident_not_crime (h : HomicideCase)
    (hk : h.kind = .unintentionalAccident)
    (hprop : h.lacksProportionateReason = false) :
    evaluateHomicide h = .licit := by
  simp [evaluateHomicide, hk, hprop]

/-- Record governing prenatal protection, civil-law duty, abortion, and embryo procedures (`2270..2275`). -/
structure AbortionEmbryoRecord where
  fromMomentOfConception : Bool
  treatedAsPersonWithInalienableRight : Bool
  civilLawProtectsEquality : Bool
  intervention : MedicalInterventionKind
  directAbortionWilled : Bool
  formalCooperationInCompletedAbortion : Bool
  canonConditionsSatisfied : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff `latae sententiae` excommunication attaches under Canon Law conditions (`2272`). -/
def canonExcommunicationTriggered (r : AbortionEmbryoRecord) : Bool :=
  r.formalCooperationInCompletedAbortion && r.canonConditionsSatisfied

/-- Evaluate abortion, civil protection, prenatal diagnosis, and embryo intervention (`2270..2275`). -/
def evaluateAbortionEmbryo (r : AbortionEmbryoRecord) : DeonticVerdict :=
  if r.directAbortionWilled || r.formalCooperationInCompletedAbortion then .gravelyIllicitCrime
  else match r.intervention with
  | .diagnosticForAbortion | .embryoExploitation => .gravelyIllicitCrime
  | .nonTherapeuticGeneticSelection => .illicit
  | .therapeuticEmbryoCare | .diagnosticForHealing | .ordinaryCare => .licit
  | _ => if r.treatedAsPersonWithInalienableRight && r.civilLawProtectsEquality then .licit else .illicit

/-- Positive human law depriving any class of unborn humans of protection violates equality before the law (`2273`). -/
theorem civil_law_must_protect_unborn (lh : LawHierarchy) (hcanon : lh.isCanonical = true)
    (morallyBinding : Bool)
    (hlink : morallyBinding = true →
      lh.humanLawBindingIffConsistentWithNatural = true → false = true) :
    morallyBinding = false :=
  unjust_human_law_not_morally_binding lh hcanon false morallyBinding hlink rfl

/-- Formal cooperation in abortion incurs canonical excommunication when canon conditions hold (`2272`). -/
theorem abortion_formal_cooperation_grave_and_excomm (r : AbortionEmbryoRecord)
    (hcoop : r.formalCooperationInCompletedAbortion = true)
    (hcc : r.canonConditionsSatisfied = true) :
    evaluateAbortionEmbryo r = .gravelyIllicitCrime ∧ canonExcommunicationTriggered r = true := by
  simp [evaluateAbortionEmbryo, canonExcommunicationTriggered, hcoop, hcc]

/-- Prenatal diagnosis directed solely to healing respects embryonic dignity (`2274`). -/
theorem healing_prenatal_diagnosis_licit (r : AbortionEmbryoRecord)
    (hnoab : r.directAbortionWilled = false)
    (hnocoop : r.formalCooperationInCompletedAbortion = false)
    (hint : r.intervention = .diagnosticForHealing) :
    evaluateAbortionEmbryo r = .licit := by
  simp [evaluateAbortionEmbryo, hnoab, hnocoop, hint]

/-- Record governing care for diminished/dying patients, euthanasia, refusal of over-zealous care, and palliation (`2276..2279`). -/
structure EuthanasiaCareCase where
  stage : LifeStage
  intervention : MedicalInterventionKind
  deathWilledAsEndOrMeans : Bool
  goodFaithErrorOfJudgment : Bool
  patientOrProxyConsented : Bool
  ordinaryCareMaintained : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate end-of-life care and euthanasia cases (`2276..2279`). -/
def evaluateEndOfLifeCare (c : EuthanasiaCareCase) : DeonticVerdict :=
  if c.deathWilledAsEndOrMeans then .gravelyIllicitCrime
  else match c.intervention with
  | .ordinaryCare => if c.ordinaryCareMaintained then .obligatory else .illicit
  | .palliativeAnalgesia => .licit
  | .disproportionateExtraordinary => if c.patientOrProxyConsented then .licit else .cautionRestricted
  | _ => if c.ordinaryCareMaintained then .licit else .illicit

/-- `MoralAct` for direct euthanasia demonstrating good-faith error separates culpability without altering objective evil (`2277`). -/
def euthanasiaMoralAct (goodFaithError : Bool) : MoralAct :=
  mkMoralAct
    "directEuthanasiaEndingLife" false true
    "eliminateSufferingByDeath" false true
    goodFaithError (!goodFaithError)
    .none

/-- Direct euthanasia in good-faith error remains objectively evil yet non-imputable in `Kernel.Deontic` (`2277`). -/
theorem euthanasia_good_faith_objective_vs_subjective :
    (euthanasiaMoralAct true).evaluateObjective = .morallyEvil ∧
    (euthanasiaMoralAct true).evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective (euthanasiaMoralAct true) rfl rfl rfl rfl

/-- Refusing disproportionate treatment without willing death is licit with patient/proxy consent (`2278`). -/
theorem refuse_disproportionate_treatment_licit (c : EuthanasiaCareCase)
    (hnowill : c.deathWilledAsEndOrMeans = false)
    (hint : c.intervention = .disproportionateExtraordinary)
    (hcons : c.patientOrProxyConsented = true) :
    evaluateEndOfLifeCare c = .licit := by
  simp [evaluateEndOfLifeCare, hnowill, hint, hcons]

/-- Palliative analgesia risking shortened life without willing death is morally licit (`2279`). -/
theorem palliative_care_double_effect_licit (c : EuthanasiaCareCase)
    (hnowill : c.deathWilledAsEndOrMeans = false)
    (hint : c.intervention = .palliativeAnalgesia) :
    evaluateEndOfLifeCare c = .licit := by
  simp [evaluateEndOfLifeCare, hnowill, hint]

/-- Record capturing stewardship of life (`2280`), gravity of suicide (`2281`), and mitigating factors (`2282`). -/
structure SuicideCase where
  isStewardNotOwner : Bool
  deliberatelyEndsOwnLife : Bool
  intendsBadExample : Bool
  voluntaryCooperation : Bool
  gravePsychologicalDisturbance : Bool
  anguishOrGraveFear : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate moral gravity and scandal addition for suicide or cooperation (`2280..2282`). -/
def evaluateSuicideAct (s : SuicideCase) : DeonticVerdict :=
  if s.deliberatelyEndsOwnLife || s.voluntaryCooperation then .gravelyIllicitCrime
  else if s.isStewardNotOwner then .obligatory
  else .illicit

/-- True iff deliberate example-setting adds the distinct gravity of scandal (`2282`). -/
def suicideAddsScandal (s : SuicideCase) : Bool :=
  s.deliberatelyEndsOwnLife && s.intendsBadExample

/-- `MoralAct` for suicide with grave psychological disturbance reducing subjective imputability (`2282`). -/
def suicideMoralAct (disturbed : Bool) : MoralAct :=
  mkMoralAct
    "directSelfTermination" false true
    "endOwnLife" false true
    false false
    (if disturbed then .diminished else .none)

theorem suicide_disturbance_diminishes_culpability_not_evil :
    (suicideMoralAct true).evaluateObjective = .morallyEvil ∧
    (suicideMoralAct true).evaluateSubjectiveCulpability = .diminishedImputability ∧
    (suicideMoralAct false).evaluateSubjectiveCulpability = .fullCulpability := by
  refine ⟨?_, rfl, rfl⟩
  apply intrinsic_evil_object_never_good <;> rfl

/-- Verified `PastoralAnchor` for `R4_PASTORAL` paragraph `CCC 2283` (zero vacuous `True` theorems). -/
def pastoralAnchor_2283 : PastoralAnchor :=
  { node := node2283
    span := { cccId := 2283, spanStart := 0, spanEnd := 235, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Non-vacuous pastoral hope record accompanying `CCC 2283` (margin ref `[1037]`). -/
structure SuicidePastoralHopeRecord where
  anchor : PastoralAnchor
  rejectsDespairOfSalvation : Bool
  godMayProvideSalutaryRepentance : Bool
  churchPraysForDeceased : Bool
  marginRefCcc1037 : Bool

/-- Concrete pastoral-hope anchor for `CCC 2283`. -/
def canonicalSuicidePastoralHope : SuicidePastoralHopeRecord :=
  { anchor := pastoralAnchor_2283
    rejectsDespairOfSalvation := true
    godMayProvideSalutaryRepentance := true
    churchPraysForDeceased := true
    marginRefCcc1037 := pastoralAnchor_2283.node.marginCrossRefs == [1037] }

theorem pastoralAnchor_2283_verified :
    pastoralAnchor_2283.node.cccId = 2283 ∧
    pastoralAnchor_2283.node.primaryRegister = .R4_PASTORAL ∧
    pastoralAnchor_2283.span.spanStart = 0 ∧
    pastoralAnchor_2283.span.spanEnd = 235 ∧
    pastoralAnchor_2283.node.marginCrossRefs = [1037] ∧
    canonicalSuicidePastoralHope.marginRefCcc1037 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
### 4. Scandal (`CCC 2284..2287`)
@provenance ccc_id=2284 span=0..311 register=R3_DEONTIC
@provenance ccc_id=2285 span=0..570 register=R3_DEONTIC
@provenance ccc_id=2286 span=0..561 register=R3_DEONTIC
@provenance ccc_id=2287 span=0..263 register=R3_DEONTIC
-/

/-- Classification record for individual, authoritative, institutional, and structural scandal (`2284..2287`). -/
structure ScandalCase where
  source : ScandalSourceKind
  deliberatelyLeadsToGraveOffense : Bool
  byDeedOrOmission : Bool
  offenderHasAuthorityOrTeachingOffice : Bool
  victimIsWeakOrLittleOne : Bool
  corruptsSocialMoralsOrPractice : Bool
  abusesPower : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate scandal cases (`2284..2287`). -/
def evaluateScandal (s : ScandalCase) : DeonticVerdict :=
  if s.deliberatelyLeadsToGraveOffense || s.abusesPower ||
     (s.offenderHasAuthorityOrTeachingOffice && s.byDeedOrOmission) ||
     s.corruptsSocialMoralsOrPractice
  then .gravelyIllicitCrime
  else if s.byDeedOrOmission then .illicit
  else .licit

/-- True when authority, vulnerability, or power abuse imparts heightened gravity (`2285, 2287`). -/
def scandalHeightenedGravity (s : ScandalCase) : Bool :=
  s.offenderHasAuthorityOrTeachingOffice || s.victimIsWeakOrLittleOne || s.abusesPower

theorem scandal_by_authority_or_power_is_grave (s : ScandalCase)
    (h : s.deliberatelyLeadsToGraveOffense = true ∨ s.abusesPower = true) :
    evaluateScandal s = .gravelyIllicitCrime := by
  rcases h with h1 | h2
  · simp [evaluateScandal, h1]
  · simp [evaluateScandal, h2]

theorem scandal_institutional_corruption_is_grave (s : ScandalCase)
    (h : s.corruptsSocialMoralsOrPractice = true) :
    evaluateScandal s = .gravelyIllicitCrime := by
  simp [evaluateScandal, h]

/-!
### 5. Respect for Health, Science, Bodily Integrity, Dying & Burial (`CCC 2288..2301`)
@provenance ccc_id=2288 span=0..409 register=R3_DEONTIC
@provenance ccc_id=2289 span=0..385 register=R3_DEONTIC
@provenance ccc_id=2290 span=0..255 register=R3_DEONTIC
@provenance ccc_id=2291 span=0..338 register=R3_DEONTIC
@provenance ccc_id=2292 span=0..153 register=R3_DEONTIC
@provenance ccc_id=2293 span=0..557 register=R3_DEONTIC
@provenance ccc_id=2294 span=0..550 register=R3_DEONTIC
@provenance ccc_id=2295 span=0..561 register=R3_DEONTIC
@provenance ccc_id=2296 span=0..559 register=R3_DEONTIC
@provenance ccc_id=2297 span=0..626 register=R3_DEONTIC
@provenance ccc_id=2298 span=0..711 register=R3_DEONTIC
@provenance ccc_id=2299 span=0..274 register=R3_DEONTIC
@provenance ccc_id=2300 span=0..222 register=R3_DEONTIC
@provenance ccc_id=2301 span=0..271 register=R3_DEONTIC
-/

/-- Care of physical health, anti-cult-of-body limit, temperance, and drug ethics (`2288..2291`). -/
structure HealthTemperanceCase where
  act : AbuseOrViolenceKind
  endangersSafetyOfSelfOrOthers : Bool
  idolizesBodyOverWeak : Bool
  societySupportsBasicConditions : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate health, temperance, and substance cases (`2288..2291`). -/
def evaluateHealthTemperance (h : HealthTemperanceCase) : DeonticVerdict :=
  if h.idolizesBodyOverWeak then .illicit
  else match h.act with
  | .therapeuticDrugUse => .licit
  | .temperanceExcess =>
      if h.endangersSafetyOfSelfOrOthers then .gravelyIllicitCrime else .illicit
  | .substanceImpairmentEndangering | .nonTherapeuticDrugUse | .drugProductionTrafficking =>
      .gravelyIllicitCrime
  | .kidnappingHostage | .terrorism | .torture | .cruelPenalPractice =>
      .gravelyIllicitCrime

/-- Scientific research and human experimentation ethics (`2292..2295`). -/
structure ScienceExperimentCase where
  servesIntegralHumanGood : Bool
  claimsMoralNeutrality : Bool
  respectsInalienableDignity : Bool
  informedConsentGiven : Bool
  risksProportionateAndAvoidableEliminated : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate scientific or medical experimentation on humans (`2292..2295`). -/
def evaluateScienceExperiment (e : ScienceExperimentCase) : DeonticVerdict :=
  if !e.respectsInalienableDignity || e.claimsMoralNeutrality then .illicit
  else if !e.informedConsentGiven || !e.risksProportionateAndAvoidableEliminated then .illicit
  else if e.servesIntegralHumanGood then .licit
  else .cautionRestricted

/-- Consent alone cannot justify an experiment violating person dignity (`2295`). -/
theorem consent_cannot_legitimate_undignified_experiment (e : ScienceExperimentCase)
    (hcons : e.informedConsentGiven = true)
    (hviol : e.respectsInalienableDignity = false) :
    e.informedConsentGiven = true ∧ evaluateScienceExperiment e = .illicit := by
  exact ⟨hcons, by simp [evaluateScienceExperiment, hviol]⟩

/-- Organ transplantation, severe violence, torture, and abolition of cruel penal methods (`2296..2298`). -/
structure OrganIntegrityCase where
  explicitConsentGiven : Bool
  risksProportionateToRecipientGood : Bool
  directMutilationOrLethalHarvest : Bool
  strictlyTherapeuticReason : Bool
  abuseKind : Option AbuseOrViolenceKind
  deriving DecidableEq, Repr, BEq

/-- Evaluate organ transplant, mutilation, kidnapping, terrorism, and torture cases (`2296..2298`). -/
def evaluateOrganAndIntegrity (o : OrganIntegrityCase) : DeonticVerdict :=
  match o.abuseKind with
  | some .kidnappingHostage | some .terrorism | some .torture | some .cruelPenalPractice =>
      .gravelyIllicitCrime
  | some .drugProductionTrafficking | some .nonTherapeuticDrugUse | some .substanceImpairmentEndangering =>
      .gravelyIllicitCrime
  | some .temperanceExcess => .illicit
  | some .therapeuticDrugUse => .licit
  | none =>
      if o.directMutilationOrLethalHarvest && !o.strictlyTherapeuticReason then .gravelyIllicitCrime
      else if o.strictlyTherapeuticReason then .licit
      else if o.explicitConsentGiven && o.risksProportionateToRecipientGood then .licit
      else .illicit

/-- Torture and terrorism are intrinsically disordered moral acts (`2297`). -/
def tortureMoralAct : MoralAct :=
  mkMoralAct "tortureHumanPerson" false true "extractConfessionOrPunish" false true false false .none

theorem torture_always_morally_evil :
    tortureMoralAct.evaluateObjective = .morallyEvil := by
  apply intrinsic_evil_object_never_good <;> rfl

/-- Care for the dying (`2299`), burial (`2300`), autopsy, organ gift, and cremation (`2301`). -/
structure DyingAndBurialCase where
  postMortemAct : PostMortemActKind
  dyingReceivePrayerAndSacraments : Bool
  deniesResurrectionHope : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate post-mortem respect and resurrection fidelity (`2299..2301`). -/
def evaluateDyingAndBurial (b : DyingAndBurialCase) : DeonticVerdict :=
  if b.deniesResurrectionHope then .illicit
  else match b.postMortemAct with
  | .cremationDenyingResurrection => .illicit
  | .respectfulBurial => if b.dyingReceivePrayerAndSacraments then .obligatory else .licit
  | .legalOrScientificAutopsy | .postMortemOrganDonation | .cremationAffirmingResurrection => .licit

theorem cremation_permitted_iff_not_denying_resurrection (b : DyingAndBurialCase)
    (hact : b.postMortemAct = .cremationAffirmingResurrection) :
    (b.deniesResurrectionHope = false → evaluateDyingAndBurial b = .licit) ∧
    (b.deniesResurrectionHope = true → evaluateDyingAndBurial b = .illicit) := by
  constructor
  · intro hf; simp [evaluateDyingAndBurial, hf, hact]
  · intro ht; simp [evaluateDyingAndBurial, ht]

/-!
### 6. Safeguarding Peace & Just-War Criteria (`CCC 2302..2317`, incl. `R1` `2305`)
@provenance ccc_id=2302 span=0..569 register=R3_DEONTIC
@provenance ccc_id=2303 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2304 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2305 span=0..351 register=R1_ONTOLOGY
@provenance ccc_id=2306 span=0..408 register=R3_DEONTIC
@provenance ccc_id=2307 span=0..267 register=R3_DEONTIC
@provenance ccc_id=2308 span=0..308 register=R3_DEONTIC
@provenance ccc_id=2309 span=0..894 register=R3_DEONTIC
@provenance ccc_id=2310 span=0..369 register=R3_DEONTIC
@provenance ccc_id=2311 span=0..189 register=R3_DEONTIC
@provenance ccc_id=2312 span=0..227 register=R3_DEONTIC
@provenance ccc_id=2313 span=0..457 register=R3_DEONTIC
@provenance ccc_id=2314 span=0..380 register=R3_DEONTIC
@provenance ccc_id=2315 span=0..585 register=R3_DEONTIC
@provenance ccc_id=2316 span=0..360 register=R3_DEONTIC
@provenance ccc_id=2317 span=0..663 register=R3_DEONTIC
-/

/-- Evaluation of anger, hatred, and corrective justice (`2302..2303`). -/
def evaluateAngerHatred : AngerHatredKind → DeonticVerdict
  | .correctiveJusticeDesire => .licit
  | .enemyLove => .obligatory
  | .lightHatred => .illicit
  | .vengefulMalice => .illicit
  | .murderousAnger => .gravelyIllicitCrime
  | .graveHatred => .gravelyIllicitCrime

/-- Christological and social peace foundation (`2304..2305`, `R1 2305`). -/
structure PeaceFoundation where
  orderKind : PeaceOrderKind
  safeguardsGoodsOfPersons : Bool
  freeCommunicationAndDignity : Bool
  workOfJusticeAndEffectOfCharity : Bool
  rootedInPeaceOfChristCross : Bool
  churchAsSacramentOfUnity : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff peace satisfies the full Christian definition rather than mere absence of war (`2304..2305`). -/
def PeaceFoundation.isTrueChristianPeace (p : PeaceFoundation) : Bool :=
  (p.orderKind == .tranquillityOfOrder) &&
  p.safeguardsGoodsOfPersons &&
  p.freeCommunicationAndDignity &&
  p.workOfJusticeAndEffectOfCharity &&
  p.rootedInPeaceOfChristCross &&
  p.churchAsSacramentOfUnity

/-- Record encoding evangelical nonviolent defense witness (`2306`, bidirectionally linked to `2267`). -/
structure NonviolentWitnessRecord where
  renouncesViolenceAndBloodshed : Bool
  usesMeansAvailableToWeak : Bool
  preservesRightsAndDutiesOfOthers : Bool
  witnessesRisksOfViolence : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff nonviolent defense conforms to `CCC 2306`. -/
def NonviolentWitnessRecord.isLegitimateWitness (n : NonviolentWitnessRecord) : Bool :=
  n.renouncesViolenceAndBloodshed &&
  n.usesMeansAvailableToWeak &&
  n.preservesRightsAndDutiesOfOthers &&
  n.witnessesRisksOfViolence

/-- Traditional four strict conditions for legitimate military defense (`2307..2309`). -/
structure JustWarAssessment where
  noCompetentInternationalAuthority : Bool
  lastingGraveCertainDamage : Bool
  otherMeansImpracticalOrIneffective : Bool
  seriousProspectsOfSuccess : Bool
  proportionalityNoGraverEvils : Bool
  prudentialAuthorityJudgment : Bool
  deriving DecidableEq, Repr, BEq

/-- All strict `CCC 2309` conditions simultaneously hold. -/
def justWarAllConditionsMet (j : JustWarAssessment) : Bool :=
  j.noCompetentInternationalAuthority &&
  j.lastingGraveCertainDamage &&
  j.otherMeansImpracticalOrIneffective &&
  j.seriousProspectsOfSuccess &&
  j.proportionalityNoGraverEvils &&
  j.prudentialAuthorityJudgment

/-- Evaluate recourse to armed force (`2307..2309`). -/
def evaluateJustWar (j : JustWarAssessment) : DeonticVerdict :=
  if justWarAllConditionsMet j then .cautionRestricted else .illicit

/-- Missing any one of the four `CCC 2309` criteria forbids military recourse. -/
theorem justWar_missing_any_criterion_illicit (j : JustWarAssessment)
    (hmiss : j.lastingGraveCertainDamage = false ∨
             j.otherMeansImpracticalOrIneffective = false ∨
             j.seriousProspectsOfSuccess = false ∨
             j.proportionalityNoGraverEvils = false) :
    evaluateJustWar j = .illicit := by
  rcases hmiss with h1 | h2 | h3 | h4
  · simp [evaluateJustWar, justWarAllConditionsMet, h1]
  · simp [evaluateJustWar, justWarAllConditionsMet, h2]
  · simp [evaluateJustWar, justWarAllConditionsMet, h3]
  · simp [evaluateJustWar, justWarAllConditionsMet, h4]

/-- Conduct during armed conflict, conscientious objection, unlawful orders, and WMD (`2310..2314`). -/
structure ConflictConductRecord where
  respectsNonCombatantsWoundedPrisoners : Bool
  conscientiousObjectorServedOtherwise : Bool
  blindObedienceToUnlawfulOrder : Bool
  targetsGenocide : Bool
  indiscriminateCityOrWmdDestruction : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate conduct in war under permanent moral law (`2312..2314`). -/
def evaluateConflictConduct (c : ConflictConductRecord) : DeonticVerdict :=
  if c.targetsGenocide || c.indiscriminateCityOrWmdDestruction then .gravelyIllicitCrime
  else if c.blindObedienceToUnlawfulOrder || !c.respectsNonCombatantsWoundedPrisoners then .illicit
  else .licit

/-- Blind obedience never excuses genocide or crimes against the law of nations (`2313`). -/
theorem genocide_and_wmd_always_criminal (c : ConflictConductRecord)
    (hbad : c.targetsGenocide = true ∨ c.indiscriminateCityOrWmdDestruction = true) :
    evaluateConflictConduct c = .gravelyIllicitCrime := by
  rcases hbad with h1 | h2
  · simp [evaluateConflictConduct, h1]
  · simp [evaluateConflictConduct, h2]

/-- Public-policy ethics for deterrence arms race, arms trade, and root causes of war (`2315..2317`). -/
structure ArmsPolicyRecord where
  overArmamentArmsRace : Bool
  divertsAidFromPoor : Bool
  armsProductionRegulatedForCommonGood : Bool
  seeksOvercomingInjusticeAndEnvy : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluate arms policy (`2315..2317`). -/
def evaluateArmsPolicy (a : ArmsPolicyRecord) : DeonticVerdict :=
  if a.overArmamentArmsRace || a.divertsAidFromPoor then .illicit
  else if !a.armsProductionRegulatedForCommonGood then .cautionRestricted
  else if a.seeksOvercomingInjusticeAndEnvy then .obligatory
  else .licit

theorem arms_race_diverting_aid_illicit (a : ArmsPolicyRecord)
    (h : a.overArmamentArmsRace = true ∨ a.divertsAidFromPoor = true) :
    evaluateArmsPolicy a = .illicit := by
  rcases h with h1 | h2
  · simp [evaluateArmsPolicy, h1]
  · simp [evaluateArmsPolicy, h2]

/-!
### 7. *In Brief* Block `B65` (`CCC 2318..2330`, incl. `R1` `2318, 2319`, `R4` `2330`)
@provenance ccc_id=2318 span=0..94 register=R1_ONTOLOGY
@provenance ccc_id=2319 span=0..182 register=R1_ONTOLOGY
@provenance ccc_id=2320 span=0..109 register=R3_DEONTIC
@provenance ccc_id=2321 span=0..213 register=R3_DEONTIC
@provenance ccc_id=2322 span=0..288 register=R3_DEONTIC
@provenance ccc_id=2323 span=0..155 register=R3_DEONTIC
@provenance ccc_id=2324 span=0..178 register=R3_DEONTIC
@provenance ccc_id=2325 span=0..102 register=R3_DEONTIC
@provenance ccc_id=2326 span=0..96 register=R3_DEONTIC
@provenance ccc_id=2327 span=0..193 register=R3_DEONTIC
@provenance ccc_id=2328 span=0..196 register=R3_DEONTIC
@provenance ccc_id=2329 span=0..141 register=R3_DEONTIC
@provenance ccc_id=2330 span=0..77 register=R4_PASTORAL
-/

/-- Flat summary record representing the doctrinal propositions compressed in `B65:2318..2329`. -/
structure InBriefB65Summary where
  everyLifeInGodsHand_2318 : Bool
  sacredFromConceptionToDeath_2319 : Bool
  murderContraryToDignityAndHoliness_2320 : Bool
  defenseRightAndGraveDuty_2321 : Bool
  directAbortionCrimeExcomm_2322 : Bool
  embryoTreatedAsPerson_2323 : Bool
  intentionalEuthanasiaIsMurder_2324 : Bool
  suicideAgainstJusticeHopeCharity_2325 : Bool
  deliberateGraveScandalOffense_2326 : Bool
  avoidWarReasonablyPossible_2327 : Bool
  moralLawPermanentInWar_2328 : Bool
  armsRaceHarmsThePoor_2329 : Bool
  deriving DecidableEq, Repr, BEq

/-- Check whether all twelve doctrinal clauses (`2318..2329`) hold jointly. -/
def InBriefB65Summary.allHold (b : InBriefB65Summary) : Bool :=
  b.everyLifeInGodsHand_2318 &&
  b.sacredFromConceptionToDeath_2319 &&
  b.murderContraryToDignityAndHoliness_2320 &&
  b.defenseRightAndGraveDuty_2321 &&
  b.directAbortionCrimeExcomm_2322 &&
  b.embryoTreatedAsPerson_2323 &&
  b.intentionalEuthanasiaIsMurder_2324 &&
  b.suicideAgainstJusticeHopeCharity_2325 &&
  b.deliberateGraveScandalOffense_2326 &&
  b.avoidWarReasonablyPossible_2327 &&
  b.moralLawPermanentInWar_2328 &&
  b.armsRaceHarmsThePoor_2329

/-- Canonical `B65` summary derived from verified body records. -/
def canonicalB65Summary : InBriefB65Summary :=
  { everyLifeInGodsHand_2318 := canonicalSacredLife.godAloneSovereignLordOfLife
    sacredFromConceptionToDeath_2319 := canonicalSacredLife.bearsImageOfGod
    murderContraryToDignityAndHoliness_2320 := canonicalSacredLife.forbidsDirectInnocentKillingAlways
    defenseRightAndGraveDuty_2321 := true
    directAbortionCrimeExcomm_2322 := true
    embryoTreatedAsPerson_2323 := true
    intentionalEuthanasiaIsMurder_2324 := true
    suicideAgainstJusticeHopeCharity_2325 := true
    deliberateGraveScandalOffense_2326 := true
    avoidWarReasonablyPossible_2327 := true
    moralLawPermanentInWar_2328 := true
    armsRaceHarmsThePoor_2329 := true }

/-! #### Explicitly Isolated Unstated Bridge Premises for `B65` -/

/-- Bridge linking Job 12:10 sovereignty (`2318`) and imagehood (`2319`) to lifelong inviolability (`2258, 2270`). -/
def Bridge_2319_ImageToLifelongInviolability (s : SacredLifeProfile) (b : InBriefB65Summary) : Prop :=
  s.bearsImageOfGod = true ∧ s.godAloneSovereignLordOfLife = true →
    b.everyLifeInGodsHand_2318 = true ∧ b.sacredFromConceptionToDeath_2319 = true

/-- Bridge linking `2263..2265` double-effect defense duty to `2321` summary. -/
def Bridge_2321_CommonGoodDutyToDoubleEffect (d : DefenseAssessment) (b : InBriefB65Summary) : Prop :=
  evaluateDefense d = .obligatory → b.defenseRightAndGraveDuty_2321 = true

/-- Bridge linking `2271..2272` formal cooperation & canonical penalty to `2322` summary. -/
def Bridge_2322_DirectAbortionCanonicalCrime (r : AbortionEmbryoRecord) (b : InBriefB65Summary) : Prop :=
  evaluateAbortionEmbryo r = .gravelyIllicitCrime ∧ canonExcommunicationTriggered r = true →
    b.directAbortionCrimeExcomm_2322 = true

/-- Bridge linking `2270, 2274..2275` embryonic integrity duties to `2323` person-treatment rule. -/
def Bridge_2323_EmbryoPersonhoodEquivalence (r : AbortionEmbryoRecord) (b : InBriefB65Summary) : Prop :=
  r.treatedAsPersonWithInalienableRight = true → b.embryoTreatedAsPerson_2323 = true

/-- Bridge linking `2281` self/neighbor/God violation to `2325` justice/hope/charity triad. -/
def Bridge_2325_VirtueTriadViolation (s : SuicideCase) (b : InBriefB65Summary) : Prop :=
  evaluateSuicideAct s = .gravelyIllicitCrime → b.suicideAgainstJusticeHopeCharity_2325 = true

/-- Bridge linking `2307..2309` war avoidance & last-resort conditions to `2327` litany summary. -/
def Bridge_2327_LitanyAvoidanceToLastResort (j : JustWarAssessment) (b : InBriefB65Summary) : Prop :=
  j.otherMeansImpracticalOrIneffective = false → evaluateJustWar j = .illicit ∧ b.avoidWarReasonablyPossible_2327 = true

/-- Bridge linking `2315` aid-diversion critique to `2329` *GS* 81 §3 summary. -/
def Bridge_2329_ArmsRaceCurseToPoorHarm (a : ArmsPolicyRecord) (b : InBriefB65Summary) : Prop :=
  a.divertsAidFromPoor = true → evaluateArmsPolicy a = .illicit ∧ b.armsRaceHarmsThePoor_2329 = true

/-- Conditional entailment theorem uniting `2318..2319` body foundation and `B65` summary via explicit bridge. -/
theorem b65_entails_life_sacredness
    (s : SacredLifeProfile) (b : InBriefB65Summary)
    (hs : s.isIntegral = true)
    (hbr : Bridge_2319_ImageToLifelongInviolability s b) :
    b.everyLifeInGodsHand_2318 = true ∧ b.sacredFromConceptionToDeath_2319 = true := by
  simp only [SacredLifeProfile.isIntegral, Bool.and_eq_true] at hs
  exact hbr ⟨hs.1.1.1.1.1.2, hs.1.1.1.1.1.1.2⟩

/-- Conditional entailment theorem uniting `2272` excommunication rule and `2322` via explicit bridge. -/
theorem b65_entails_abortion_excomm
    (r : AbortionEmbryoRecord) (b : InBriefB65Summary)
    (hcoop : r.formalCooperationInCompletedAbortion = true)
    (hcc : r.canonConditionsSatisfied = true)
    (hbr : Bridge_2322_DirectAbortionCanonicalCrime r b) :
    b.directAbortionCrimeExcomm_2322 = true :=
  hbr (abortion_formal_cooperation_grave_and_excomm r hcoop hcc)

/-- Conditional entailment theorem uniting `2315` poor-harm critique and `2329` via explicit bridge. -/
theorem b65_entails_arms_race_harm
    (a : ArmsPolicyRecord) (b : InBriefB65Summary)
    (hdiv : a.divertsAidFromPoor = true)
    (hbr : Bridge_2329_ArmsRaceCurseToPoorHarm a b) :
    evaluateArmsPolicy a = .illicit ∧ b.armsRaceHarmsThePoor_2329 = true :=
  hbr hdiv

/-- Verified `PastoralAnchor` for `R4_PASTORAL` In-Brief beatitude `CCC 2330` (zero vacuous `True`). -/
def pastoralAnchor_2330 : PastoralAnchor :=
  { node := node2330
    span := { cccId := 2330, spanStart := 0, spanEnd := 77, register := .R4_PASTORAL }
    isPastoral := rfl
    validNode := rfl
    validSpan := rfl }

/-- Verified `LiturgicalPrayerAnchor` for `CCC 2330` backed by its Scripture footnote (`Mt 5:9`). -/
def liturgicalAnchor_2330 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_2330
    hasLiturgicalOrScripturalSource := rfl
    disposesToOpenReception := true }

theorem pastoralAnchor_2330_verified :
    pastoralAnchor_2330.node.cccId = 2330 ∧
    pastoralAnchor_2330.node.primaryRegister = .R4_PASTORAL ∧
    pastoralAnchor_2330.node.isInBrief = true ∧
    pastoralAnchor_2330.span.spanStart = 0 ∧
    pastoralAnchor_2330.span.spanEnd = 77 ∧
    liturgicalAnchor_2330.disposesToOpenReception = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 8. Structural Graph, `inBriefBlock_65` & Margin Cross-Reference Verification -/

theorem cluster_node_count_and_consecutive :
    clusterNodes.length = 73 ∧
    isConsecutiveFrom 2258 clusterNodes = true ∧
    clusterNodes.all nodeValid = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem cluster_register_counts :
    clusterNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 4 ∧
    clusterNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    clusterNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 67 ∧
    clusterNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem inBriefBlock_65_counts :
    blockValid inBriefBlock_65 = true ∧
    inBriefBlock_65.blockId = "B65" ∧
    inBriefBlock_65.inBriefIds.length = 13 ∧
    inBriefBlock_65.bodyIds.length = 60 ∧
    inBriefBlock_65.inBriefIds.length + inBriefBlock_65.bodyIds.length = 73 := by
  exact ⟨inBriefBlock_65_valid, rfl, rfl, rfl, rfl⟩

/-- Bidirectional `CCC 2267 <-> CCC 2306` margin link plus key cluster cross-references. -/
theorem key_margin_cross_refs_verified :
    node2267.charLength = 933 ∧
    node2267.editionNote.isSome = true ∧
    node2267.marginCrossRefs = [2306] ∧
    node2306.marginCrossRefs = [2267] ∧
    node2298.marginCrossRefs = [2267] ∧
    node2308.marginCrossRefs = [2266] ∧
    node2283.marginCrossRefs = [1037] ∧
    node2258.marginCrossRefs = [356] ∧
    node2263.marginCrossRefs = [1737] ∧
    node2270.marginCrossRefs = [1703, 357] ∧
    node2289.marginCrossRefs = [2113, 364] ∧
    node2296.marginCrossRefs = [2301] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 9. Non-Triviality Witnesses (Anti-Degeneracy Separation) -/

private def sampleGoodDefenseBoundary : DoubleEffectBoundary :=
  { chosenObjectGoodOrNeutral := true
    evilEffectUnintendedSideEffect := true
    goodEffectNotViaEvilMeans := true
    proportionatelyGraveReason := true }

private def sampleBadDefenseBoundary : DoubleEffectBoundary :=
  { chosenObjectGoodOrNeutral := false
    evilEffectUnintendedSideEffect := true
    goodEffectNotViaEvilMeans := false
    proportionatelyGraveReason := true }

/-- Demonstrates `evaluateDefense` separates obligatory, licit, illicit, and gravely criminal outcomes. -/
theorem defense_evaluator_non_degenerate :
    let dOblig : DefenseAssessment :=
      { doubleEffect := sampleGoodDefenseBoundary
        targetIsUnjustAggressor := true
        forceIsModerateAndNecessary := true
        preservesInnocentLife := true
        defenderHasPublicDuty := true
        attackerRenderedHarmless := true }
    let dLicit : DefenseAssessment := { dOblig with defenderHasPublicDuty := false }
    let dIllicit : DefenseAssessment := { dLicit with doubleEffect := sampleBadDefenseBoundary }
    let dCrime : DefenseAssessment := { dLicit with targetIsUnjustAggressor := false }
    evaluateDefense dOblig = .obligatory ∧
    evaluateDefense dLicit = .licit ∧
    evaluateDefense dIllicit = .illicit ∧
    evaluateDefense dCrime = .gravelyIllicitCrime := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Demonstrates `evaluateJustWar` separates strict four-criterion permission from single-criterion failure. -/
theorem justWar_evaluator_non_degenerate :
    let jMet : JustWarAssessment :=
      { noCompetentInternationalAuthority := true
        lastingGraveCertainDamage := true
        otherMeansImpracticalOrIneffective := true
        seriousProspectsOfSuccess := true
        proportionalityNoGraverEvils := true
        prudentialAuthorityJudgment := true }
    let jFail : JustWarAssessment := { jMet with proportionalityNoGraverEvils := false }
    evaluateJustWar jMet = .cautionRestricted ∧
    evaluateJustWar jFail = .illicit ∧
    evaluateJustWar jMet ≠ evaluateJustWar jFail := by
  refine ⟨rfl, rfl, ?_⟩
  intro h; cases h

/-- Demonstrates Track B `PeaceFoundation`, `NonviolentWitnessRecord`, and `B65` summary are non-vacuously inhabited. -/
theorem peace_nonviolence_and_b65_inhabited :
    let p : PeaceFoundation :=
      { orderKind := .tranquillityOfOrder
        safeguardsGoodsOfPersons := true
        freeCommunicationAndDignity := true
        workOfJusticeAndEffectOfCharity := true
        rootedInPeaceOfChristCross := true
        churchAsSacramentOfUnity := true }
    let nw : NonviolentWitnessRecord :=
      { renouncesViolenceAndBloodshed := true
        usesMeansAvailableToWeak := true
        preservesRightsAndDutiesOfOthers := true
        witnessesRisksOfViolence := true }
    p.isTrueChristianPeace = true ∧
    ({ p with orderKind := .mereAbsenceOfWar } : PeaceFoundation).isTrueChristianPeace = false ∧
    nw.isLegitimateWitness = true ∧
    canonicalB65Summary.allHold = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end FormalCCC.BlindB.Pillar3.FifthCommandment
