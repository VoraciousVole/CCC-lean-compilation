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
Blind Track B Formalization for Tier 1 Cluster `P3_23_SeventhCommandment`
(`CCC 2401..2463`, `63` paragraphs: `R1=1, R2=0, R3=60, R4=2`,
*In Brief* block `B67:2450..2463`).

Independent Track B architectural design: flat decidable `Bool`/enum
classification records, explicit evaluators (property stewardship, theft vs.
extreme necessity, commutative restitution, gambling, animal stewardship,
economic-system exclusion, labor/just-wage/strike/social-security/unemployment
assessment, international solidarity, and love for the poor), direct `Kernel`
bridges (`Deontic`, `MoralLawExt`, `CreedExt`, `Pastoral`), and explicitly
isolated `Prop` bridge premises for *In Brief* block `B67`.
-/

namespace FormalCCC.BlindB.Pillar3.SeventhCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### 1. Structural Verification (`B67:2450..2463`) & `R4_PASTORAL` Anchors -/

/-- Exact slice of Pillar 3 structural nodes covering `CCC 2401..2463`. -/
def clusterNodes : List ParagraphNode :=
  (p3Chunk14.drop 10) ++ (p3Chunk15.take 23)

theorem clusterNodes_len : clusterNodes.length = 63 := by
  rfl

theorem clusterNodes_consec : isConsecutiveFrom 2401 clusterNodes = true := by
  rfl

theorem clusterNodes_valid : clusterNodes.all nodeValid = true := by
  decide

theorem clusterNodes_r1_count :
    clusterNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 1 := by
  rfl

theorem clusterNodes_r2_count :
    clusterNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 := by
  rfl

theorem clusterNodes_r3_count :
    clusterNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 60 := by
  rfl

theorem clusterNodes_r4_count :
    clusterNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 2 := by
  rfl

theorem clusterNodes_inBrief_count :
    clusterNodes.countP (·.isInBrief) = 14 := by
  rfl

theorem inBriefBlock_67_counts :
    inBriefBlock_67.inBriefIds.length = 14 ∧
    inBriefBlock_67.bodyIds.length = 49 ∧
    inBriefBlock_67.inBriefIds.length + inBriefBlock_67.bodyIds.length = 63 := by
  exact ⟨rfl, rfl, rfl⟩

theorem inBriefBlock_67_matches_cluster :
    inBriefBlock_67.inBriefIds = ibIdsOf clusterNodes ∧
    blockValid inBriefBlock_67 = true := by
  exact ⟨rfl, inBriefBlock_67_valid⟩

/-- Outgoing margin cross-reference edges from all 63 cluster paragraphs. -/
def clusterOutgoingEdges : List CitationEdge :=
  clusterNodes.flatMap nodeEdges

theorem clusterOutgoingEdges_len : clusterOutgoingEdges.length = 65 := by
  rfl

theorem clusterInternalEdges_exact :
    clusterOutgoingEdges.filter (fun e => 2401 <= e.dst && e.dst <= 2463) =
      [{ src := 2418, dst := 2446 },
       { src := 2432, dst := 2415 },
       { src := 2446, dst := 2402 }] := by
  rfl

theorem clusterExternalEdges_len :
    (clusterOutgoingEdges.filter (fun e => !(2401 <= e.dst && e.dst <= 2463))).length = 62 := by
  rfl

theorem cluster_hub_margin_counts :
    (p3Chunk15[2]'(by decide)).cccId = 2443 ∧
    (p3Chunk15[2]'(by decide)).marginCrossRefs.length = 8 ∧
    (p3Chunk15[6]'(by decide)).cccId = 2447 ∧
    (p3Chunk15[6]'(by decide)).marginCrossRefs.length = 4 ∧
    (p3Chunk14[24]'(by decide)).cccId = 2415 ∧
    (p3Chunk14[24]'(by decide)).marginCrossRefs.length = 4 ∧
    (p3Chunk14[16]'(by decide)).cccId = 2407 ∧
    (p3Chunk14[16]'(by decide)).marginCrossRefs.length = 3 ∧
    (p3Chunk14[36]'(by decide)).cccId = 2427 ∧
    (p3Chunk14[36]'(by decide)).marginCrossRefs.length = 3 := by
  decide

/-!
@provenance ccc_id=2416 span=0..274 register=R4_PASTORAL
Non-vacuous structural anchor for `CCC 2416` (providential care for animals and
exemplar saints, margin cross-reference to `344`).
-/

def node2416 : ParagraphNode := p3Chunk14[25]'(by decide)

theorem node2416_id_and_ref :
    node2416.cccId = 2416 ∧
    node2416.primaryRegister = .R4_PASTORAL ∧
    node2416.marginCrossRefs = [344] ∧
    node2416.footnotes.length = 3 := by
  decide

def pastoralAnchor_2416 : PastoralAnchor :=
  { node := node2416
    span := { cccId := 2416, spanStart := 0, spanEnd := 274, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

/-!
@provenance ccc_id=2463 span=0..274 register=R4_PASTORAL
Non-vacuous structural anchor for *In Brief* `CCC 2463` (parable of Lazarus and
identification of Christ with the needy, `isInBrief = true`).
-/

def node2463 : ParagraphNode := p3Chunk15[22]'(by decide)

theorem node2463_id_and_brief :
    node2463.cccId = 2463 ∧
    node2463.primaryRegister = .R4_PASTORAL ∧
    node2463.isInBrief = true ∧
    node2463.marginCrossRefs = [] ∧
    node2463.footnotes.length = 2 := by
  decide

def pastoralAnchor_2463 : PastoralAnchor :=
  { node := node2463
    span := { cccId := 2463, spanStart := 0, spanEnd := 274, register := .R4_PASTORAL }
    isPastoral := by decide
    validNode := by decide
    validSpan := by decide }

theorem pastoral_anchors_distinct :
    pastoralAnchor_2416.node.cccId ≠ pastoralAnchor_2463.node.cccId ∧
    pastoralAnchor_2416.node.charLength = 274 ∧
    pastoralAnchor_2463.node.charLength = 274 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### 2. Universal Destination & Subordinated Private Property (`CCC 2401..2406`) -/

/-!
@provenance ccc_id=2401 span=0..456 register=R3_DEONTIC
@provenance ccc_id=2402 span=0..608 register=R3_DEONTIC
@provenance ccc_id=2403 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2404 span=0..379 register=R3_DEONTIC
@provenance ccc_id=2405 span=0..330 register=R3_DEONTIC
@provenance ccc_id=2406 span=0..137 register=R3_DEONTIC
-/

/-- Evaluation mode for ownership regimes under the seventh precept. -/
inductive OwnershipClaimVerdict where
  | legitimateStewardship
  | rejectedUnjustAcquisition
  | rejectedAbsoluteDominion
  | rejectedCollectivistDenial
  | rejectedWastefulMisuse
  deriving DecidableEq, Repr, BEq

/-- Flat decidable input record classifying a concrete property-holding claim (`CCC 2402..2406`). -/
structure PropertyClaimInput where
  permitsPrivateOwnership : Bool
  acquiredJustly : Bool
  subordinatedToUniversalDestination : Bool
  orderedToFamilyAndOthersBenefit : Bool
  productiveGoodsServeBroadGood : Bool
  consumptiveUseModeratedForNeedy : Bool
  subjectToCommonGoodRegulation : Bool
  deriving DecidableEq, Repr, BEq

/-- Decidable evaluator enforcing subordinated private property and stewardship duties. -/
def evaluatePropertyClaim (p : PropertyClaimInput) : OwnershipClaimVerdict :=
  if !p.permitsPrivateOwnership then .rejectedCollectivistDenial
  else if !p.acquiredJustly then .rejectedUnjustAcquisition
  else if !p.subordinatedToUniversalDestination || !p.subjectToCommonGoodRegulation then
    .rejectedAbsoluteDominion
  else if !p.orderedToFamilyAndOthersBenefit || !p.productiveGoodsServeBroadGood ||
      !p.consumptiveUseModeratedForNeedy then
    .rejectedWastefulMisuse
  else .legitimateStewardship

/-- Legitimate ownership requires just acquisition, universal-destination subordination,
    common-good oversight, and fruitful stewardship. -/
theorem legitimate_stewardship_iff (p : PropertyClaimInput) :
    evaluatePropertyClaim p = .legitimateStewardship ↔
      p.permitsPrivateOwnership = true ∧
      p.acquiredJustly = true ∧
      p.subordinatedToUniversalDestination = true ∧
      p.subjectToCommonGoodRegulation = true ∧
      p.orderedToFamilyAndOthersBenefit = true ∧
      p.productiveGoodsServeBroadGood = true ∧
      p.consumptiveUseModeratedForNeedy = true := by
  unfold evaluatePropertyClaim
  cases h1 : p.permitsPrivateOwnership <;>
  cases h2 : p.acquiredJustly <;>
  cases h3 : p.subordinatedToUniversalDestination <;>
  cases h4 : p.subjectToCommonGoodRegulation <;>
  cases h5 : p.orderedToFamilyAndOthersBenefit <;>
  cases h6 : p.productiveGoodsServeBroadGood <;>
  cases h7 : p.consumptiveUseModeratedForNeedy <;>
  simp

/-- Removing civil common-good oversight yields rejected absolute dominion (`CCC 2406`). -/
theorem unregulated_absolute_claim_rejected (p : PropertyClaimInput)
    (hpriv : p.permitsPrivateOwnership = true)
    (hjust : p.acquiredJustly = true)
    (hnoReg : p.subjectToCommonGoodRegulation = false) :
    evaluatePropertyClaim p = .rejectedAbsoluteDominion := by
  simp [evaluatePropertyClaim, hpriv, hjust, hnoReg]

/-- Bridge connecting `PropertyClaimInput` to `Kernel.SocialJusticePrinciples` (`CCC 2402..2403`). -/
theorem property_bridge_blocks_extremes (sj : SocialJusticePrinciples)
    (cg : CreationGoodness) (hcg : cg.isCanonical = true) :
    sj.propertyMode ≠ .absolutePropertyUnbounded ∧
    sj.propertyMode ≠ .universalDestination ∧
    cg.everyCreatedNatureGood = true := by
  have h1 := socialJustice_blocks_absolute_property_and_collectivism sj
  have h2 := creationGoodness_exNihilo_and_good cg hcg
  exact ⟨h1.1, h1.2, h2.2.1⟩

/-- Core seventh-commandment governance flags for economic administration (`CCC 2401`). -/
structure SeventhPreceptDirective where
  forbidsUnjustTakingOrKeeping : Bool
  commandsJusticeAndCharity : Bool
  respectsUniversalDestination : Bool
  respectsPrivateProperty : Bool
  ordersGoodsToGodAndFraternity : Bool
  deriving DecidableEq, Repr, BEq

def SeventhPreceptDirective.isSound (d : SeventhPreceptDirective) : Bool :=
  d.forbidsUnjustTakingOrKeeping &&
  d.commandsJusticeAndCharity &&
  d.respectsUniversalDestination &&
  d.respectsPrivateProperty &&
  d.ordersGoodsToGodAndFraternity

/-! ### 3. Economic Virtues, Theft, Contracts, Justice, Restitution, Gambling & Slavery (`CCC 2407..2414`) -/

/-!
@provenance ccc_id=2407 span=0..476 register=R3_DEONTIC
@provenance ccc_id=2408 span=0..437 register=R3_DEONTIC
@provenance ccc_id=2409 span=0..887 register=R3_DEONTIC
@provenance ccc_id=2410 span=0..368 register=R3_DEONTIC
@provenance ccc_id=2411 span=0..627 register=R3_DEONTIC
@provenance ccc_id=2412 span=0..818 register=R3_DEONTIC
@provenance ccc_id=2413 span=0..442 register=R3_DEONTIC
@provenance ccc_id=2414 span=0..593 register=R3_DEONTIC
-/

/-- Triad of economic virtues required by respect for human dignity (`CCC 2407`). -/
structure EconomicVirtueTriad where
  temperanceModeratesAttachment : Bool
  justiceRendersNeighborsDue : Bool
  solidarityFollowsGoldenRule : Bool
  deriving DecidableEq, Repr, BEq

def EconomicVirtueTriad.allActive (v : EconomicVirtueTriad) : Bool :=
  v.temperanceModeratesAttachment &&
  v.justiceRendersNeighborsDue &&
  v.solidarityFollowsGoldenRule

/-- Outcome of classifying an act of taking or using another's property (`CCC 2408`). -/
inductive AppropriationVerdict where
  | noTakingOccurred
  | excusedPresumedConsent
  | excusedExtremeNecessity
  | forbiddenTheft
  deriving DecidableEq, Repr, BEq

/-- Input facts for evaluating alleged theft (`CCC 2408..2409`). -/
structure AppropriationCase where
  takesAnotherProperty : Bool
  againstReasonableOwnerWill : Bool
  consentCanBePresumed : Bool
  obviousUrgentEssentialNeed : Bool
  noOtherWayToMeetSurvivalNeed : Bool
  permittedByCivilLaw : Bool
  deriving DecidableEq, Repr, BEq

/-- Decidable theft classifier implementing reasonable-will and urgent-necessity exceptions. -/
def classifyAppropriation (c : AppropriationCase) : AppropriationVerdict :=
  if !c.takesAnotherProperty then .noTakingOccurred
  else if c.consentCanBePresumed then .excusedPresumedConsent
  else if c.obviousUrgentEssentialNeed && c.noOtherWayToMeetSurvivalNeed then
    .excusedExtremeNecessity
  else if c.againstReasonableOwnerWill then .forbiddenTheft
  else .noTakingOccurred

/-- Urgent, sole-means survival necessity is strictly not theft (`CCC 2408`). -/
theorem extreme_necessity_not_theft (c : AppropriationCase)
    (htake : c.takesAnotherProperty = true)
    (hnoconsent : c.consentCanBePresumed = false)
    (hurg : c.obviousUrgentEssentialNeed = true)
    (hsole : c.noOtherWayToMeetSurvivalNeed = true) :
    classifyAppropriation c = .excusedExtremeNecessity ∧
    classifyAppropriation c ≠ .forbiddenTheft := by
  have heq : classifyAppropriation c = .excusedExtremeNecessity := by
    simp [classifyAppropriation, htake, hnoconsent, hurg, hsole]
  exact ⟨heq, by rw [heq]; intro h; cases h⟩

/-- Civil-law permission cannot sanitize unjust appropriation against moral law (`CCC 2409`). -/
theorem civil_law_cannot_excuse_theft (c : AppropriationCase)
    (lh : LawHierarchy) (hcanon : lh.isCanonical = true)
    (htake : c.takesAnotherProperty = true)
    (hwill : c.againstReasonableOwnerWill = true)
    (hnoconsent : c.consentCanBePresumed = false)
    (hnoneed : c.obviousUrgentEssentialNeed = false)
    (hperm : c.permittedByCivilLaw = true)
    (morallyBinding : Bool)
    (hlink : morallyBinding = true →
      lh.humanLawBindingIffConsistentWithNatural = true → false = true) :
    classifyAppropriation c = .forbiddenTheft ∧
    c.permittedByCivilLaw = true ∧
    morallyBinding = false := by
  refine ⟨by simp [classifyAppropriation, htake, hnoconsent, hnoneed, hwill], hperm, ?_⟩
  exact unjust_human_law_not_morally_binding lh hcanon false morallyBinding hlink rfl

/-- Specific illicit economic practices enumerated under the seventh precept (`CCC 2409`). -/
inductive UnjustPropertyPractice where
  | retainingLentOrLostGoods
  | commercialFraud
  | payingUnjustWages
  | opportunisticPriceHike
  | artificialPriceSpeculation
  | briberyOrCorruption
  | enterpriseCommonAssetMisuse
  | poorlyDoneWork
  | taxEvasion
  | checkOrInvoiceForgery
  | excessiveWaste
  | willfulPropertyDamage
  deriving DecidableEq, Repr, BEq

/-- Three classical justice species distinguished in `CCC 2411`. -/
inductive JusticeSpecies where
  | commutative
  | legal
  | distributive
  deriving DecidableEq, Repr, BEq

theorem justice_species_pairwise_distinct :
    JusticeSpecies.commutative ≠ JusticeSpecies.legal ∧
    JusticeSpecies.legal ≠ JusticeSpecies.distributive ∧
    JusticeSpecies.commutative ≠ JusticeSpecies.distributive := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Contract validity record requiring moral justice and good-faith execution (`CCC 2410..2411`). -/
structure ContractRecord where
  commitmentsMorallyJust : Bool
  agreedInGoodFaith : Bool
  executedInGoodFaith : Bool
  safeguardsPropertyRights : Bool
  paysDebtsAndObligations : Bool
  deriving DecidableEq, Repr, BEq

def ContractRecord.bindsInCommutativeJustice (c : ContractRecord) : Bool :=
  c.commitmentsMorallyJust &&
  c.agreedInGoodFaith &&
  c.executedInGoodFaith &&
  c.safeguardsPropertyRights &&
  c.paysDebtsAndObligations

/-- Role of an agent involved in unlawful taking (`CCC 2412`). -/
inductive RestitutionAgentRole where
  | directTaker
  | indirectTaker
  | accompliceOrdered
  | accompliceAssisted
  | knowinglyReceivedStolen
  | innocentUninvolved
  deriving DecidableEq, Repr, BEq

/-- Form of reparation mandated by commutative justice (`CCC 2412`). -/
inductive RestitutionVerdict where
  | returnOriginalPlusLostProfit
  | returnEquivalentPlusLostProfit
  | proportionalRestitutionRequired
  | noRestitutionOwed
  deriving DecidableEq, Repr, BEq

/-- Structured restitution calculator record (`CCC 2412`). -/
structure RestitutionRecord where
  role : RestitutionAgentRole
  originalGoodsExist : Bool
  principalUnits : Nat
  lostLegitimateProfitUnits : Nat
  responsibilityShareNum : Nat
  responsibilityShareDen : Nat
  deriving DecidableEq, Repr, BEq

def evaluateRestitution (r : RestitutionRecord) : RestitutionVerdict :=
  match r.role with
  | .innocentUninvolved => .noRestitutionOwed
  | .directTaker | .indirectTaker =>
    if r.originalGoodsExist then .returnOriginalPlusLostProfit
    else .returnEquivalentPlusLostProfit
  | .accompliceOrdered | .accompliceAssisted | .knowinglyReceivedStolen =>
    .proportionalRestitutionRequired

/-- Total amount due in integer units under exact/proportional restitution. -/
def RestitutionRecord.amountDue (r : RestitutionRecord) : Nat :=
  let total := r.principalUnits + r.lostLegitimateProfitUnits
  match r.role with
  | .innocentUninvolved => 0
  | .directTaker | .indirectTaker => total
  | .accompliceOrdered | .accompliceAssisted | .knowinglyReceivedStolen =>
    if r.responsibilityShareDen == 0 then total
    else (total * r.responsibilityShareNum) / r.responsibilityShareDen

theorem direct_taker_owes_full_with_lost_profit (r : RestitutionRecord)
    (hrole : r.role = .directTaker) :
    r.amountDue = r.principalUnits + r.lostLegitimateProfitUnits ∧
    (r.originalGoodsExist = false → evaluateRestitution r = .returnEquivalentPlusLostProfit) := by
  refine ⟨by simp [RestitutionRecord.amountDue, hrole], ?_⟩
  intro hgone
  simp [evaluateRestitution, hrole, hgone]

theorem accomplice_owes_proportional_restitution (r : RestitutionRecord)
    (hrole : r.role = .accompliceOrdered ∨ r.role = .accompliceAssisted ∨
             r.role = .knowinglyReceivedStolen) :
    evaluateRestitution r = .proportionalRestitutionRequired := by
  rcases hrole with h1 | h2 | h3
  · simp [evaluateRestitution, h1]
  · simp [evaluateRestitution, h2]
  · simp [evaluateRestitution, h3]

/-- Outcome for games of chance and wagers (`CCC 2413`). -/
inductive GamblingVerdict where
  | licitRecreation
  | illicitDeprivesNeeds
  | illicitEnslavingPassion
  | graveUnfairCheating
  | minorSlightDamage
  deriving DecidableEq, Repr, BEq

structure GamblingCase where
  isFairAndHonest : Bool
  deprivesSelfOrDependents : Bool
  createsEnslavingCompulsion : Bool
  damageSignificantlyFelt : Bool
  deriving DecidableEq, Repr, BEq

def classifyGambling (g : GamblingCase) : GamblingVerdict :=
  if !g.isFairAndHonest then
    if g.damageSignificantlyFelt then .graveUnfairCheating else .minorSlightDamage
  else if g.deprivesSelfOrDependents then .illicitDeprivesNeeds
  else if g.createsEnslavingCompulsion then .illicitEnslavingPassion
  else .licitRecreation

theorem unfair_significant_gambling_is_grave (g : GamblingCase)
    (hcheating : g.isFairAndHonest = false)
    (hsig : g.damageSignificantlyFelt = true) :
    classifyGambling g = .graveUnfairCheating := by
  simp [classifyGambling, hcheating, hsig]

/-- Treatment categories rejecting every form of human enslavement (`CCC 2414`). -/
inductive EnslavementPurpose where
  | selfish
  | ideological
  | commercial
  | totalitarian
  | noneRespectsDignity
  deriving DecidableEq, Repr, BEq

structure HumanTreatmentCase where
  purpose : EnslavementPurpose
  reducesPersonToMerchandise : Bool
  usesViolenceForProfit : Bool
  isDeliberate : Bool
  primaryEndLabel : String
  primaryEndGood : Bool
  deriving DecidableEq, Repr, BEq

/-- Maps an enslaving or commodifying enterprise into `Kernel.MoralAct`. -/
def HumanTreatmentCase.toMoralAct (h : HumanTreatmentCase) : MoralAct :=
  let disordered := h.reducesPersonToMerchandise || h.usesViolenceForProfit ||
                    (h.purpose != .noneRespectsDignity)
  { isDeliberate := h.isDeliberate
    followedConscienceJudgment := !disordered
    conscience :=
      { attunedToObjectiveOrder := !disordered
        invincibleIgnorance := false
        culpableNegligence := disordered
        followsJudgmentInGoodFaith := !disordered }
    object :=
      { objectLabel := if disordered then "enslavementOfPerson" else "fraternalTreatment"
        conformsToTrueGood := !disordered
        intrinsicallyEvil := disordered
        intrinsicallyDisordered := disordered }
    intention :=
      { voluntary :=
          { isDeliberate := h.isDeliberate
            primaryEnd :=
              { targetLabel := h.primaryEndLabel
                conformsToTrueGood := h.primaryEndGood
                orderedToUltimateEnd := h.primaryEndGood
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

/-- Enslaving or merchandising a human being is intrinsically evil regardless of end (`CCC 2414`). -/
theorem enslavement_intrinsically_evil_regardless_of_end (h : HumanTreatmentCase)
    (hdelib : h.isDeliberate = true)
    (hbad : h.reducesPersonToMerchandise = true ∨ h.usesViolenceForProfit = true ∨
            h.purpose ≠ .noneRespectsDignity) :
    h.toMoralAct.evaluateObjective = .morallyEvil := by
  have hdis : h.toMoralAct.object.isIntrinsicallyDisordered = true := by
    rcases hbad with h1 | h2 | h3
    · simp [HumanTreatmentCase.toMoralAct, MoralObject.isIntrinsicallyDisordered, h1]
    · simp [HumanTreatmentCase.toMoralAct, MoralObject.isIntrinsicallyDisordered, h2]
    · simp [HumanTreatmentCase.toMoralAct, MoralObject.isIntrinsicallyDisordered]
      right
      cases hp : h.purpose <;> simp_all <;> decide
  exact intrinsic_evil_object_never_good h.toMoralAct hdelib hdis

/-! ### 4. Integrity of Creation & Animal Stewardship (`CCC 2415, 2417..2418`; `2416` anchored §1) -/

/-!
@provenance ccc_id=2415 span=0..572 register=R3_DEONTIC
@provenance ccc_id=2417 span=0..381 register=R3_DEONTIC
@provenance ccc_id=2418 span=0..271 register=R3_DEONTIC
-/

/-- Ecological stewardship evaluation covering mineral, plant, and animal resources (`CCC 2415`). -/
structure ResourceStewardshipCase where
  respectsMoralImperatives : Bool
  claimsAbsoluteDominion : Bool
  protectsFutureGenerations : Bool
  preservesCreationIntegrity : Bool
  deriving DecidableEq, Repr, BEq

def ResourceStewardshipCase.isPermissible (r : ResourceStewardshipCase) : Bool :=
  r.respectsMoralImperatives &&
  !r.claimsAbsoluteDominion &&
  r.protectsFutureGenerations &&
  r.preservesCreationIntegrity

theorem ecological_stewardship_rejects_absolute_dominion (r : ResourceStewardshipCase)
    (habs : r.claimsAbsoluteDominion = true) :
    r.isPermissible = false := by
  simp [ResourceStewardshipCase.isPermissible, habs]

/-- Classification of human uses of non-human animals (`CCC 2417..2418`). -/
inductive AnimalUsePurpose where
  | food
  | clothing
  | workOrLeisure
  | medicalScientificResearch
  | needlessSufferingOrDeath
  | spendingOverHumanMisery
  | affectionDueOnlyToPersons
  deriving DecidableEq, Repr, BEq

inductive AnimalUseVerdict where
  | legitimateStewardship
  | rejectedUnreasonableResearch
  | rejectedContraryToHumanDignity
  deriving DecidableEq, Repr, BEq

structure AnimalUseCase where
  purpose : AnimalUsePurpose
  withinReasonableLimits : Bool
  contributesToHumanCareOrLife : Bool
  deriving DecidableEq, Repr, BEq

def evaluateAnimalUse (a : AnimalUseCase) : AnimalUseVerdict :=
  match a.purpose with
  | .food | .clothing | .workOrLeisure => .legitimateStewardship
  | .medicalScientificResearch =>
    if a.withinReasonableLimits && a.contributesToHumanCareOrLife then .legitimateStewardship
    else .rejectedUnreasonableResearch
  | .needlessSufferingOrDeath | .spendingOverHumanMisery | .affectionDueOnlyToPersons =>
    .rejectedContraryToHumanDignity

theorem animal_experimentation_bounded_iff (a : AnimalUseCase)
    (hres : a.purpose = .medicalScientificResearch) :
    evaluateAnimalUse a = .legitimateStewardship ↔
      a.withinReasonableLimits = true ∧ a.contributesToHumanCareOrLife = true := by
  simp [evaluateAnimalUse, hres, Bool.and_eq_true]

theorem animal_abuses_rejected_dignity (a : AnimalUseCase)
    (habuse : a.purpose = .needlessSufferingOrDeath ∨
              a.purpose = .spendingOverHumanMisery ∨
              a.purpose = .affectionDueOnlyToPersons) :
    evaluateAnimalUse a = .rejectedContraryToHumanDignity := by
  rcases habuse with h1 | h2 | h3
  · simp [evaluateAnimalUse, h1]
  · simp [evaluateAnimalUse, h2]
  · simp [evaluateAnimalUse, h3]

/-! ### 5. Social Doctrine & Economic Systems Evaluator (`CCC 2419..2426`) -/

/-!
@provenance ccc_id=2419 span=0..416 register=R3_DEONTIC
@provenance ccc_id=2420 span=0..476 register=R3_DEONTIC
@provenance ccc_id=2421 span=0..502 register=R3_DEONTIC
@provenance ccc_id=2422 span=0..363 register=R3_DEONTIC
@provenance ccc_id=2423 span=0..276 register=R3_DEONTIC
@provenance ccc_id=2424 span=0..598 register=R3_DEONTIC
@provenance ccc_id=2425 span=0..679 register=R3_DEONTIC
@provenance ccc_id=2426 span=0..508 register=R3_DEONTIC
-/

/-- Mission and methodological triad of Catholic social teaching (`CCC 2419..2423`). -/
structure SocialDoctrineCharter where
  gospelWitnessesHumanDignity : Bool
  distinctFromPoliticalAuthority : Bool
  developedFromIndustrialEncounter : Bool
  assistedByHolySpiritLivingTradition : Bool
  providesPrinciplesForReflection : Bool
  providesCriteriaForJudgment : Bool
  providesGuidelinesForAction : Bool
  deriving DecidableEq, Repr, BEq

def SocialDoctrineCharter.isComplete (s : SocialDoctrineCharter) : Bool :=
  s.gospelWitnessesHumanDignity &&
  s.distinctFromPoliticalAuthority &&
  s.developedFromIndustrialEncounter &&
  s.assistedByHolySpiritLivingTradition &&
  s.providesPrinciplesForReflection &&
  s.providesCriteriaForJudgment &&
  s.providesGuidelinesForAction

/-- Predicate capturing when the Church exercises moral judgment in economics (`CCC 2420`). -/
def churchJudgesEconomicMatter (fundamentalRightsAtStake salvationOfSoulsAtStake : Bool) : Bool :=
  fundamentalRightsAtStake || salvationOfSoulsAtStake

/-- Flat decidable profile evaluating macro-economic systems (`CCC 2423..2426`). -/
structure EconomicSystemProfile where
  socialRelationsPurelyEconomic : Bool
  profitExclusiveNormOrEnd : Bool
  subordinatesRightsToCollective : Bool
  reducesPersonsToProfitMeans : Bool
  totalitarianAtheisticCollectivism : Bool
  absoluteMarketLawOverLabor : Bool
  solelyCentralPlanning : Bool
  solelyUnregulatedMarket : Bool
  reasonableCommonGoodRegulation : Bool
  orderedToWholePersonAndCommunity : Bool
  withinMoralOrder : Bool
  deriving DecidableEq, Repr, BEq

inductive EconomicSystemVerdict where
  | commendedOrderedEconomy
  | rejectedEconomicReductionism
  | rejectedProfitOrMammonIdolatry
  | rejectedTotalitarianCollectivism
  | rejectedUnbridledMarketIndividualism
  | rejectedOutsideMoralOrder
  deriving DecidableEq, Repr, BEq

def evaluateEconomicSystem (e : EconomicSystemProfile) : EconomicSystemVerdict :=
  if e.socialRelationsPurelyEconomic then .rejectedEconomicReductionism
  else if e.profitExclusiveNormOrEnd || e.reducesPersonsToProfitMeans then
    .rejectedProfitOrMammonIdolatry
  else if e.subordinatesRightsToCollective || e.totalitarianAtheisticCollectivism ||
      e.solelyCentralPlanning then
    .rejectedTotalitarianCollectivism
  else if e.absoluteMarketLawOverLabor || e.solelyUnregulatedMarket then
    .rejectedUnbridledMarketIndividualism
  else if !e.reasonableCommonGoodRegulation || !e.orderedToWholePersonAndCommunity ||
      !e.withinMoralOrder then
    .rejectedOutsideMoralOrder
  else .commendedOrderedEconomy

theorem economic_system_blocks_collectivism (e : EconomicSystemProfile)
    (hred : e.socialRelationsPurelyEconomic = false)
    (hprof : e.profitExclusiveNormOrEnd = false)
    (hmeans : e.reducesPersonsToProfitMeans = false)
    (hcoll : e.totalitarianAtheisticCollectivism = true ∨ e.solelyCentralPlanning = true ∨
             e.subordinatesRightsToCollective = true) :
    evaluateEconomicSystem e = .rejectedTotalitarianCollectivism := by
  rcases hcoll with h1 | h2 | h3
  · simp [evaluateEconomicSystem, hred, hprof, hmeans, h1]
  · simp [evaluateEconomicSystem, hred, hprof, hmeans, h2]
  · simp [evaluateEconomicSystem, hred, hprof, hmeans, h3]

theorem economic_system_blocks_market_absolutism (e : EconomicSystemProfile)
    (hred : e.socialRelationsPurelyEconomic = false)
    (hprof : e.profitExclusiveNormOrEnd = false)
    (hmeans : e.reducesPersonsToProfitMeans = false)
    (hsub : e.subordinatesRightsToCollective = false)
    (htot : e.totalitarianAtheisticCollectivism = false)
    (hplan : e.solelyCentralPlanning = false)
    (hmkt : e.absoluteMarketLawOverLabor = true ∨ e.solelyUnregulatedMarket = true) :
    evaluateEconomicSystem e = .rejectedUnbridledMarketIndividualism := by
  rcases hmkt with h1 | h2
  · simp [evaluateEconomicSystem, hred, hprof, hmeans, hsub, htot, hplan, h1]
  · simp [evaluateEconomicSystem, hred, hprof, hmeans, hsub, htot, hplan, h2]

theorem economic_system_blocks_profit_exclusivism (e : EconomicSystemProfile)
    (hred : e.socialRelationsPurelyEconomic = false)
    (hprof : e.profitExclusiveNormOrEnd = true ∨ e.reducesPersonsToProfitMeans = true) :
    evaluateEconomicSystem e = .rejectedProfitOrMammonIdolatry := by
  rcases hprof with h1 | h2
  · simp [evaluateEconomicSystem, hred, h1]
  · simp [evaluateEconomicSystem, hred, h2]

theorem growth_requires_service_to_person (e : EconomicSystemProfile)
    (hgood : evaluateEconomicSystem e = .commendedOrderedEconomy) :
    e.orderedToWholePersonAndCommunity = true ∧
    e.reasonableCommonGoodRegulation = true ∧
    e.withinMoralOrder = true := by
  unfold evaluateEconomicSystem at hgood
  by_cases h1 : e.socialRelationsPurelyEconomic = true
  · simp [h1] at hgood
  · by_cases h2 : (e.profitExclusiveNormOrEnd || e.reducesPersonsToProfitMeans) = true
    · simp [h1, h2] at hgood
    · by_cases h3 : (e.subordinatesRightsToCollective || e.totalitarianAtheisticCollectivism ||
                     e.solelyCentralPlanning) = true
      · simp [h1, h2, h3] at hgood
      · by_cases h4 : (e.absoluteMarketLawOverLabor || e.solelyUnregulatedMarket) = true
        · simp [h1, h2, h3, h4] at hgood
        · cases hr : e.reasonableCommonGoodRegulation <;>
          cases ho : e.orderedToWholePersonAndCommunity <;>
          cases hm : e.withinMoralOrder <;>
          simp [h1, h2, h3, h4, hr, ho, hm] at hgood ⊢

/-! ### 6. Human Work, Partners, State, Just Wage, Strikes & **`CCC 2436`** (`CCC 2427..2436`) -/

/-!
@provenance ccc_id=2427 span=0..743 register=R3_DEONTIC
@provenance ccc_id=2428 span=0..349 register=R3_DEONTIC
@provenance ccc_id=2429 span=0..297 register=R3_DEONTIC
@provenance ccc_id=2430 span=0..411 register=R3_DEONTIC
@provenance ccc_id=2431 span=0..797 register=R3_DEONTIC
@provenance ccc_id=2432 span=0..359 register=R3_DEONTIC
@provenance ccc_id=2433 span=0..248 register=R3_DEONTIC
@provenance ccc_id=2434 span=0..586 register=R3_DEONTIC
@provenance ccc_id=2435 span=0..318 register=R3_DEONTIC
-/

/-- Foundational anthropology and moral duty of human labor (`CCC 2427..2428`). -/
structure HumanWorkProfile where
  proceedsFromImageOfGod : Bool
  prolongsCreationWork : Bool
  isMoralDuty : Bool
  redemptiveWhenUnitedToChrist : Bool
  workForManNotManForWork : Bool
  providesFamilyLivelihood : Bool
  deriving DecidableEq, Repr, BEq

def HumanWorkProfile.isCanonical (w : HumanWorkProfile) : Bool :=
  w.proceedsFromImageOfGod &&
  w.prolongsCreationWork &&
  w.isMoralDuty &&
  w.redemptiveWhenUnitedToChrist &&
  w.workForManNotManForWork &&
  w.providesFamilyLivelihood

/-- Social partners participating in economic conflict negotiation (`CCC 2430`). -/
inductive SocialPartnerRole where
  | businessEnterpriseLeader
  | wageEarnerRepresentative
  | publicAuthority
  deriving DecidableEq, Repr, BEq

/-- Economic initiative, partner negotiation, and subsidiarity-bounded state duty (`CCC 2429..2431`). -/
structure EconomicGovernanceRecord where
  rightToInitiativeRespected : Bool
  observesCommonGoodRegulations : Bool
  negotiatesAmongPartners : Bool
  stateGuaranteesFreedomPropertyCurrency : Bool
  stateOverseesEconomicHumanRights : Bool
  primaryResponsibilityInCivilSociety : Bool
  deriving DecidableEq, Repr, BEq

def EconomicGovernanceRecord.isWellOrdered (g : EconomicGovernanceRecord) : Bool :=
  g.rightToInitiativeRespected &&
  g.observesCommonGoodRegulations &&
  g.negotiatesAmongPartners &&
  g.stateGuaranteesFreedomPropertyCurrency &&
  g.stateOverseesEconomicHumanRights &&
  g.primaryResponsibilityInCivilSociety

/-- Business enterprise duty balancing profit necessity with human/ecological good (`CCC 2432`). -/
structure EnterpriseDutyRecord where
  considersEconomicEffects : Bool
  considersEcologicalEffects : Bool
  considersGoodOfPersons : Bool
  recognizesProfitFundsInvestmentAndJobs : Bool
  profitIsSoleCriterion : Bool
  deriving DecidableEq, Repr, BEq

def EnterpriseDutyRecord.isResponsible (e : EnterpriseDutyRecord) : Bool :=
  e.considersEconomicEffects &&
  e.considersEcologicalEffects &&
  e.considersGoodOfPersons &&
  e.recognizesProfitFundsInvestmentAndJobs &&
  !e.profitIsSoleCriterion

/-- Non-discriminatory access to work and professions (`CCC 2433`). -/
structure EmploymentAccessRecord where
  discriminatesBySex : Bool
  discriminatesByDisabilityOrHealth : Bool
  discriminatesByOriginOrMigration : Bool
  societyAssistsFindingWork : Bool
  deriving DecidableEq, Repr, BEq

def EmploymentAccessRecord.isFairAccess (a : EmploymentAccessRecord) : Bool :=
  !a.discriminatesBySex &&
  !a.discriminatesByDisabilityOrHealth &&
  !a.discriminatesByOriginOrMigration &&
  a.societyAssistsFindingWork

/-- Just-wage evaluator (`CCC 2434`): bilateral consent never suffices alone. -/
structure WageAgreementCase where
  partiesAgreed : Bool
  coversDignifiedPersonalAndFamilyLivelihood : Bool
  reflectsRoleAndProductivity : Bool
  respectsEnterpriseViability : Bool
  respectsCommonGood : Bool
  deriving DecidableEq, Repr, BEq

def isJustWage (w : WageAgreementCase) : Bool :=
  w.coversDignifiedPersonalAndFamilyLivelihood &&
  w.reflectsRoleAndProductivity &&
  w.respectsEnterpriseViability &&
  w.respectsCommonGood

/-- Mutual consent between employer and worker is insufficient to justify an unfair wage (`CCC 2434`). -/
theorem mere_mutual_consent_insufficient_for_just_wage (w : WageAgreementCase)
    (hagree : w.partiesAgreed = true)
    (hlack : w.coversDignifiedPersonalAndFamilyLivelihood = false ∨
             w.reflectsRoleAndProductivity = false ∨
             w.respectsEnterpriseViability = false ∨
             w.respectsCommonGood = false) :
    w.partiesAgreed = true ∧ isJustWage w = false := by
  refine ⟨hagree, ?_⟩
  rcases hlack with h1 | h2 | h3 | h4
  · simp [isJustWage, h1]
  · simp [isJustWage, h2]
  · simp [isJustWage, h3]
  · simp [isJustWage, h4]

/-- Moral legitimacy evaluator for labor strikes (`CCC 2435`). -/
structure StrikeCase where
  unavoidableOrNecessary : Bool
  proportionateBenefitGoal : Bool
  accompaniedByViolence : Bool
  linkedToWorkingConditions : Bool
  contraryToCommonGood : Bool
  deriving DecidableEq, Repr, BEq

inductive StrikeVerdict where
  | morallyLegitimate
  | rejectedUnnecessary
  | rejectedViolentOrImproper
  deriving DecidableEq, Repr, BEq

def evaluateStrike (s : StrikeCase) : StrikeVerdict :=
  if s.accompaniedByViolence || !s.linkedToWorkingConditions || s.contraryToCommonGood then
    .rejectedViolentOrImproper
  else if !s.unavoidableOrNecessary || !s.proportionateBenefitGoal then
    .rejectedUnnecessary
  else .morallyLegitimate

theorem violent_strike_always_rejected (s : StrikeCase)
    (hv : s.accompaniedByViolence = true) :
    evaluateStrike s = .rejectedViolentOrImproper := by
  simp [evaluateStrike, hv]

/-!
@provenance ccc_id=2436 span=0..269 register=R3_DEONTIC
Dedicated formalization of `CCC 2436` (restored *Editio Typica* Sentence 1 on
mandated social-security contributions, plus Sentences 2–3 on unemployment harm
to dignity, life equilibrium, and family stability; `T1-F11-03`).
-/

/-- Combined record for `CCC 2436` social-security obligations and unemployment harm. -/
structure SocialSecurityAndUnemploymentRecord where
  /-- Sentence 1 (*Editio Typica*): contribution mandated by legitimate authority. -/
  requiredByLegitimateAuthority : Bool
  /-- Sentence 1 (*Editio Typica*): whether the mandated contribution is paid. -/
  contributionPaid : Bool
  /-- Sentences 2–3: whether the worker experiences unemployment. -/
  isUnemployed : Bool
  /-- Sentences 2–3: wound to personal dignity. -/
  woundsPersonalDignity : Bool
  /-- Sentences 2–3: threat to equilibrium of personal life. -/
  threatensLifeEquilibrium : Bool
  /-- Sentences 2–3: risks imposed upon the worker's family. -/
  exposesFamilyToRisks : Bool
  /-- Whether the withholding decision is deliberate (for `Kernel.MoralAct` mapping). -/
  isDeliberate : Bool
  deriving DecidableEq, Repr, BEq

inductive SocialSecurityVerdict where
  | notMandated
  | compliantPaid
  | unjustWithholding
  deriving DecidableEq, Repr, BEq

/-- Decidable social-security compliance evaluator (`CCC 2436`, Sentence 1). -/
def evaluateSocialSecurity (r : SocialSecurityAndUnemploymentRecord) : SocialSecurityVerdict :=
  if !r.requiredByLegitimateAuthority then .notMandated
  else if r.contributionPaid then .compliantPaid
  else .unjustWithholding

/-- Predicate identifying the threefold harm profile of unemployment (`CCC 2436`, Sentences 2–3). -/
def hasUnemploymentHarmProfile (r : SocialSecurityAndUnemploymentRecord) : Bool :=
  r.isUnemployed &&
  r.woundsPersonalDignity &&
  r.threatensLifeEquilibrium &&
  r.exposesFamilyToRisks

/-- Withholding mandated social-security contributions is strictly unjust (`CCC 2436` S1). -/
theorem ccc2436_withholding_mandated_social_security_unjust
    (r : SocialSecurityAndUnemploymentRecord)
    (hreq : r.requiredByLegitimateAuthority = true)
    (hunpaid : r.contributionPaid = false) :
    evaluateSocialSecurity r = .unjustWithholding := by
  simp [evaluateSocialSecurity, hreq, hunpaid]

/-- `CCC 2436` social-security withholding maps directly to an evil `Kernel.MoralAct`. -/
def SocialSecurityAndUnemploymentRecord.toMoralAct
    (r : SocialSecurityAndUnemploymentRecord) : MoralAct :=
  let unjust := r.requiredByLegitimateAuthority && !r.contributionPaid
  { isDeliberate := r.isDeliberate
    followedConscienceJudgment := !unjust
    conscience :=
      { attunedToObjectiveOrder := !unjust
        invincibleIgnorance := false
        culpableNegligence := unjust
        followsJudgmentInGoodFaith := !unjust }
    object :=
      { objectLabel :=
          if unjust then "withholdMandatedSocialSecurity" else "payMandatedSocialSecurity"
        conformsToTrueGood := !unjust
        intrinsicallyEvil := unjust
        intrinsicallyDisordered := unjust }
    intention :=
      { voluntary :=
          { isDeliberate := r.isDeliberate
            primaryEnd :=
              { targetLabel := "managePayrollObligations"
                conformsToTrueGood := !unjust
                orderedToUltimateEnd := !unjust
                isIntrinsicallyEvil := false }
            secondaryEnds := []
            directedToEcclesialAct := false } }
    circumstances := [] }

theorem ccc2436_toMoralAct_withholding_is_evil
    (r : SocialSecurityAndUnemploymentRecord)
    (hdelib : r.isDeliberate = true)
    (hreq : r.requiredByLegitimateAuthority = true)
    (hunpaid : r.contributionPaid = false) :
    r.toMoralAct.evaluateObjective = .morallyEvil := by
  have hdis : r.toMoralAct.object.isIntrinsicallyDisordered = true := by
    simp [SocialSecurityAndUnemploymentRecord.toMoralAct,
      MoralObject.isIntrinsicallyDisordered, hreq, hunpaid]
  exact intrinsic_evil_object_never_good r.toMoralAct hdelib hdis

theorem ccc2436_links_socialJustice_justWage (sj : SocialJusticePrinciples)
    (hcanon : sj.isCanonical = true) :
    sj.justWageOwedInJustice = true ∧
    sj.subsidiarityProtectsLowerCommunities = true := by
  have h := socialJustice_justWage_and_subsidiarity sj hcanon
  exact ⟨h.1, h.2.1⟩

/-! ### 7. International Solidarity, Laity & Love for the Poor (`CCC 2437..2449`) -/

/-!
@provenance ccc_id=2437 span=0..260 register=R3_DEONTIC
@provenance ccc_id=2438 span=0..666 register=R3_DEONTIC
@provenance ccc_id=2439 span=0..371 register=R3_DEONTIC
@provenance ccc_id=2440 span=0..673 register=R3_DEONTIC
@provenance ccc_id=2441 span=0..355 register=R3_DEONTIC
@provenance ccc_id=2442 span=0..587 register=R3_DEONTIC
@provenance ccc_id=2443 span=0..398 register=R3_DEONTIC
@provenance ccc_id=2444 span=0..402 register=R3_DEONTIC
@provenance ccc_id=2445 span=0..738 register=R3_DEONTIC
@provenance ccc_id=2446 span=0..478 register=R3_DEONTIC
@provenance ccc_id=2447 span=0..945 register=R3_DEONTIC
@provenance ccc_id=2448 span=0..747 register=R1_ONTOLOGY
@provenance ccc_id=2449 span=0..1030 register=R3_DEONTIC
-/

/-- Global inequality, institutional reform, and integral development profile (`CCC 2437..2441`). -/
structure GlobalDevelopmentCase where
  hasInternationalResourceGap : Bool
  reformsPerverseMechanisms : Bool
  eliminatesUsuryUnfairTradeArmsRace : Bool
  richNationUsedUnfairlyPaidResources : Bool
  dischargesSolidarityAndCharity : Bool
  dischargesStrictJusticeReparation : Bool
  providesEmergencyDirectAid : Bool
  reformsInternationalInstitutions : Bool
  supportsAgriculturalPoor : Bool
  fostersOpennessToGodAndSelfAwareness : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff rich nation meets both charity/solidarity and strict-justice duties (`CCC 2439`). -/
def meetsRichNationObligation (g : GlobalDevelopmentCase) : Bool :=
  g.dischargesSolidarityAndCharity &&
  (!g.richNationUsedUnfairlyPaidResources || g.dischargesStrictJusticeReparation)

/-- Direct aid alone does not fulfill lasting structural solidarity (`CCC 2440`). -/
def meetsStructuralDevelopmentDuty (g : GlobalDevelopmentCase) : Bool :=
  g.providesEmergencyDirectAid &&
  g.reformsInternationalInstitutions &&
  g.reformsPerverseMechanisms &&
  g.eliminatesUsuryUnfairTradeArmsRace &&
  g.supportsAgriculturalPoor &&
  g.fostersOpennessToGodAndSelfAwareness

theorem direct_aid_alone_insufficient (g : GlobalDevelopmentCase)
    (haid : g.providesEmergencyDirectAid = true)
    (hnoref : g.reformsInternationalInstitutions = false) :
    g.providesEmergencyDirectAid = true ∧ meetsStructuralDevelopmentDuty g = false := by
  exact ⟨haid, by simp [meetsStructuralDevelopmentDuty, hnoref]⟩

theorem unfair_resource_extraction_triggers_strict_justice (g : GlobalDevelopmentCase)
    (hunfair : g.richNationUsedUnfairlyPaidResources = true)
    (hnorep : g.dischargesStrictJusticeReparation = false) :
    meetsRichNationObligation g = false := by
  simp [meetsRichNationObligation, hunfair, hnorep]

/-- Distinction between pastors and lay faithful in political structuring (`CCC 2442`). -/
inductive EcclesialActorRole where
  | pastorOfChurch
  | layFaithful
  deriving DecidableEq, Repr, BEq

theorem ecclesial_actor_roles_distinct :
    EcclesialActorRole.pastorOfChurch ≠ EcclesialActorRole.layFaithful := by
  intro h; cases h

def mayDirectlyStructurePoliticalOrder (role : EcclesialActorRole)
    (seeksCommonGood conformsToGospel : Bool) : Bool :=
  match role with
  | .pastorOfChurch => false
  | .layFaithful => seeksCommonGood && conformsToGospel

theorem pastors_excluded_from_direct_political_structuring (cg gospel : Bool) :
    mayDirectlyStructurePoliticalOrder .pastorOfChurch cg gospel = false := rfl

/-- Dimensions of poverty addressed by Christian charity (`CCC 2444`). -/
inductive PovertyDimension where
  | material
  | cultural
  | religious
  deriving DecidableEq, Repr, BEq

/-- Six spiritual works of mercy (`CCC 2447`). -/
inductive SpiritualWorkOfMercy where
  | instructing
  | advising
  | consoling
  | comforting
  | forgiving
  | bearingWrongsPatiently
  deriving DecidableEq, Repr, BEq

/-- Six corporal works of mercy (`CCC 2447`). -/
inductive CorporalWorkOfMercy where
  | feedingHungry
  | shelteringHomeless
  | clothingNaked
  | visitingSick
  | visitingImprisoned
  | buryingDead
  deriving DecidableEq, Repr, BEq

/-- Old Testament legal protections for the poor (`CCC 2449`). -/
inductive OldTestamentPoorMeasure where
  | jubileeDebtForgiveness
  | noInterestOrCollateralRetention
  | tithingObligation
  | dailyPaymentOfLaborer
  | fieldAndVineyardGleaning
  deriving DecidableEq, Repr, BEq

/-- Justice-before-charity evaluation enforcing `CCC 2445..2446`. -/
structure CharityAndJusticeCase where
  aidsPoor : Bool
  hoardsRichesSelfishly : Bool
  withholdsLaborerWages : Bool
  owesDebtOfJustice : Bool
  presentsOwedDebtAsOptionalGift : Bool
  givesAlmsFromSuperfluous : Bool
  deriving DecidableEq, Repr, BEq

def isAuthenticLoveForPoor (c : CharityAndJusticeCase) : Bool :=
  c.aidsPoor &&
  !c.hoardsRichesSelfishly &&
  !c.withholdsLaborerWages &&
  (!c.owesDebtOfJustice || !c.presentsOwedDebtAsOptionalGift) &&
  c.givesAlmsFromSuperfluous

theorem owed_justice_debt_not_optional_charity (c : CharityAndJusticeCase)
    (howes : c.owesDebtOfJustice = true)
    (hmask : c.presentsOwedDebtAsOptionalGift = true) :
    isAuthenticLoveForPoor c = false := by
  simp [isAuthenticLoveForPoor, howes, hmask]

/-- `R1_ONTOLOGY` link for `CCC 2448`: human misery as sign of inherited frailty
    from Original Sin, eliciting Christ's compassion and Church preferential love. -/
structure HumanMiseryOntologyLink where
  originalSin : OriginalSinTransmission
  miserySignalsInheritedFrailty : Bool
  christIdentifiesWithSufferingPoor : Bool
  elicitsPreferentialLoveOfChurch : Bool
  remainsIndispensableAlways : Bool

theorem misery_ontology_preserves_nature_goodness (h : HumanMiseryOntologyLink)
    (hcanon : h.originalSin.isCanonical = true) :
    h.originalSin.sinMode = .contractedOriginalState ∧
    h.originalSin.createdNatureRemainsGood = true := by
  have hd := originalSin_distinct_from_personal_sin h.originalSin hcanon
  have hp := originalSin_privation_preserves_nature_goodness h.originalSin hcanon
  exact ⟨hd.1, hp.2.1⟩

/-! ### 8. *In Brief* Block `B67` (`CCC 2450..2462`) & Explicit Bridge Premises -/

/-!
@provenance ccc_id=2450 span=0..141 register=R3_DEONTIC
@provenance ccc_id=2451 span=0..137 register=R3_DEONTIC
@provenance ccc_id=2452 span=0..144 register=R3_DEONTIC
@provenance ccc_id=2453 span=0..123 register=R3_DEONTIC
@provenance ccc_id=2454 span=0..207 register=R3_DEONTIC
@provenance ccc_id=2455 span=0..177 register=R3_DEONTIC
@provenance ccc_id=2456 span=0..201 register=R3_DEONTIC
@provenance ccc_id=2457 span=0..135 register=R3_DEONTIC
@provenance ccc_id=2458 span=0..264 register=R3_DEONTIC
@provenance ccc_id=2459 span=0..247 register=R3_DEONTIC
@provenance ccc_id=2460 span=0..186 register=R3_DEONTIC
@provenance ccc_id=2461 span=0..158 register=R3_DEONTIC
@provenance ccc_id=2462 span=0..104 register=R3_DEONTIC
-/

/-- Explicit unstated bridge hypotheses connecting Body paragraphs (`2401..2449`)
    to *In Brief* summary propositions (`2450..2462`) without silent smuggled axioms. -/
structure InBriefB67Bridges where
  bridge2450_kingdomExclusion : Prop
  bridge2451_administrationScope : Prop
  bridge2452_destinationRetention : Prop
  bridge2453_theftDefinitionEq : Prop
  bridge2454_reparationMeansRestitution : Prop
  bridge2455_enslavementCommercialTotalitarian : Prop
  bridge2456_intergenerationalDominion : Prop
  bridge2457_kindnessFromProvidence : Prop
  bridge2458_churchCompetenceToUltimateEnd : Prop
  bridge2459_goodsActuallyReachEveryone : Prop
  bridge2460_workPrimordialValue : Prop
  bridge2461_integralDevelopmentVocation : Prop
  bridge2462_almsgivingJusticePleasingGod : Prop

theorem entails_2450 {B : InBriefB67Bridges} (hbody : ∀ c, classifyAppropriation c = .forbiddenTheft →
    c.againstReasonableOwnerWill = true)
    (hbr : B.bridge2450_kingdomExclusion) :
    B.bridge2450_kingdomExclusion ∧
    (∀ c, classifyAppropriation c = .forbiddenTheft → c.againstReasonableOwnerWill = true) :=
  ⟨hbr, hbody⟩

theorem entails_2451 {B : InBriefB67Bridges} {d : SeventhPreceptDirective}
    (hsound : d.isSound = true) (hbr : B.bridge2451_administrationScope) :
    d.commandsJusticeAndCharity = true ∧ B.bridge2451_administrationScope := by
  simp only [SeventhPreceptDirective.isSound, Bool.and_eq_true] at hsound
  exact ⟨hsound.1.1.1.2, hbr⟩

theorem entails_2452 {B : InBriefB67Bridges} (sj : SocialJusticePrinciples)
    (hbr : B.bridge2452_destinationRetention) :
    sj.propertyMode ≠ .absolutePropertyUnbounded ∧ B.bridge2452_destinationRetention :=
  ⟨(socialJustice_blocks_absolute_property_and_collectivism sj).1, hbr⟩

theorem entails_2453 {B : InBriefB67Bridges} {c : AppropriationCase}
    (hft : classifyAppropriation c = .forbiddenTheft)
    (hbr : B.bridge2453_theftDefinitionEq) :
    c.takesAnotherProperty = true ∧ c.consentCanBePresumed = false ∧ B.bridge2453_theftDefinitionEq := by
  unfold classifyAppropriation at hft
  cases ht : c.takesAnotherProperty <;>
  cases hc : c.consentCanBePresumed <;>
  simp [ht, hc] at hft ⊢
  exact hbr

theorem entails_2454 {B : InBriefB67Bridges} {r : RestitutionRecord}
    (hrole : r.role = .directTaker)
    (hbr : B.bridge2454_reparationMeansRestitution) :
    r.amountDue = r.principalUnits + r.lostLegitimateProfitUnits ∧
    B.bridge2454_reparationMeansRestitution :=
  ⟨(direct_taker_owes_full_with_lost_profit r hrole).1, hbr⟩

theorem entails_2455 {B : InBriefB67Bridges} {h : HumanTreatmentCase}
    (hdelib : h.isDeliberate = true)
    (hcomm : h.purpose = .commercial ∨ h.purpose = .totalitarian)
    (hbr : B.bridge2455_enslavementCommercialTotalitarian) :
    h.toMoralAct.evaluateObjective = .morallyEvil ∧
    B.bridge2455_enslavementCommercialTotalitarian := by
  have hne : h.purpose ≠ .noneRespectsDignity := by
    rcases hcomm with h1 | h2
    · simp [h1]
    · simp [h2]
  exact ⟨enslavement_intrinsically_evil_regardless_of_end h hdelib (Or.inr (Or.inr hne)), hbr⟩

theorem entails_2456 {B : InBriefB67Bridges} {r : ResourceStewardshipCase}
    (hperm : r.isPermissible = true)
    (hbr : B.bridge2456_intergenerationalDominion) :
    r.respectsMoralImperatives = true ∧ r.protectsFutureGenerations = true ∧
    B.bridge2456_intergenerationalDominion := by
  simp only [ResourceStewardshipCase.isPermissible, Bool.and_eq_true] at hperm
  exact ⟨hperm.1.1.1, hperm.1.2, hbr⟩

theorem entails_2457 {B : InBriefB67Bridges} {a : AnimalUseCase}
    (hfood : a.purpose = .food)
    (hbr : B.bridge2457_kindnessFromProvidence) :
    evaluateAnimalUse a = .legitimateStewardship ∧ B.bridge2457_kindnessFromProvidence :=
  ⟨by simp [evaluateAnimalUse, hfood], hbr⟩

theorem entails_2458 {B : InBriefB67Bridges}
    (hrights : Bool) (hsoul : Bool)
    (htrig : hrights = true ∨ hsoul = true)
    (hbr : B.bridge2458_churchCompetenceToUltimateEnd) :
    churchJudgesEconomicMatter hrights hsoul = true ∧
    B.bridge2458_churchCompetenceToUltimateEnd := by
  rcases htrig with h1 | h2
  · simp [churchJudgesEconomicMatter, h1, hbr]
  · simp [churchJudgesEconomicMatter, h2, hbr]

theorem entails_2459 {B : InBriefB67Bridges} {e : EconomicSystemProfile}
    (hgood : evaluateEconomicSystem e = .commendedOrderedEconomy)
    (hbr : B.bridge2459_goodsActuallyReachEveryone) :
    e.orderedToWholePersonAndCommunity = true ∧ B.bridge2459_goodsActuallyReachEveryone :=
  ⟨(growth_requires_service_to_person e hgood).1, hbr⟩

theorem entails_2460 {B : InBriefB67Bridges} {w : HumanWorkProfile}
    (hc : w.isCanonical = true)
    (hbr : B.bridge2460_workPrimordialValue) :
    w.workForManNotManForWork = true ∧ w.redemptiveWhenUnitedToChrist = true ∧
    B.bridge2460_workPrimordialValue := by
  simp only [HumanWorkProfile.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.2, hc.1.1.2, hbr⟩

theorem entails_2461 {B : InBriefB67Bridges} {g : GlobalDevelopmentCase}
    (hdev : meetsStructuralDevelopmentDuty g = true)
    (hbr : B.bridge2461_integralDevelopmentVocation) :
    g.fostersOpennessToGodAndSelfAwareness = true ∧ B.bridge2461_integralDevelopmentVocation := by
  simp only [meetsStructuralDevelopmentDuty, Bool.and_eq_true] at hdev
  exact ⟨hdev.2, hbr⟩

theorem entails_2462 {B : InBriefB67Bridges} {c : CharityAndJusticeCase}
    (hlove : isAuthenticLoveForPoor c = true)
    (hbr : B.bridge2462_almsgivingJusticePleasingGod) :
    c.givesAlmsFromSuperfluous = true ∧ B.bridge2462_almsgivingJusticePleasingGod := by
  simp only [isAuthenticLoveForPoor, Bool.and_eq_true] at hlove
  exact ⟨hlove.2, hbr⟩

/-! ### 9. Constructive Non-Degenerate Witnesses (`@non_trivial_witness`) -/

def sampleLegitimateProperty : PropertyClaimInput :=
  { permitsPrivateOwnership := true
    acquiredJustly := true
    subordinatedToUniversalDestination := true
    orderedToFamilyAndOthersBenefit := true
    productiveGoodsServeBroadGood := true
    consumptiveUseModeratedForNeedy := true
    subjectToCommonGoodRegulation := true }

def sampleAbsoluteProperty : PropertyClaimInput :=
  { sampleLegitimateProperty with subjectToCommonGoodRegulation := false }

def sampleCollectivistProperty : PropertyClaimInput :=
  { sampleLegitimateProperty with permitsPrivateOwnership := false }

def sampleTheftCase : AppropriationCase :=
  { takesAnotherProperty := true
    againstReasonableOwnerWill := true
    consentCanBePresumed := false
    obviousUrgentEssentialNeed := false
    noOtherWayToMeetSurvivalNeed := false
    permittedByCivilLaw := false }

def sampleNecessityCase : AppropriationCase :=
  { takesAnotherProperty := true
    againstReasonableOwnerWill := true
    consentCanBePresumed := false
    obviousUrgentEssentialNeed := true
    noOtherWayToMeetSurvivalNeed := true
    permittedByCivilLaw := false }

def sampleOrderedEconomy : EconomicSystemProfile :=
  { socialRelationsPurelyEconomic := false
    profitExclusiveNormOrEnd := false
    subordinatesRightsToCollective := false
    reducesPersonsToProfitMeans := false
    totalitarianAtheisticCollectivism := false
    absoluteMarketLawOverLabor := false
    solelyCentralPlanning := false
    solelyUnregulatedMarket := false
    reasonableCommonGoodRegulation := true
    orderedToWholePersonAndCommunity := true
    withinMoralOrder := true }

def sampleCollectivistEconomy : EconomicSystemProfile :=
  { sampleOrderedEconomy with totalitarianAtheisticCollectivism := true }

def sampleUnbridledMarketEconomy : EconomicSystemProfile :=
  { sampleOrderedEconomy with absoluteMarketLawOverLabor := true }

def sampleSocialSecurityCompliant : SocialSecurityAndUnemploymentRecord :=
  { requiredByLegitimateAuthority := true
    contributionPaid := true
    isUnemployed := false
    woundsPersonalDignity := false
    threatensLifeEquilibrium := false
    exposesFamilyToRisks := false
    isDeliberate := true }

def sampleSocialSecurityUnjust : SocialSecurityAndUnemploymentRecord :=
  { requiredByLegitimateAuthority := true
    contributionPaid := false
    isUnemployed := true
    woundsPersonalDignity := true
    threatensLifeEquilibrium := true
    exposesFamilyToRisks := true
    isDeliberate := true }

/--
@non_trivial_witness
Proves concrete multi-element separation across property regimes, theft vs.
necessity, economic systems, and `CCC 2436` social-security compliance vs.
unjust withholding with unemployment harm.
-/
theorem seventh_commandment_non_trivial_witness :
    evaluatePropertyClaim sampleLegitimateProperty ≠ evaluatePropertyClaim sampleAbsoluteProperty ∧
    evaluatePropertyClaim sampleLegitimateProperty ≠ evaluatePropertyClaim sampleCollectivistProperty ∧
    classifyAppropriation sampleTheftCase ≠ classifyAppropriation sampleNecessityCase ∧
    evaluateEconomicSystem sampleOrderedEconomy ≠ evaluateEconomicSystem sampleCollectivistEconomy ∧
    evaluateEconomicSystem sampleOrderedEconomy ≠ evaluateEconomicSystem sampleUnbridledMarketEconomy ∧
    evaluateSocialSecurity sampleSocialSecurityCompliant = .compliantPaid ∧
    evaluateSocialSecurity sampleSocialSecurityUnjust = .unjustWithholding ∧
    hasUnemploymentHarmProfile sampleSocialSecurityUnjust = true ∧
    sampleSocialSecurityUnjust.toMoralAct.evaluateObjective = .morallyEvil := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, ?_⟩
  exact ccc2436_toMoralAct_withholding_is_evil sampleSocialSecurityUnjust rfl rfl rfl

/--
@non_trivial_witness
Proves non-degenerate separation of justice species, ecclesial roles, pastoral
anchors (`2416` vs. `2463`), and `CCC 2434` consent insufficiency.
-/
theorem seventh_commandment_institutional_witness :
    JusticeSpecies.commutative ≠ JusticeSpecies.legal ∧
    JusticeSpecies.legal ≠ JusticeSpecies.distributive ∧
    EcclesialActorRole.pastorOfChurch ≠ EcclesialActorRole.layFaithful ∧
    pastoralAnchor_2416.node.cccId ≠ pastoralAnchor_2463.node.cccId ∧
    isJustWage
      { partiesAgreed := true
        coversDignifiedPersonalAndFamilyLivelihood := false
        reflectsRoleAndProductivity := true
        respectsEnterpriseViability := true
        respectsCommonGood := true } = false := by
  refine ⟨justice_species_pairwise_distinct.1,
          justice_species_pairwise_distinct.2.1,
          ecclesial_actor_roles_distinct,
          pastoral_anchors_distinct.1,
          by decide⟩

end FormalCCC.BlindB.Pillar3.SeventhCommandment
