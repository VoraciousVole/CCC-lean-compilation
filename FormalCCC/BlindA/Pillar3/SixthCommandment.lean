import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap

/-!
Track-A (`BlindA`) formalization of Pillar 3, Cluster `P3_22_SixthCommandment`
(`CCC 2331..2400`, 70 paragraphs: `R1=6, R2=3, R3=58, R4=3`, *In Brief* `B66:2392..2400`).

Covers:
1. Male and female *imago Dei*, sexuality in body-soul unity, equality, complementarity, and Christ's renewal (`CCC 2331..2336`).
2. Vocation to chastity, personal integration, self-mastery, temperance, grace, friendship, and states of life (`CCC 2337..2350`).
3. Offenses against chastity, objective disorder vs. subjective imputability, and inclination-vs-act separation (`CCC 2351..2359`).
4. Conjugal love, twofold end, sacramental fidelity, and indissoluble covenant (`CCC 2360..2365`).
5. Fecundity, responsible parenthood, birth regulation, reproductive ethics, and pastoral anchors (`CCC 2366..2379`).
6. Offenses against the dignity of marriage: adultery, divorce, polygamy, incest, abuse, free union, trial marriage (`CCC 2380..2391`).
7. *In Brief* block `B66` (`CCC 2392..2400`) with explicitly isolated bridge premises and structural invariants.

Strict epistemic silo: Track A imports only `FormalCCC.Kernel.*` and `FormalCCC.Structure.*`.
All comments, labels, and docstrings are original paraphrases with no copied source passages.
-/

namespace FormalCCC.BlindA.Pillar3.SixthCommandment

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ### Helper Nodes and Structural Slices (`CCC 2331..2400`) -/

/-- Exact slice of the 70 `ParagraphNode` records for `P3_22_SixthCommandment`. -/
def sixthCmdNodes : List ParagraphNode :=
  (p3Chunk12.drop 40) ++ p3Chunk13 ++ (p3Chunk14.take 10)

/-- Lookup helper for `CCC 2331` (`R1_ONTOLOGY`) inside `p3Chunk12`. -/
def node2331 : ParagraphNode :=
  p3Chunk12[40]'(by decide)

/-- Lookup helper for `CCC 2332` (hub, `R1_ONTOLOGY`) inside `p3Chunk12`. -/
def node2332 : ParagraphNode :=
  p3Chunk12[41]'(by decide)

/-- Lookup helper for `CCC 2335` (`R1_ONTOLOGY`, secondary `R2, R3`) inside `p3Chunk12`. -/
def node2335 : ParagraphNode :=
  p3Chunk12[44]'(by decide)

/-- Lookup helper for `CCC 2336` (`R3_DEONTIC`, xref `1614`) inside `p3Chunk12`. -/
def node2336 : ParagraphNode :=
  p3Chunk12[45]'(by decide)

/-- Lookup helper for `CCC 2354` (`R3_DEONTIC`, xref `2523`) inside `p3Chunk13`. -/
def node2354 : ParagraphNode :=
  p3Chunk13[13]'(by decide)

/-- Lookup helper for `CCC 2356` (`R3_DEONTIC`, xrefs `1756, 2297, 2388`) inside `p3Chunk13`. -/
def node2356 : ParagraphNode :=
  p3Chunk13[15]'(by decide)

/-- Lookup helper for `CCC 2364` (`R3_DEONTIC`, 5 margin xrefs) inside `p3Chunk13`. -/
def node2364 : ParagraphNode :=
  p3Chunk13[23]'(by decide)

/-- Lookup helper for `CCC 2365` (top hub, `R2_SACRAMENTAL`) inside `p3Chunk13`. -/
def node2365 : ParagraphNode :=
  p3Chunk13[24]'(by decide)

/-- Lookup helper for `CCC 2366` (`R3_DEONTIC`, secondary `R2, R1`) inside `p3Chunk13`. -/
def node2366 : ParagraphNode :=
  p3Chunk13[25]'(by decide)

/-- Lookup helper for `CCC 2373` (`R4_PASTORAL`, council footnote) inside `p3Chunk13`. -/
def node2373 : ParagraphNode :=
  p3Chunk13[32]'(by decide)

/-- Lookup helper for `CCC 2374` (`R4_PASTORAL`, Scripture footnotes, xref `1654`) inside `p3Chunk13`. -/
def node2374 : ParagraphNode :=
  p3Chunk13[33]'(by decide)

/-- Lookup helper for `CCC 2379` (`R4_PASTORAL`) inside `p3Chunk13`. -/
def node2379 : ParagraphNode :=
  p3Chunk13[38]'(by decide)

/-- Lookup helper for `CCC 2382` (`R2_SACRAMENTAL`, xref `1614`) inside `p3Chunk13`. -/
def node2382 : ParagraphNode :=
  p3Chunk13[41]'(by decide)

/-- Lookup helper for `CCC 2383` (`R3_DEONTIC`, xref `1649`) inside `p3Chunk13`. -/
def node2383 : ParagraphNode :=
  p3Chunk13[42]'(by decide)

/-- Lookup helper for `CCC 2384` (`R3_DEONTIC`, xref `1650`) inside `p3Chunk13`. -/
def node2384 : ParagraphNode :=
  p3Chunk13[43]'(by decide)

/-- Lookup helper for `CCC 2386` (`R3_DEONTIC`, xref `1640`) inside `p3Chunk13`. -/
def node2386 : ParagraphNode :=
  p3Chunk13[45]'(by decide)

/-- Lookup helper for `CCC 2387` (`R3_DEONTIC`, xref `1610`) inside `p3Chunk13`. -/
def node2387 : ParagraphNode :=
  p3Chunk13[46]'(by decide)

/-- Lookup helper for `CCC 2388` (`R3_DEONTIC`, xrefs `2207, 2356`) inside `p3Chunk13`. -/
def node2388 : ParagraphNode :=
  p3Chunk13[47]'(by decide)

/-- Lookup helper for `CCC 2390` (`R3_DEONTIC`, xrefs `1385, 1631, 2353`) inside `p3Chunk13`. -/
def node2390 : ParagraphNode :=
  p3Chunk13[49]'(by decide)

/-- Lookup helper for `CCC 2391` (`R3_DEONTIC`, xref `2364`) inside `p3Chunk14`. -/
def node2391 : ParagraphNode :=
  p3Chunk14[0]'(by decide)

/-- Lookup helper for `CCC 2392` (`R1_ONTOLOGY`, *In Brief* start) inside `p3Chunk14`. -/
def node2392 : ParagraphNode :=
  p3Chunk14[1]'(by decide)

/-- Lookup helper for `CCC 2398` (`R3_DEONTIC`, secondary `R1, R2`) inside `p3Chunk14`. -/
def node2398 : ParagraphNode :=
  p3Chunk14[7]'(by decide)

/-- Lookup helper for `CCC 2400` (`R3_DEONTIC`, *In Brief* end) inside `p3Chunk14`. -/
def node2400 : ParagraphNode :=
  p3Chunk14[9]'(by decide)

theorem sixthCmdNodes_length : sixthCmdNodes.length = 70 := rfl

theorem sixthCmdNodes_consecutive : isConsecutiveFrom 2331 sixthCmdNodes = true := by
  decide

theorem sixthCmd_register_counts :
    sixthCmdNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 6 ∧
    sixthCmdNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 3 ∧
    sixthCmdNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 58 ∧
    sixthCmdNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 3 := by
  decide

theorem sixthCmd_secondary_register_counts :
    (sixthCmdNodes.flatMap (·.secondaryRegisters)).countP (· == .R1_ONTOLOGY) = 10 ∧
    (sixthCmdNodes.flatMap (·.secondaryRegisters)).countP (· == .R2_SACRAMENTAL) = 20 ∧
    (sixthCmdNodes.flatMap (·.secondaryRegisters)).countP (· == .R3_DEONTIC) = 10 ∧
    (sixthCmdNodes.flatMap (·.secondaryRegisters)).countP (· == .R4_PASTORAL) = 7 := by
  decide

theorem sixthCmd_margin_cross_refs_total :
    (sixthCmdNodes.map (fun n => n.marginCrossRefs.length)).sum = 66 := by
  decide

theorem inBriefBlock_66_counts :
    blockValid inBriefBlock_66 = true ∧
    inBriefBlock_66.inBriefIds.length = 9 ∧
    inBriefBlock_66.bodyIds.length = 61 ∧
    inBriefBlock_66.isCrossArticle = false := by
  refine ⟨inBriefBlock_66_valid, rfl, rfl, rfl⟩

theorem sixthCmd_key_node_metadata :
    node2331.marginCrossRefs = [1604, 369, 370, 371, 372, 373] ∧
    node2332.marginCrossRefs = [362] ∧
    node2335.secondaryRegisters = [.R2_SACRAMENTAL, .R3_DEONTIC] ∧
    node2336.marginCrossRefs = [1614] ∧
    node2354.marginCrossRefs = [2523] ∧
    node2356.marginCrossRefs = [1756, 2297, 2388] ∧
    node2364.marginCrossRefs = [1603, 1615, 1646, 1647, 1648] ∧
    node2365.marginCrossRefs = [1640] ∧
    node2365.secondaryRegisters = [.R3_DEONTIC, .R4_PASTORAL] ∧
    node2366.secondaryRegisters = [.R2_SACRAMENTAL, .R1_ONTOLOGY] ∧
    node2374.marginCrossRefs = [1654] ∧
    node2382.marginCrossRefs = [1614] ∧
    node2383.marginCrossRefs = [1649] ∧
    node2384.marginCrossRefs = [1650] ∧
    node2386.marginCrossRefs = [1640] ∧
    node2387.marginCrossRefs = [1610] ∧
    node2388.marginCrossRefs = [2207, 2356] ∧
    node2390.marginCrossRefs = [1385, 1631, 2353] ∧
    node2391.marginCrossRefs = [2364] ∧
    node2398.secondaryRegisters = [.R1_ONTOLOGY, .R2_SACRAMENTAL] := by
  decide

/-!
### 1. Male and Female Anthropological Foundation (`CCC 2331..2336`)
@provenance ccc_id=2331 span=0..532 register=R1_ONTOLOGY
@provenance ccc_id=2332 span=0..242 register=R1_ONTOLOGY
@provenance ccc_id=2333 span=0..372 register=R3_DEONTIC
@provenance ccc_id=2334 span=0..203 register=R1_ONTOLOGY
@provenance ccc_id=2335 span=0..379 register=R1_ONTOLOGY
@provenance ccc_id=2336 span=0..475 register=R3_DEONTIC
-/

/-- Created human sexual differentiation ordered to mutual communion. -/
inductive BiologicalSex where
  | male
  | female
  deriving DecidableEq, Repr, BEq

/-- Dimensions along which man and woman exhibit mutual complementarity. -/
inductive SexualComplementarityAspect where
  | physical
  | moral
  | spiritual
  deriving DecidableEq, Repr, BEq

/-- Distinctness between male and female created modes. -/
theorem biologicalSex_distinct : BiologicalSex.male ≠ BiologicalSex.female := by
  intro h; cases h

/-- Anthropological and covenantal grounding of the sixth commandment. -/
structure MaleAndFemaleFoundation where
  creator : CreatorDomain
  creature : CreatureDomain
  humanNature : CompositeHumanNature
  preceptPolarity : MoralPreceptPolarity
  godIsPersonalLoveCommunion : Bool
  loveVocationInscribedInHumanity : Bool
  sexualityPervadesBodySoulUnity : Bool
  affectsLoveProcreationAndBonds : Bool
  dutyToAcceptSexualIdentity : Bool
  complementarityPhysicalMoralSpiritual : Bool
  complementarityServesMarriageFamilySociety : Bool
  dignityLevel : BiologicalSex → Nat
  equalPersonalDignity : dignityLevel .male = dignityLevel .female
  imagesDivinePowerAndTendernessDifferently : Bool
  oneFleshUnionImitatesCreatorGenerosity : Bool
  christRestoresCreationPurity : Bool
  sermonCoversInteriorLustfulDesire : Bool
  encompassesTotalHumanSexuality : Bool
  linkedXref2331To1604 : Nat
  linkedXref2332To362 : Nat
  linkedXref2336To1614 : Nat
  xref2331Valid : node2331.marginCrossRefs.contains linkedXref2331To1604 = true
  xref2332Valid : node2332.marginCrossRefs.contains linkedXref2332To362 = true
  xref2336Valid : node2336.marginCrossRefs.contains linkedXref2336To1614 = true

/-- Canonical validity predicate for `MaleAndFemaleFoundation`. -/
def MaleAndFemaleFoundation.isCanonical (f : MaleAndFemaleFoundation) : Bool :=
  f.creator.isInfinite &&
  f.creator.isSimple &&
  f.creator.isEternal &&
  f.creature.isFinite &&
  f.creature.isSexDifferentiated &&
  f.humanNature.isCanonical &&
  f.preceptPolarity.isCanonical &&
  f.godIsPersonalLoveCommunion &&
  f.loveVocationInscribedInHumanity &&
  f.sexualityPervadesBodySoulUnity &&
  f.affectsLoveProcreationAndBonds &&
  f.dutyToAcceptSexualIdentity &&
  f.complementarityPhysicalMoralSpiritual &&
  f.complementarityServesMarriageFamilySociety &&
  (f.dignityLevel .male == f.dignityLevel .female) &&
  f.imagesDivinePowerAndTendernessDifferently &&
  f.oneFleshUnionImitatesCreatorGenerosity &&
  f.christRestoresCreationPurity &&
  f.sermonCoversInteriorLustfulDesire &&
  f.encompassesTotalHumanSexuality

/-- Creator love and finite human sex differentiation inhabit strictly separate ontological domains. -/
theorem maleFemale_creator_ne_creature (f : MaleAndFemaleFoundation) :
    DomainSubject.divine f.creator ≠ DomainSubject.creature f.creature :=
  creator_ne_creature f.creator f.creature

/-- Male and female persons carry identical personal dignity alongside distinct complementarity. -/
theorem maleFemale_equal_dignity_and_body_soul_unity (f : MaleAndFemaleFoundation)
    (hcan : f.isCanonical = true) :
    f.dignityLevel .male = f.dignityLevel .female ∧
    f.humanNature.formsSingleHumanNature = true ∧
    f.humanNature.bodyIsGood = true ∧
    f.imagesDivinePowerAndTendernessDifferently = true := by
  have hhn : f.humanNature.isCanonical = true := by
    simp only [MaleAndFemaleFoundation.isCanonical, Bool.and_eq_true] at hcan
    exact hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have himg : f.imagesDivinePowerAndTendernessDifferently = true := by
    simp only [MaleAndFemaleFoundation.isCanonical, Bool.and_eq_true] at hcan
    exact hcan.1.1.1.1.2
  have hcomp := compositeHumanNature_blocks_substance_dualism_and_traducianism f.humanNature hhn
  exact ⟨f.equalPersonalDignity, hcomp.1, hcomp.2.2.2.2.2.2.1, himg⟩

/-- Christ's reading of the sixth commandment covers both interior desire and the whole realm of sexuality. -/
theorem sixthCmd_encompasses_interior_and_total_sexuality (f : MaleAndFemaleFoundation)
    (hcan : f.isCanonical = true) :
    f.christRestoresCreationPurity = true ∧
    f.sermonCoversInteriorLustfulDesire = true ∧
    f.encompassesTotalHumanSexuality = true := by
  simp only [MaleAndFemaleFoundation.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.2, hcan.1.2, hcan.2⟩

/-!
### 2. The Vocation to Chastity (`CCC 2337..2350`)
@provenance ccc_id=2337 span=0..494 register=R3_DEONTIC
@provenance ccc_id=2338 span=0..247 register=R3_DEONTIC
@provenance ccc_id=2339 span=0..659 register=R3_DEONTIC
@provenance ccc_id=2340 span=0..433 register=R3_DEONTIC
@provenance ccc_id=2341 span=0..147 register=R3_DEONTIC
@provenance ccc_id=2342 span=0..286 register=R3_DEONTIC
@provenance ccc_id=2343 span=0..247 register=R3_DEONTIC
@provenance ccc_id=2344 span=0..363 register=R3_DEONTIC
@provenance ccc_id=2345 span=0..196 register=R3_DEONTIC
@provenance ccc_id=2346 span=0..272 register=R3_DEONTIC
@provenance ccc_id=2347 span=0..465 register=R3_DEONTIC
@provenance ccc_id=2348 span=0..302 register=R3_DEONTIC
@provenance ccc_id=2349 span=0..696 register=R3_DEONTIC
@provenance ccc_id=2350 span=0..358 register=R3_DEONTIC
-/

/-- Particular ecclesial states of life expressing chastity (`CCC 2348..2350`). -/
inductive ChastityStateOfLife where
  | marriedConjugal
  | widowedContinence
  | singleContinence
  | consecratedCelibacyOrVirginity
  | engagedContinence
  deriving DecidableEq, Repr, BEq

/-- Developmental phases in learning self-mastery and chastity (`CCC 2342..2343`). -/
inductive ChastityGrowthStage where
  | imperfectForming
  | temptedStruggle
  | progressingVirtue
  | matureSelfGift
  deriving DecidableEq, Repr, BEq

/-- Mode of exercising chastity according to state of life (`CCC 2349..2350`). -/
def ChastityStateOfLife.reservesConjugalActs : ChastityStateOfLife → Bool
  | .marriedConjugal => false
  | _ => true

/-- Required discipline for each state of life. -/
def ChastityStateOfLife.isValidStateExpression (s : ChastityStateOfLife) : Bool :=
  match s with
  | .marriedConjugal => true
  | .widowedContinence => true
  | .singleContinence => true
  | .consecratedCelibacyOrVirginity => true
  | .engagedContinence => true

/-- Virtue, grace, self-mastery, friendship, and state-of-life framework for chastity. -/
structure VocationToChastity where
  virtueHabit : VirtueHabit
  freedom : HumanFreedom
  cardinalParent : CardinalVirtueKind
  cardinalIsTemperance : cardinalParent = .temperance
  integratesSexualityInPerson : Bool
  integrityOfPersonAndGift : Bool
  rejectsDoubleLifeAndDuplicity : Bool
  apprenticeshipInSelfMastery : Bool
  governsPassionsForInnerPeace : Bool
  baptismalMeansAdopted : Bool
  renewedEffortAllLifeStages : Bool
  lawsOfGrowthThroughFreeDecisions : Bool
  personalAndCulturalTask : Bool
  rightToRespectfulMoralEducation : Bool
  isMoralVirtueAndGraceGift : Bool
  charityIsFormMakingSelfGiftSchool : Bool
  blossomsInDisinterestedFriendship : Bool
  allBaptizedCalledToChastity : Bool
  threeFormsNoneExcluded : ∀ s : ChastityStateOfLife, s.isValidStateExpression = true
  engagedCalledToContinence : Bool
  engagedReserveMaritalExpressions : Bool

/-- Canonical check for `VocationToChastity`. -/
def VocationToChastity.isCanonical (v : VocationToChastity) : Bool :=
  v.virtueHabit.isCanonical &&
  v.freedom.isAuthenticExercise &&
  (v.cardinalParent == .temperance) &&
  v.integratesSexualityInPerson &&
  v.integrityOfPersonAndGift &&
  v.rejectsDoubleLifeAndDuplicity &&
  v.apprenticeshipInSelfMastery &&
  v.governsPassionsForInnerPeace &&
  v.baptismalMeansAdopted &&
  v.renewedEffortAllLifeStages &&
  v.lawsOfGrowthThroughFreeDecisions &&
  v.personalAndCulturalTask &&
  v.rightToRespectfulMoralEducation &&
  v.isMoralVirtueAndGraceGift &&
  v.charityIsFormMakingSelfGiftSchool &&
  v.blossomsInDisinterestedFriendship &&
  v.allBaptizedCalledToChastity &&
  v.engagedCalledToContinence &&
  v.engagedReserveMaritalExpressions

/-- Chastity requires both infused supernatural grace and acquired moral self-mastery under temperance. -/
theorem chastity_requires_temperance_and_grace (v : VocationToChastity)
    (hcan : v.isCanonical = true) :
    v.cardinalParent = .temperance ∧
    v.virtueHabit.originOf v.virtueHabit.theologicalExemplar ≠ .acquiredByHumanEffort ∧
    v.virtueHabit.rootedInSupernaturalLife.isActive = true ∧
    v.isMoralVirtueAndGraceGift = true := by
  have hvh : v.virtueHabit.isCanonical = true := by
    simp only [VocationToChastity.isCanonical, Bool.and_eq_true] at hcan
    exact hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hgift : v.isMoralVirtueAndGraceGift = true := by
    simp only [VocationToChastity.isCanonical, Bool.and_eq_true] at hcan
    exact hcan.1.1.1.1.1.2
  have hact : v.virtueHabit.rootedInSupernaturalLife.isActive = true := by
    simp only [VirtueHabit.isCanonical, Bool.and_eq_true] at hvh
    exact hvh.2
  exact ⟨v.cardinalIsTemperance, virtue_blocks_pelagian_infused_acquisition v.virtueHabit, hact, hgift⟩

/-- Engaged couples remain strictly called to continence reserving marital acts for marriage. -/
theorem engaged_must_reserve_marital_acts (v : VocationToChastity)
    (hcan : v.isCanonical = true) :
    ChastityStateOfLife.engagedContinence.reservesConjugalActs = true ∧
    v.engagedCalledToContinence = true ∧
    v.engagedReserveMaritalExpressions = true := by
  simp only [VocationToChastity.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨rfl, hcan.1.2, hcan.2⟩

/-- Conjugal, widowed, single, and consecrated forms are all valid expressions of chastity. -/
theorem chastity_distinct_states_all_honored (v : VocationToChastity) :
    ChastityStateOfLife.marriedConjugal ≠ ChastityStateOfLife.consecratedCelibacyOrVirginity ∧
    ChastityStateOfLife.marriedConjugal.isValidStateExpression = true ∧
    ChastityStateOfLife.widowedContinence.isValidStateExpression = true ∧
    ChastityStateOfLife.consecratedCelibacyOrVirginity.isValidStateExpression = true := by
  exact ⟨(by intro h; cases h),
    v.threeFormsNoneExcluded .marriedConjugal,
    v.threeFormsNoneExcluded .widowedContinence,
    v.threeFormsNoneExcluded .consecratedCelibacyOrVirginity⟩

/-!
### 3. Offenses Against Chastity (`CCC 2351..2359`)
@provenance ccc_id=2351 span=0..187 register=R3_DEONTIC
@provenance ccc_id=2352 span=0..1014 register=R3_DEONTIC
@provenance ccc_id=2353 span=0..315 register=R3_DEONTIC
@provenance ccc_id=2354 span=0..617 register=R3_DEONTIC
@provenance ccc_id=2355 span=0..604 register=R3_DEONTIC
@provenance ccc_id=2356 span=0..459 register=R3_DEONTIC
@provenance ccc_id=2357 span=0..677 register=R3_DEONTIC
@provenance ccc_id=2358 span=0..509 register=R3_DEONTIC
@provenance ccc_id=2359 span=0..266 register=R3_DEONTIC
-/

/-- Categories of moral offenses against chastity (`CCC 2351..2357`). -/
inductive ChastityOffenseKind where
  | lust
  | masturbation
  | fornication
  | pornography
  | prostitution
  | rape
  | incestChildRape
  | homosexualAct
  deriving DecidableEq, Repr, BEq

/-- Objective classification of a chastity offense separating gravity from subjective attenuation. -/
structure ChastityOffenseProfile where
  kind : ChastityOffenseKind
  isIntrinsicallyDisordered : Bool
  isGraveMatter : Bool
  involvesForceOrViolence : Bool
  involvesScandalAgainstMinors : Bool
  permitsPastoralAttenuationFactor : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical objective profile for each offense category (`CCC 2351..2357`). -/
def profileChastityOffense : ChastityOffenseKind → ChastityOffenseProfile
  | .lust =>
    { kind := .lust, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := false, involvesScandalAgainstMinors := false,
      permitsPastoralAttenuationFactor := true }
  | .masturbation =>
    { kind := .masturbation, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := false, involvesScandalAgainstMinors := false,
      permitsPastoralAttenuationFactor := true }
  | .fornication =>
    { kind := .fornication, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := false, involvesScandalAgainstMinors := false,
      permitsPastoralAttenuationFactor := true }
  | .pornography =>
    { kind := .pornography, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := false, involvesScandalAgainstMinors := false,
      permitsPastoralAttenuationFactor := true }
  | .prostitution =>
    { kind := .prostitution, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := false, involvesScandalAgainstMinors := false,
      permitsPastoralAttenuationFactor := true }
  | .rape =>
    { kind := .rape, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := true, involvesScandalAgainstMinors := false,
      permitsPastoralAttenuationFactor := false }
  | .incestChildRape =>
    { kind := .incestChildRape, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := true, involvesScandalAgainstMinors := true,
      permitsPastoralAttenuationFactor := false }
  | .homosexualAct =>
    { kind := .homosexualAct, isIntrinsicallyDisordered := true, isGraveMatter := true,
      involvesForceOrViolence := false, involvesScandalAgainstMinors := false,
      permitsPastoralAttenuationFactor := true }

/-- Explicit separation between deep-seated inclination and deliberate chosen act (`CCC 2357..2359`). -/
inductive OrientationVsActKind where
  | deepSeatedInclination
  | deliberateHomosexualAct
  deriving DecidableEq, Repr, BEq

/-- Doctrine covering chastity offenses, attenuating factors, and pastoral dignity (`CCC 2351..2359`). -/
structure ChastityOffensesDoctrine where
  sinGravity : SinGravity
  lustAct : MoralAct
  masturbationAct : MoralAct
  rapeAct : MoralAct
  lustDisorderedIsolationFromEnds : Bool
  masturbationIntrinsicallyDisordered : masturbationAct.object.isIntrinsicallyDisordered = true
  masturbationAttenuationAcknowledged : Bool
  fornicationGraveOffenseAndScandalIfYouth : Bool
  pornographyGraveDisplayInjuryAndCivilDuty : Bool
  prostitutionBuyerViolatesBaptismalTemple : Bool
  prostitutionDestitutionBlackmailAttenuates : Bool
  rapeAlwaysIntrinsicallyEvil : rapeAct.object.isIntrinsicallyDisordered = true
  incestChildRapeGraverStill : Bool
  homosexualActsIntrinsicallyDisordered : Bool
  inclinationNeAct : OrientationVsActKind.deepSeatedInclination ≠ OrientationVsActKind.deliberateHomosexualAct
  inclinationObjectivelyDisorderedTrial : Bool
  respectCompassionSensitivityRequired : Bool
  unjustDiscriminationForbidden : Bool
  uniteDifficultiesToCross : Bool
  homosexualPersonsCalledToChastity : Bool
  linkedXref2354To2523 : Nat
  linkedXref2356To1756 : Nat
  linkedXref2356To2297 : Nat
  xref2354Valid : node2354.marginCrossRefs.contains linkedXref2354To2523 = true
  xref2356Valid : node2356.marginCrossRefs.contains linkedXref2356To1756 = true ∧
                  node2356.marginCrossRefs.contains linkedXref2356To2297 = true

/-- Canonical check for `ChastityOffensesDoctrine`. -/
def ChastityOffensesDoctrine.isCanonical (d : ChastityOffensesDoctrine) : Bool :=
  d.sinGravity.isCanonical &&
  d.lustDisorderedIsolationFromEnds &&
  d.masturbationAttenuationAcknowledged &&
  d.fornicationGraveOffenseAndScandalIfYouth &&
  d.pornographyGraveDisplayInjuryAndCivilDuty &&
  d.prostitutionBuyerViolatesBaptismalTemple &&
  d.prostitutionDestitutionBlackmailAttenuates &&
  d.incestChildRapeGraverStill &&
  d.homosexualActsIntrinsicallyDisordered &&
  d.inclinationObjectivelyDisorderedTrial &&
  d.respectCompassionSensitivityRequired &&
  d.unjustDiscriminationForbidden &&
  d.uniteDifficultiesToCross &&
  d.homosexualPersonsCalledToChastity

/-- Deliberate rape is always objectively evil regardless of intent or consequences (`CCC 2356`). -/
theorem rape_always_intrinsically_evil (d : ChastityOffensesDoctrine)
    (hdelib : d.rapeAct.isDeliberate = true) :
    d.rapeAct.evaluateObjective = .morallyEvil ∧
    (profileChastityOffense .rape).involvesForceOrViolence = true ∧
    (profileChastityOffense .incestChildRape).involvesScandalAgainstMinors = true :=
  ⟨intrinsic_evil_object_never_good d.rapeAct hdelib d.rapeAlwaysIntrinsicallyEvil, rfl, rfl⟩

/-- Non-culpable ignorance or attenuation removes/lessens imputability without changing masturbation's objective species. -/
theorem masturbation_objective_vs_subjective_separation (d : ChastityOffensesDoctrine)
    (hdelib : d.masturbationAct.isDeliberate = true)
    (hign : d.masturbationAct.conscience.invincibleIgnorance = true)
    (hnonneg : d.masturbationAct.conscience.culpableNegligence = false) :
    d.masturbationAct.evaluateObjective = .morallyEvil ∧
    d.masturbationAct.evaluateSubjectiveCulpability = .nonImputable :=
  invincible_ignorance_separates_objective_from_subjective
    d.masturbationAct hdelib d.masturbationIntrinsicallyDisordered hign hnonneg

/-- Unjust discrimination is excluded while distinguishing inclination from chosen acts (`CCC 2357..2359`). -/
theorem homosexual_inclination_vs_act_and_dignity (d : ChastityOffensesDoctrine)
    (hcan : d.isCanonical = true) :
    OrientationVsActKind.deepSeatedInclination ≠ OrientationVsActKind.deliberateHomosexualAct ∧
    d.homosexualActsIntrinsicallyDisordered = true ∧
    d.respectCompassionSensitivityRequired = true ∧
    d.unjustDiscriminationForbidden = true ∧
    d.homosexualPersonsCalledToChastity = true := by
  simp only [ChastityOffensesDoctrine.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨d.inclinationNeAct, hcan.1.1.1.1.1.2, hcan.1.1.1.2, hcan.1.1.2, hcan.2⟩

/-- Every enumerated offense carries grave matter and intrinsic disorder in the objective order. -/
theorem all_chastity_offenses_intrinsically_disordered (k : ChastityOffenseKind) :
    (profileChastityOffense k).isIntrinsicallyDisordered = true ∧
    (profileChastityOffense k).isGraveMatter = true := by
  cases k <;> exact ⟨rfl, rfl⟩

/-!
### 4. The Love of Husband and Wife (`CCC 2360..2365`)
@provenance ccc_id=2360 span=0..231 register=R2_SACRAMENTAL
@provenance ccc_id=2361 span=0..1123 register=R3_DEONTIC
@provenance ccc_id=2362 span=0..652 register=R3_DEONTIC
@provenance ccc_id=2363 span=0..400 register=R3_DEONTIC
@provenance ccc_id=2364 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2365 span=0..709 register=R2_SACRAMENTAL
-/

/-- The two inseparable intrinsic ends of marriage (`CCC 2363`). -/
inductive MarriageEndKind where
  | goodOfSpousesUnitive
  | transmissionOfLifeProcreative
  deriving DecidableEq, Repr, BEq

/-- Conjugal love, twofold end, and sacramental fidelity covenant (`CCC 2360..2365`). -/
structure ConjugalLoveDoctrine where
  covenant : MatrimonialCovenant
  sexualityOrderedToConjugalLove : Bool
  physicalIntimacyPledgeOfSpiritualCommunion : Bool
  notMerelyBiologicalTotalSelfGift : Bool
  maritalActsNobleAndHonorable : Bool
  creatorWilledJoyAndPleasure : Bool
  pleasureWithinJustModeration : Bool
  unitiveEndPresent : Bool
  procreativeEndPresent : Bool
  twofoldEndsInseparable : Bool
  rootedInIrrevocablePersonalConsent : Bool
  oneFleshUniqueIndissoluble : Bool
  fidelityMirrorsGodAndChristChurch : Bool
  linkedXref2364To1646 : Nat
  linkedXref2365To1640 : Nat
  xref2364Valid : node2364.marginCrossRefs.contains linkedXref2364To1646 = true
  xref2365Valid : node2365.marginCrossRefs.contains linkedXref2365To1640 = true

/-- Canonical check for `ConjugalLoveDoctrine`. -/
def ConjugalLoveDoctrine.isCanonical (c : ConjugalLoveDoctrine) : Bool :=
  c.covenant.isAbsolutelyIndissoluble &&
  c.sexualityOrderedToConjugalLove &&
  c.physicalIntimacyPledgeOfSpiritualCommunion &&
  c.notMerelyBiologicalTotalSelfGift &&
  c.maritalActsNobleAndHonorable &&
  c.creatorWilledJoyAndPleasure &&
  c.pleasureWithinJustModeration &&
  c.unitiveEndPresent &&
  c.procreativeEndPresent &&
  c.twofoldEndsInseparable &&
  c.rootedInIrrevocablePersonalConsent &&
  c.oneFleshUniqueIndissoluble &&
  c.fidelityMirrorsGodAndChristChurch

/-- Canonical conjugal love derives unity, fidelity, fecundity, and indissolubility from `MatrimonialCovenant`. -/
theorem conjugal_covenant_indissoluble_and_twofold (c : ConjugalLoveDoctrine)
    (hcan : c.isCanonical = true) :
    c.covenant.unityMonogamous = true ∧
    c.covenant.conjugalFidelity = true ∧
    c.covenant.opennessToFecundity = true ∧
    c.unitiveEndPresent = true ∧
    c.procreativeEndPresent = true ∧
    c.twofoldEndsInseparable = true := by
  simp only [ConjugalLoveDoctrine.isCanonical, Bool.and_eq_true] at hcan
  have hind := ratified_consummated_marriage_indissoluble hcan.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨hind.2.1, hind.2.2.1, hind.2.2.2.1, hcan.1.1.1.1.1.2, hcan.1.1.1.1.2, hcan.1.1.1.2⟩

/-- Lacking free informed consent prevents a valid marriage covenant from arising (`CCC 2364, 1626..1628`). -/
theorem conjugal_consent_required (c : ConjugalLoveDoctrine)
    (hno : c.covenant.freeInformedConsent = false) :
    c.covenant.isValidMarriage = false :=
  matrimony_consent_essential c.covenant hno

/-- The two ends of marriage are distinct yet inseparable. -/
theorem marriage_ends_distinct :
    MarriageEndKind.goodOfSpousesUnitive ≠ MarriageEndKind.transmissionOfLifeProcreative := by
  intro h; cases h

/-!
### 5. Fecundity, Responsible Parenthood & Pastoral Anchors (`CCC 2366..2379`)
@provenance ccc_id=2366 span=0..732 register=R3_DEONTIC
@provenance ccc_id=2367 span=0..406 register=R3_DEONTIC
@provenance ccc_id=2368 span=0..909 register=R3_DEONTIC
@provenance ccc_id=2369 span=0..218 register=R3_DEONTIC
@provenance ccc_id=2370 span=0..1201 register=R3_DEONTIC
@provenance ccc_id=2371 span=0..227 register=R3_DEONTIC
@provenance ccc_id=2372 span=0..511 register=R3_DEONTIC
@provenance ccc_id=2373 span=0..130 register=R4_PASTORAL
@provenance ccc_id=2374 span=0..207 register=R4_PASTORAL
@provenance ccc_id=2375 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2376 span=0..454 register=R3_DEONTIC
@provenance ccc_id=2377 span=0..1042 register=R3_DEONTIC
@provenance ccc_id=2378 span=0..431 register=R3_DEONTIC
@provenance ccc_id=2379 span=0..361 register=R4_PASTORAL
-/

/-- Methods of birth regulation contrasted in `CCC 2370`. -/
inductive BirthRegulationMethod where
  | periodicContinenceNatural
  | directSterilization
  | contraception
  deriving DecidableEq, Repr, BEq

/-- True iff the method conforms to the objective moral criterion safeguarding both meanings (`CCC 2368..2370`). -/
def BirthRegulationMethod.isMorallyLicit : BirthRegulationMethod → Bool
  | .periodicContinenceNatural => true
  | .directSterilization => false
  | .contraception => false

/-- Modes of human procreation and sterility research evaluated in `CCC 2375..2377`. -/
inductive ProcreationTechnique where
  | naturalConjugalAct
  | therapeuticSterilityResearch
  | heterologousArt
  | homologousArt
  deriving DecidableEq, Repr, BEq

/-- Objective moral admissibility of procreation/research modes (`CCC 2375..2377`). -/
def ProcreationTechnique.isMorallyAcceptable : ProcreationTechnique → Bool
  | .naturalConjugalAct => true
  | .therapeuticSterilityResearch => true
  | .heterologousArt => false
  | .homologousArt => false

/-- Fecundity, responsible parenthood, state limits, biomedical ethics, and the 3 `R4_PASTORAL` anchors. -/
structure FecundityAndParenthoodDoctrine where
  lawHierarchy : LawHierarchy
  contraceptionAct : MoralAct
  contraceptionIntrinsicallyDisordered : contraceptionAct.object.isIntrinsicallyDisordered = true
  fecundityIsGiftAndEnd : Bool
  inseparableUnitiveProcreativeLink : Bool
  spousesCooperateWithCreatorFatherhood : Bool
  justReasonsForSpacingWithoutSelfishness : Bool
  objectiveCriteriaBeyondSincereMotives : Bool
  periodicContinenceRespectsBodyAndFreedom : Bool
  contraceptionFalsifiesTotalSelfGift : Bool
  lifeOrderedToEternalDestiny : Bool
  stateMayInformNotCoerce : Bool
  stateMayNotUsurpSpousalInitiative : Bool
  anchor2373LargeFamilies : PastoralAnchor
  anchor2373Exact : anchor2373LargeFamilies.node.cccId = 2373
  anchor2374InfertilityLament : LiturgicalPrayerAnchor
  anchor2374Exact : anchor2374InfertilityLament.anchor.node.cccId = 2374
  anchor2374Xref1654 : anchor2374InfertilityLament.anchor.node.marginCrossRefs.contains 1654 = true
  sterilityResearchEncouragedIfServingPerson : Bool
  heterologousArtGravelyImmoral : Bool
  homologousArtDissociatesActImmoral : Bool
  childIsGiftNotOwedProperty : Bool
  childRightToConjugalOriginAndConceptionDignity : Bool
  anchor2379SpiritualFecundity : PastoralAnchor
  anchor2379Exact : anchor2379SpiritualFecundity.node.cccId = 2379
  sterilityNotAbsoluteEvil : Bool
  adoptionAndServiceExpressGenerosity : Bool

/-- Canonical check for `FecundityAndParenthoodDoctrine`. -/
def FecundityAndParenthoodDoctrine.isCanonical (fp : FecundityAndParenthoodDoctrine) : Bool :=
  fp.lawHierarchy.isCanonical &&
  fp.fecundityIsGiftAndEnd &&
  fp.inseparableUnitiveProcreativeLink &&
  fp.spousesCooperateWithCreatorFatherhood &&
  fp.justReasonsForSpacingWithoutSelfishness &&
  fp.objectiveCriteriaBeyondSincereMotives &&
  fp.periodicContinenceRespectsBodyAndFreedom &&
  fp.contraceptionFalsifiesTotalSelfGift &&
  fp.lifeOrderedToEternalDestiny &&
  fp.stateMayInformNotCoerce &&
  fp.stateMayNotUsurpSpousalInitiative &&
  fp.sterilityResearchEncouragedIfServingPerson &&
  fp.heterologousArtGravelyImmoral &&
  fp.homologousArtDissociatesActImmoral &&
  fp.childIsGiftNotOwedProperty &&
  fp.childRightToConjugalOriginAndConceptionDignity &&
  fp.sterilityNotAbsoluteEvil &&
  fp.adoptionAndServiceExpressGenerosity

/-- Contraception remains objectively evil even when accompanied by legitimate spacing intentions (`CCC 2368, 2370`). -/
theorem contraception_never_justified_by_intent (fp : FecundityAndParenthoodDoctrine)
    (hdelib : fp.contraceptionAct.isDeliberate = true) :
    fp.contraceptionAct.evaluateObjective = .morallyEvil ∧
    fp.contraceptionAct.isIntegralGood = false ∧
    BirthRegulationMethod.periodicContinenceNatural.isMorallyLicit = true ∧
    BirthRegulationMethod.contraception.isMorallyLicit = false ∧
    BirthRegulationMethod.directSterilization.isMorallyLicit = false :=
  ⟨intrinsic_evil_object_never_good fp.contraceptionAct hdelib fp.contraceptionIntrinsicallyDisordered,
   (good_end_and_consequences_cannot_redeem_intrinsic_evil fp.contraceptionAct fp.contraceptionIntrinsicallyDisordered).1,
   rfl, rfl, rfl⟩

/-- Both heterologous and homologous ART dissociate essential meanings and fail acceptability (`CCC 2376..2378`). -/
theorem art_techniques_rejected_and_child_is_gift (fp : FecundityAndParenthoodDoctrine)
    (hcan : fp.isCanonical = true) :
    ProcreationTechnique.naturalConjugalAct.isMorallyAcceptable = true ∧
    ProcreationTechnique.therapeuticSterilityResearch.isMorallyAcceptable = true ∧
    ProcreationTechnique.heterologousArt.isMorallyAcceptable = false ∧
    ProcreationTechnique.homologousArt.isMorallyAcceptable = false ∧
    fp.childIsGiftNotOwedProperty = true ∧
    fp.childRightToConjugalOriginAndConceptionDignity = true := by
  simp only [FecundityAndParenthoodDoctrine.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨rfl, rfl, rfl, rfl, hcan.1.1.1.2, hcan.1.1.2⟩

/-- Coercive demographic laws violating moral law lack binding moral authority (`CCC 2372`). -/
theorem coercive_state_demography_not_binding (fp : FecundityAndParenthoodDoctrine)
    (hcan : fp.isCanonical = true)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      fp.lawHierarchy.humanLawBindingIffConsistentWithNatural = true → consistentWithNatural = true)
    (hunjust : consistentWithNatural = false) :
    morallyBinding = false := by
  simp only [FecundityAndParenthoodDoctrine.isCanonical, Bool.and_eq_true] at hcan
  exact unjust_human_law_not_morally_binding fp.lawHierarchy
    hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    consistentWithNatural morallyBinding hlink hunjust

/-- All three `R4_PASTORAL` anchors (`2373, 2374, 2379`) hold valid register, bounds, and source linkage. -/
theorem pastoral_anchors_2373_2374_2379_verified (fp : FecundityAndParenthoodDoctrine) :
    fp.anchor2373LargeFamilies.node.primaryRegister = .R4_PASTORAL ∧
    fp.anchor2374InfertilityLament.anchor.node.primaryRegister = .R4_PASTORAL ∧
    fp.anchor2379SpiritualFecundity.node.primaryRegister = .R4_PASTORAL ∧
    fp.anchor2373LargeFamilies.span.spanEnd ≤ fp.anchor2373LargeFamilies.node.charLength ∧
    fp.anchor2374InfertilityLament.anchor.span.spanEnd ≤ fp.anchor2374InfertilityLament.anchor.node.charLength ∧
    fp.anchor2379SpiritualFecundity.span.spanEnd ≤ fp.anchor2379SpiritualFecundity.node.charLength :=
  ⟨fp.anchor2373LargeFamilies.isPastoral,
   fp.anchor2374InfertilityLament.anchor.isPastoral,
   fp.anchor2379SpiritualFecundity.isPastoral,
   (PastoralAnchor.span_bounded fp.anchor2373LargeFamilies).2,
   (PastoralAnchor.span_bounded fp.anchor2374InfertilityLament.anchor).2,
   (PastoralAnchor.span_bounded fp.anchor2379SpiritualFecundity).2⟩

/-!
### 6. Offenses Against the Dignity of Marriage (`CCC 2380..2391`)
@provenance ccc_id=2380 span=0..388 register=R3_DEONTIC
@provenance ccc_id=2381 span=0..390 register=R3_DEONTIC
@provenance ccc_id=2382 span=0..309 register=R2_SACRAMENTAL
@provenance ccc_id=2383 span=0..325 register=R3_DEONTIC
@provenance ccc_id=2384 span=0..662 register=R3_DEONTIC
@provenance ccc_id=2385 span=0..311 register=R3_DEONTIC
@provenance ccc_id=2386 span=0..378 register=R3_DEONTIC
@provenance ccc_id=2387 span=0..704 register=R3_DEONTIC
@provenance ccc_id=2388 span=0..472 register=R3_DEONTIC
@provenance ccc_id=2389 span=0..322 register=R3_DEONTIC
@provenance ccc_id=2390 span=0..796 register=R3_DEONTIC
@provenance ccc_id=2391 span=0..621 register=R3_DEONTIC
-/

/-- Categories of marriage-dignity situations and offenses (`CCC 2380..2391`). -/
inductive MarriageOffenseKind where
  | adultery
  | divorceWithNewUnion
  | civilDivorceForLegalProtection
  | polygamy
  | incest
  | childSexualAbuse
  | freeUnion
  | trialMarriage
  deriving DecidableEq, Repr, BEq

/-- True iff the situation constitutes a grave moral offense against marriage dignity. -/
def MarriageOffenseKind.isGraveMoralOffense : MarriageOffenseKind → Bool
  | .civilDivorceForLegalProtection => false
  | _ => true

/-- Distinguishing morally innocent civil-divorce victim from culpable spouse (`CCC 2386`). -/
inductive DivorceSpouseRole where
  | innocentVictimOfCivilDivorce
  | culpableDestroyerOfValidBond
  deriving DecidableEq, Repr, BEq

/-- Doctrine covering offenses against the dignity of marriage (`CCC 2380..2391`). -/
structure MarriageOffensesDoctrine where
  covenant : MatrimonialCovenant
  sinGravity : SinGravity
  adulteryEvenTransientOrDesireForbidden : Bool
  adulteryInjusticeToCovenantRightsChildren : Bool
  jesusAbrogatesOldLawAccommodations : Bool
  ratifiedConsummatedDissolubleOnlyByDeath : Bool
  separationPreservingBondCanBeLicit : Bool
  civilDivorceForRightsChildrenInheritanceTolerated : Bool
  divorceGraveOffenseAgainstNaturalLaw : Bool
  newCivilUnionIsPublicPermanentAdultery : Bool
  divorceHarmsSpouseChildrenSociety : Bool
  innocentDivorceVictimNotCulpable : Bool
  polygamyViolatesEqualDignityAndUnity : Bool
  formerPolygamistJusticeDutyToWivesChildren : Bool
  incestCorruptsFamilyRelations : Bool
  childAbuseCompoundsLifelongScandal : Bool
  freeUnionContraryToMoralLaw : Bool
  extraMaritalSexExcludesFromCommunion : Bool
  trialMarriageIncompatibleWithDefinitiveGift : Bool
  linkedXref2382To1614 : Nat
  linkedXref2383To1649 : Nat
  linkedXref2384To1650 : Nat
  linkedXref2386To1640 : Nat
  linkedXref2387To1610 : Nat
  linkedXref2388To2356 : Nat
  linkedXref2390To1385 : Nat
  linkedXref2391To2364 : Nat
  xrefsValid :
    node2382.marginCrossRefs.contains linkedXref2382To1614 = true ∧
    node2383.marginCrossRefs.contains linkedXref2383To1649 = true ∧
    node2384.marginCrossRefs.contains linkedXref2384To1650 = true ∧
    node2386.marginCrossRefs.contains linkedXref2386To1640 = true ∧
    node2387.marginCrossRefs.contains linkedXref2387To1610 = true ∧
    node2388.marginCrossRefs.contains linkedXref2388To2356 = true ∧
    node2390.marginCrossRefs.contains linkedXref2390To1385 = true ∧
    node2391.marginCrossRefs.contains linkedXref2391To2364 = true

/-- Canonical check for `MarriageOffensesDoctrine`. -/
def MarriageOffensesDoctrine.isCanonical (m : MarriageOffensesDoctrine) : Bool :=
  m.covenant.isAbsolutelyIndissoluble &&
  m.sinGravity.isCanonical &&
  m.adulteryEvenTransientOrDesireForbidden &&
  m.adulteryInjusticeToCovenantRightsChildren &&
  m.jesusAbrogatesOldLawAccommodations &&
  m.ratifiedConsummatedDissolubleOnlyByDeath &&
  m.separationPreservingBondCanBeLicit &&
  m.civilDivorceForRightsChildrenInheritanceTolerated &&
  m.divorceGraveOffenseAgainstNaturalLaw &&
  m.newCivilUnionIsPublicPermanentAdultery &&
  m.divorceHarmsSpouseChildrenSociety &&
  m.innocentDivorceVictimNotCulpable &&
  m.polygamyViolatesEqualDignityAndUnity &&
  m.formerPolygamistJusticeDutyToWivesChildren &&
  m.incestCorruptsFamilyRelations &&
  m.childAbuseCompoundsLifelongScandal &&
  m.freeUnionContraryToMoralLaw &&
  m.extraMaritalSexExcludesFromCommunion &&
  m.trialMarriageIncompatibleWithDefinitiveGift

/-- Ratified and consummated sacramental marriage cannot be dissolved by human power (`CCC 2382`). -/
theorem ratified_consummated_indissoluble_2382 (m : MarriageOffensesDoctrine)
    (hcan : m.isCanonical = true) :
    m.covenant.ratified = true ∧
    m.covenant.consummated = true ∧
    m.covenant.unityMonogamous = true ∧
    m.ratifiedConsummatedDissolubleOnlyByDeath = true := by
  simp only [MarriageOffensesDoctrine.isCanonical, Bool.and_eq_true] at hcan
  have hind := ratified_consummated_marriage_indissoluble hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨hind.2.2.2.2.1, hind.2.2.2.2.2, hind.2.1, hcan.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- Legal-protection civil divorce differs sharply from culpable divorce with a new union (`CCC 2383..2386`). -/
theorem tolerable_civil_divorce_vs_immoral_divorce :
    MarriageOffenseKind.civilDivorceForLegalProtection.isGraveMoralOffense = false ∧
    MarriageOffenseKind.divorceWithNewUnion.isGraveMoralOffense = true ∧
    MarriageOffenseKind.adultery.isGraveMoralOffense = true ∧
    DivorceSpouseRole.innocentVictimOfCivilDivorce ≠ DivorceSpouseRole.culpableDestroyerOfValidBond := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h; cases h

/-- Polygamy, free union, and trial marriage all violate the definitive unity of marriage (`CCC 2387, 2390..2391`). -/
theorem polygamy_freeUnion_trialMarriage_offenses (m : MarriageOffensesDoctrine)
    (hcan : m.isCanonical = true) :
    MarriageOffenseKind.polygamy.isGraveMoralOffense = true ∧
    MarriageOffenseKind.freeUnion.isGraveMoralOffense = true ∧
    MarriageOffenseKind.trialMarriage.isGraveMoralOffense = true ∧
    m.polygamyViolatesEqualDignityAndUnity = true ∧
    m.extraMaritalSexExcludesFromCommunion = true ∧
    m.trialMarriageIncompatibleWithDefinitiveGift = true := by
  simp only [MarriageOffensesDoctrine.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨rfl, rfl, rfl, hcan.1.1.1.1.1.1.2, hcan.1.2, hcan.2⟩

/-!
### 7. Complete Sixth Commandment System & *In Brief* `B66` (`CCC 2392..2400`)
@provenance ccc_id=2392 span=0..75 register=R1_ONTOLOGY
@provenance ccc_id=2393 span=0..183 register=R1_ONTOLOGY
@provenance ccc_id=2394 span=0..135 register=R3_DEONTIC
@provenance ccc_id=2395 span=0..109 register=R3_DEONTIC
@provenance ccc_id=2396 span=0..113 register=R3_DEONTIC
@provenance ccc_id=2397 span=0..145 register=R3_DEONTIC
@provenance ccc_id=2398 span=0..108 register=R3_DEONTIC
@provenance ccc_id=2399 span=0..253 register=R3_DEONTIC
@provenance ccc_id=2400 span=0..95 register=R3_DEONTIC
-/

/-- Unified doctrinal system covering all six body sections of Article 6 (`CCC 2331..2391`). -/
structure SixthCommandmentSystem where
  maleAndFemale : MaleAndFemaleFoundation
  chastity : VocationToChastity
  chastityOffenses : ChastityOffensesDoctrine
  conjugalLove : ConjugalLoveDoctrine
  fecundity : FecundityAndParenthoodDoctrine
  marriageOffenses : MarriageOffensesDoctrine

/-- Canonical check for `SixthCommandmentSystem`. -/
def SixthCommandmentSystem.isCanonical (s : SixthCommandmentSystem) : Bool :=
  s.maleAndFemale.isCanonical &&
  s.chastity.isCanonical &&
  s.chastityOffenses.isCanonical &&
  s.conjugalLove.isCanonical &&
  s.fecundity.isCanonical &&
  s.marriageOffenses.isCanonical

/-- *In Brief* `B66` summary bundle (`CCC 2392..2400`). -/
structure SixthCmdInBriefBundle where
  ib2392_loveFundamentalVocation : Prop
  ib2393_equalDignityAcceptIdentity : Prop
  ib2394_christModelChastityAllBaptized : Prop
  ib2395_chastityIntegrationSelfMastery : Prop
  ib2396_graveChastitySinsEnumerated : Prop
  ib2397_covenantFaithfulIndissoluble : Prop
  ib2398_fecundityGiftParticipatingFatherhood : Prop
  ib2399_goodIntentCannotJustifySterilizationOrContraception : Prop
  ib2400_graveMarriageOffensesEnumerated : Prop

/-- Explicitly isolated bridge premises linking body sections (`2331..2391`) to *In Brief* `B66` (`2392..2400`). -/
structure SixthCmdInBriefBridges (s : SixthCommandmentSystem) (b : SixthCmdInBriefBundle) where
  bridge2392 : s.maleAndFemale.loveVocationInscribedInHumanity = true → b.ib2392_loveFundamentalVocation
  bridge2393 : s.maleAndFemale.dignityLevel .male = s.maleAndFemale.dignityLevel .female ∧
               s.maleAndFemale.dutyToAcceptSexualIdentity = true → b.ib2393_equalDignityAcceptIdentity
  bridge2394 : s.chastity.allBaptizedCalledToChastity = true → b.ib2394_christModelChastityAllBaptized
  bridge2395 : s.chastity.integratesSexualityInPerson = true ∧
               s.chastity.apprenticeshipInSelfMastery = true → b.ib2395_chastityIntegrationSelfMastery
  bridge2396 : s.chastityOffenses.homosexualActsIntrinsicallyDisordered = true → b.ib2396_graveChastitySinsEnumerated
  bridge2397 : s.conjugalLove.covenant.isAbsolutelyIndissoluble = true → b.ib2397_covenantFaithfulIndissoluble
  bridge2398 : s.fecundity.fecundityIsGiftAndEnd = true ∧
               s.fecundity.spousesCooperateWithCreatorFatherhood = true → b.ib2398_fecundityGiftParticipatingFatherhood
  bridge2399 : s.fecundity.contraceptionAct.isIntegralGood = false ∧
               s.fecundity.objectiveCriteriaBeyondSincereMotives = true →
               b.ib2399_goodIntentCannotJustifySterilizationOrContraception
  bridge2400 : s.marriageOffenses.polygamyViolatesEqualDignityAndUnity = true ∧
               s.marriageOffenses.freeUnionContraryToMoralLaw = true →
               b.ib2400_graveMarriageOffensesEnumerated

/-- Canonical body `SixthCommandmentSystem` plus explicit `SixthCmdInBriefBridges` entails every `B66` summary claim. -/
theorem sixthCmd_body_entails_inBrief_B66
    (s : SixthCommandmentSystem)
    (b : SixthCmdInBriefBundle)
    (hcan : s.isCanonical = true)
    (hdelibContra : s.fecundity.contraceptionAct.isDeliberate = true)
    (br : SixthCmdInBriefBridges s b) :
    b.ib2392_loveFundamentalVocation ∧
    b.ib2393_equalDignityAcceptIdentity ∧
    b.ib2394_christModelChastityAllBaptized ∧
    b.ib2395_chastityIntegrationSelfMastery ∧
    b.ib2396_graveChastitySinsEnumerated ∧
    b.ib2397_covenantFaithfulIndissoluble ∧
    b.ib2398_fecundityGiftParticipatingFatherhood ∧
    b.ib2399_goodIntentCannotJustifySterilizationOrContraception ∧
    b.ib2400_graveMarriageOffensesEnumerated := by
  simp only [SixthCommandmentSystem.isCanonical, Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨⟨⟨⟨hmf, hch⟩, hoff⟩, hconj⟩, hfec⟩, hmoff⟩
  have h2392 : s.maleAndFemale.loveVocationInscribedInHumanity = true := by
    simp only [MaleAndFemaleFoundation.isCanonical, Bool.and_eq_true] at hmf
    exact hmf.1.1.1.1.1.1.1.1.1.1.1.2
  have h2393id : s.maleAndFemale.dutyToAcceptSexualIdentity = true := by
    simp only [MaleAndFemaleFoundation.isCanonical, Bool.and_eq_true] at hmf
    exact hmf.1.1.1.1.1.1.1.1.2
  have h2394 : s.chastity.allBaptizedCalledToChastity = true := by
    simp only [VocationToChastity.isCanonical, Bool.and_eq_true] at hch
    exact hch.1.1.2
  have h2395a : s.chastity.integratesSexualityInPerson = true := by
    simp only [VocationToChastity.isCanonical, Bool.and_eq_true] at hch
    exact hch.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2395b : s.chastity.apprenticeshipInSelfMastery = true := by
    simp only [VocationToChastity.isCanonical, Bool.and_eq_true] at hch
    exact hch.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2396 : s.chastityOffenses.homosexualActsIntrinsicallyDisordered = true := by
    simp only [ChastityOffensesDoctrine.isCanonical, Bool.and_eq_true] at hoff
    exact hoff.1.1.1.1.1.2
  have h2397 : s.conjugalLove.covenant.isAbsolutelyIndissoluble = true := by
    simp only [ConjugalLoveDoctrine.isCanonical, Bool.and_eq_true] at hconj
    exact hconj.1.1.1.1.1.1.1.1.1.1.1.1
  have h2398a : s.fecundity.fecundityIsGiftAndEnd = true := by
    simp only [FecundityAndParenthoodDoctrine.isCanonical, Bool.and_eq_true] at hfec
    exact hfec.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2398b : s.fecundity.spousesCooperateWithCreatorFatherhood = true := by
    simp only [FecundityAndParenthoodDoctrine.isCanonical, Bool.and_eq_true] at hfec
    exact hfec.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2399b : s.fecundity.objectiveCriteriaBeyondSincereMotives = true := by
    simp only [FecundityAndParenthoodDoctrine.isCanonical, Bool.and_eq_true] at hfec
    exact hfec.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h2399a : s.fecundity.contraceptionAct.isIntegralGood = false :=
    (contraception_never_justified_by_intent s.fecundity hdelibContra).2.1
  have h2400a : s.marriageOffenses.polygamyViolatesEqualDignityAndUnity = true := by
    simp only [MarriageOffensesDoctrine.isCanonical, Bool.and_eq_true] at hmoff
    exact hmoff.1.1.1.1.1.1.2
  have h2400b : s.marriageOffenses.freeUnionContraryToMoralLaw = true := by
    simp only [MarriageOffensesDoctrine.isCanonical, Bool.and_eq_true] at hmoff
    exact hmoff.1.1.2
  exact ⟨br.bridge2392 h2392,
    br.bridge2393 ⟨s.maleAndFemale.equalPersonalDignity, h2393id⟩,
    br.bridge2394 h2394,
    br.bridge2395 ⟨h2395a, h2395b⟩,
    br.bridge2396 h2396,
    br.bridge2397 h2397,
    br.bridge2398 ⟨h2398a, h2398b⟩,
    br.bridge2399 ⟨h2399a, h2399b⟩,
    br.bridge2400 ⟨h2400a, h2400b⟩⟩

/-! ### 8. Non-Degenerate Constructive Satisfiability Witness -/

private def sampleCreator : CreatorDomain :=
  { label := "God", isInfinite := true, isSimple := true, isEternal := true }

private def sampleCreature : CreatureDomain :=
  { label := "HumanPerson", isFinite := true, isComposite := true,
    isTemporal := true, isSexDifferentiated := true, isFallible := true }

private def sampleHumanNature : CompositeHumanNature :=
  { creatureProfile := sampleCreature,
    hasMaterialBody := true, hasSpiritualSoul := true, soulIsFormOfBody := true,
    formsSingleHumanNature := true, soulOrigin := .immediateCreationByGod,
    soulIsImmortal := true, bodyReunitedAtResurrection := true,
    spiritOrderedToSupernaturalEnd := true, noDualityInSoul := true, bodyIsGood := true }

private def sampleGrace : GraceGift :=
  { sanctifyingGrace := true, actualGrace := true,
    gratuitouslyGiven := true, indwellingTrinity := true }

private def sampleSupernaturalLife : SupernaturalLife :=
  { grace := sampleGrace, faith := true, hope := true,
    charity := true, adoptedFilialStatus := true }

private def sampleFreedom : HumanFreedom :=
  { hasReasonAndWill := true, freeConsent := true,
    cooperatingWithGrace := true, coercedOrCompelled := false }

private def sampleVirtueHabit : VirtueHabit :=
  { Virtue := SampleVirtueKind,
    cardinalExemplar := .prudence, theologicalExemplar := .charity,
    distinctVirtueOrders := (by intro h; cases h),
    originOf := fun
      | .prudence => .acquiredByHumanEffort
      | .charity => .infusedByGod,
    originCardinal := rfl, originTheological := rfl,
    isFirmHabitualDisposition := true, prudenceGovernsOtherCardinals := true,
    charityIsFormOfVirtues := true, rootedInSupernaturalLife := sampleSupernaturalLife }

private def samplePreceptPolarity : MoralPreceptPolarity :=
  { negativeSample :=
      { label := "noAdultery", polarity := .negativeUniversal,
        bindsSemperEtProSemper := true, admitsNoProportionateException := true,
        permitsPrudentialApplication := false },
    positiveSample :=
      { label := "practiceChastity", polarity := .positiveAffirmative,
        bindsSemperEtProSemper := false, admitsNoProportionateException := false,
        permitsPrudentialApplication := true },
    distinctPolarities := (by intro h; cases h),
    negativeAlwaysBinding := ⟨rfl, rfl⟩,
    decalogueIsOrganicWhole := true,
    conscienceAppliesLawWithoutInventingTruth := true }

private def sampleLawHierarchy : LawHierarchy :=
  { Law := MoralLawLevel,
    eternalLaw := .eternalLaw, naturalLaw := .naturalLaw,
    oldLaw := .oldLaw, newLaw := .newLaw,
    eternalNeNatural := (by intro h; cases h), naturalNeOld := (by intro h; cases h),
    oldNeNew := (by intro h; cases h), eternalNeOld := (by intro h; cases h),
    eternalNeNew := (by intro h; cases h), naturalNeNew := (by intro h; cases h),
    naturalParticipatesInEternal := true, naturalUniversalImmutable := true,
    newLawFulfilsOldLaw := true, newLawIsLawOfGraceAndCharity := true,
    humanLawBindingIffConsistentWithNatural := true }

private def sampleDisorderedAct (lbl : String) (invIgn : Bool) : MoralAct :=
  { isDeliberate := true,
    followedConscienceJudgment := false,
    conscience :=
      { attunedToObjectiveOrder := false, invincibleIgnorance := invIgn,
        culpableNegligence := !invIgn, followsJudgmentInGoodFaith := invIgn },
    object :=
      { objectLabel := lbl, conformsToTrueGood := false,
        intrinsicallyEvil := true, intrinsicallyDisordered := true },
    intention :=
      { voluntary :=
          { isDeliberate := true,
            primaryEnd :=
              { targetLabel := lbl, conformsToTrueGood := false,
                orderedToUltimateEnd := false, isIntrinsicallyEvil := true },
            secondaryEnds := [], directedToEcclesialAct := false } },
    circumstances := [] }

private def sampleSinGravity : SinGravity :=
  { Act := SinGravityKind,
    mortalSample := .mortal, venialSample := .venial,
    distinctGravities := (by intro h; cases h),
    gravityOf := id, mortalCheck := rfl, venialCheck := rfl,
    mortalDestroysSanctifyingGrace := true, venialWoundsNotDestroysCharity := true,
    mortalRequiresPenanceForOrdinaryRestoration := true,
    noSinBeyondGodsMercyIfRepented := true,
    kernelEval := fun
      | .mortal => sampleDisorderedAct "adultery" false
      | .venial => sampleDisorderedAct "imperfection" true
      | .none => sampleDisorderedAct "none" true }

private def sampleMatrimonialCovenant : MatrimonialCovenant :=
  { baseConfig :=
      { sacrament := .matrimony,
        matter := { kind := .matrimony, isProperMatter := true, physicalSign := "conjugalConsent" },
        form := { kind := .matrimony, isProperForm := true, trinitarianInvocation := true },
        minister := { role := .layOrUnbaptized, isInStateOfGrace := true,
                      hasCanonicalJurisdictionOrNecessity := true },
        intention :=
          { voluntary :=
              { isDeliberate := true,
                primaryEnd :=
                  { targetLabel := "lifelongMarriage", conformsToTrueGood := true,
                    orderedToUltimateEnd := true, isIntrinsicallyEvil := false },
                secondaryEnds := [], directedToEcclesialAct := true },
            toDoWhatChurchDoes := true },
        recipient :=
          { isLivingHuman := true, eligibleRecipient := true,
            hasFaithOrEcclesialProxy := true, freeOfMoralObstacle := true,
            openToGrace := true },
        context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } },
    spousesAreMinisters := true, freeInformedConsent := true, bothSpousesBaptized := true,
    unityMonogamous := true, conjugalFidelity := true, opennessToFecundity := true,
    orderedToGoodOfSpouses := true, ratified := true, consummated := true }

private def sampleAnchor2373 : PastoralAnchor :=
  { node := node2373,
    span := { cccId := 2373, spanStart := 0, spanEnd := 130, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

private def sampleAnchor2374 : LiturgicalPrayerAnchor :=
  { anchor :=
      { node := node2374,
        span := { cccId := 2374, spanStart := 0, spanEnd := 207, register := .R4_PASTORAL },
        isPastoral := rfl, validNode := rfl, validSpan := rfl },
    hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

private def sampleAnchor2379 : PastoralAnchor :=
  { node := node2379,
    span := { cccId := 2379, spanStart := 0, spanEnd := 361, register := .R4_PASTORAL },
    isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- Constructive non-degenerate satisfiability witness for `SixthCommandmentSystem`. -/
theorem sixthCommandmentSystem_satisfiable :
    ∃ s : SixthCommandmentSystem,
      s.isCanonical = true ∧
      s.maleAndFemale.dignityLevel .male = s.maleAndFemale.dignityLevel .female ∧
      s.conjugalLove.covenant.isAbsolutelyIndissoluble = true ∧
      s.fecundity.anchor2373LargeFamilies.node.cccId = 2373 ∧
      s.fecundity.anchor2374InfertilityLament.anchor.node.cccId = 2374 ∧
      s.fecundity.anchor2379SpiritualFecundity.node.cccId = 2379 := by
  let s : SixthCommandmentSystem :=
    { maleAndFemale :=
        { creator := sampleCreator, creature := sampleCreature,
          humanNature := sampleHumanNature, preceptPolarity := samplePreceptPolarity,
          godIsPersonalLoveCommunion := true, loveVocationInscribedInHumanity := true,
          sexualityPervadesBodySoulUnity := true, affectsLoveProcreationAndBonds := true,
          dutyToAcceptSexualIdentity := true, complementarityPhysicalMoralSpiritual := true,
          complementarityServesMarriageFamilySociety := true,
          dignityLevel := fun _ => 1, equalPersonalDignity := rfl,
          imagesDivinePowerAndTendernessDifferently := true,
          oneFleshUnionImitatesCreatorGenerosity := true,
          christRestoresCreationPurity := true,
          sermonCoversInteriorLustfulDesire := true,
          encompassesTotalHumanSexuality := true,
          linkedXref2331To1604 := 1604, linkedXref2332To362 := 362,
          linkedXref2336To1614 := 1614,
          xref2331Valid := rfl, xref2332Valid := rfl, xref2336Valid := rfl },
      chastity :=
        { virtueHabit := sampleVirtueHabit, freedom := sampleFreedom,
          cardinalParent := .temperance, cardinalIsTemperance := rfl,
          integratesSexualityInPerson := true, integrityOfPersonAndGift := true,
          rejectsDoubleLifeAndDuplicity := true, apprenticeshipInSelfMastery := true,
          governsPassionsForInnerPeace := true, baptismalMeansAdopted := true,
          renewedEffortAllLifeStages := true, lawsOfGrowthThroughFreeDecisions := true,
          personalAndCulturalTask := true, rightToRespectfulMoralEducation := true,
          isMoralVirtueAndGraceGift := true, charityIsFormMakingSelfGiftSchool := true,
          blossomsInDisinterestedFriendship := true, allBaptizedCalledToChastity := true,
          threeFormsNoneExcluded := fun st => by cases st <;> rfl,
          engagedCalledToContinence := true, engagedReserveMaritalExpressions := true },
      chastityOffenses :=
        { sinGravity := sampleSinGravity,
          lustAct := sampleDisorderedAct "lust" false,
          masturbationAct := sampleDisorderedAct "masturbation" true,
          rapeAct := sampleDisorderedAct "rape" false,
          lustDisorderedIsolationFromEnds := true,
          masturbationIntrinsicallyDisordered := rfl,
          masturbationAttenuationAcknowledged := true,
          fornicationGraveOffenseAndScandalIfYouth := true,
          pornographyGraveDisplayInjuryAndCivilDuty := true,
          prostitutionBuyerViolatesBaptismalTemple := true,
          prostitutionDestitutionBlackmailAttenuates := true,
          rapeAlwaysIntrinsicallyEvil := rfl,
          incestChildRapeGraverStill := true,
          homosexualActsIntrinsicallyDisordered := true,
          inclinationNeAct := (by intro h; cases h),
          inclinationObjectivelyDisorderedTrial := true,
          respectCompassionSensitivityRequired := true,
          unjustDiscriminationForbidden := true,
          uniteDifficultiesToCross := true,
          homosexualPersonsCalledToChastity := true,
          linkedXref2354To2523 := 2523,
          linkedXref2356To1756 := 1756, linkedXref2356To2297 := 2297,
          xref2354Valid := rfl, xref2356Valid := ⟨rfl, rfl⟩ },
      conjugalLove :=
        { covenant := sampleMatrimonialCovenant,
          sexualityOrderedToConjugalLove := true,
          physicalIntimacyPledgeOfSpiritualCommunion := true,
          notMerelyBiologicalTotalSelfGift := true,
          maritalActsNobleAndHonorable := true,
          creatorWilledJoyAndPleasure := true,
          pleasureWithinJustModeration := true,
          unitiveEndPresent := true, procreativeEndPresent := true,
          twofoldEndsInseparable := true, rootedInIrrevocablePersonalConsent := true,
          oneFleshUniqueIndissoluble := true, fidelityMirrorsGodAndChristChurch := true,
          linkedXref2364To1646 := 1646, linkedXref2365To1640 := 1640,
          xref2364Valid := rfl, xref2365Valid := rfl },
      fecundity :=
        { lawHierarchy := sampleLawHierarchy,
          contraceptionAct := sampleDisorderedAct "contraception" false,
          contraceptionIntrinsicallyDisordered := rfl,
          fecundityIsGiftAndEnd := true, inseparableUnitiveProcreativeLink := true,
          spousesCooperateWithCreatorFatherhood := true,
          justReasonsForSpacingWithoutSelfishness := true,
          objectiveCriteriaBeyondSincereMotives := true,
          periodicContinenceRespectsBodyAndFreedom := true,
          contraceptionFalsifiesTotalSelfGift := true,
          lifeOrderedToEternalDestiny := true,
          stateMayInformNotCoerce := true, stateMayNotUsurpSpousalInitiative := true,
          anchor2373LargeFamilies := sampleAnchor2373, anchor2373Exact := rfl,
          anchor2374InfertilityLament := sampleAnchor2374, anchor2374Exact := rfl,
          anchor2374Xref1654 := rfl,
          sterilityResearchEncouragedIfServingPerson := true,
          heterologousArtGravelyImmoral := true, homologousArtDissociatesActImmoral := true,
          childIsGiftNotOwedProperty := true,
          childRightToConjugalOriginAndConceptionDignity := true,
          anchor2379SpiritualFecundity := sampleAnchor2379, anchor2379Exact := rfl,
          sterilityNotAbsoluteEvil := true, adoptionAndServiceExpressGenerosity := true },
      marriageOffenses :=
        { covenant := sampleMatrimonialCovenant, sinGravity := sampleSinGravity,
          adulteryEvenTransientOrDesireForbidden := true,
          adulteryInjusticeToCovenantRightsChildren := true,
          jesusAbrogatesOldLawAccommodations := true,
          ratifiedConsummatedDissolubleOnlyByDeath := true,
          separationPreservingBondCanBeLicit := true,
          civilDivorceForRightsChildrenInheritanceTolerated := true,
          divorceGraveOffenseAgainstNaturalLaw := true,
          newCivilUnionIsPublicPermanentAdultery := true,
          divorceHarmsSpouseChildrenSociety := true,
          innocentDivorceVictimNotCulpable := true,
          polygamyViolatesEqualDignityAndUnity := true,
          formerPolygamistJusticeDutyToWivesChildren := true,
          incestCorruptsFamilyRelations := true,
          childAbuseCompoundsLifelongScandal := true,
          freeUnionContraryToMoralLaw := true,
          extraMaritalSexExcludesFromCommunion := true,
          trialMarriageIncompatibleWithDefinitiveGift := true,
          linkedXref2382To1614 := 1614, linkedXref2383To1649 := 1649,
          linkedXref2384To1650 := 1650, linkedXref2386To1640 := 1640,
          linkedXref2387To1610 := 1610, linkedXref2388To2356 := 2356,
          linkedXref2390To1385 := 1385, linkedXref2391To2364 := 2364,
          xrefsValid := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ } }
  exact ⟨s, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FormalCCC.BlindA.Pillar3.SixthCommandment
