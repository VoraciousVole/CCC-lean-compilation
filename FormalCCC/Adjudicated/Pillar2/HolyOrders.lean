import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.HolyOrders
import FormalCCC.BlindB.Pillar2.HolyOrders
import FormalCCC.ImplicitPremises.Pillar2.HolyOrders

/-!
Adjudicated canonical formalization of Cluster `P2_12_HolyOrders`
(`CCC 1533..1600`, Tier 1, `inBriefBlock_43` / `B43`).

Reconciliation summary (`BlindA` vs `BlindB`):
1. Covers all `68/68` paragraphs (`1533..1535` chapter intro, `1536..1589` body,
   `1590..1600` *In Brief*) with exact primary register counts (`R1=2` [`1544, 1545`],
   `R2=66`, `R3=0`, `R4=0`). Zero primary pastoral anchor inhabitants are needed.
2. Unifies `BlindA`'s record-level liturgical/disciplinary profiles (`InitiationFoundation`,
   `ServiceOfCommunionProfile`, `OldCovenantPriesthood`, `TwoPriesthoodsRelation`,
   `MinisterialRepresentation`, `EpiscopateProfile`, `PresbyterateProfile`,
   `DiaconateProfile`, `OrdinationSubject`, `OrdinationEffects`) with `BlindB`'s
   richer `Type`-carried `UniquePriesthoodOntology` (`SacrificeAct`, `PriestAgent`),
   5-constructor `DesignationMode`, `ApostolicMinistrySpec`, `EpiscopalCollegialStatus`,
   `PresbyteriumBond`, `DiaconalServiceScope`, and `HolinessCallObligation`.
3. Resolves the Latin-centric slip in `BlindB`'s `degreeProfile .presbyterate`
   (`permanentMarriedOptionPermitted := false`) by delegating presbyteral marriage
   eligibility strictly to tradition-indexed `celibacyDisciplinePermits` (`DIV-P2-1206`).
4. Leaves `CanonicalHolyOrdersModel` completely unconstrained (only data carriers,
   records, functions, and `Prop` fields) so heresy mutants inhabit
   `CanonicalHolyOrdersModel` trivially and are genuinely refuted by
   `CanonicalHolyOrdersBody`.
5. Designs shared Kernel fields (`trinity`, `ecclesial`, `hypostaticUnion`,
   `holyOrdersConfig`, `Person`, `personIsLiving`, `personIsBaptized`,
   `personHasSanctifyingGrace`, `personHasBaptismCharacter`, `personIsConfirmed`,
   `personIsOrdained`, `personHasOrdersCharacter`, `personIsBishop`,
   `personIsMarriedInCovenant`, and `personAfterOrdination` / `personAfterGraveSin`)
   for direct `= rfl` projection from `Ω₀` (`CanonicalUniverse`), decoupling
   `hasSanctifyingGrace` strictly from `isBaptized`, `hasIndelibleHolyOrdersCharacter`,
   `exerciseStatus`, and `biologicalSex`.
6. Isolates all six uncovered *In Brief* `B43` bridge premises inside
   `FormalCCC.ImplicitPremises.Pillar2.HolyOrders` (`IP-1880..IP-1885`).
-/

namespace FormalCCC.Adjudicated.Pillar2.HolyOrders

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.HolyOrders

/-! ## Section 0: Re-Exported Unified Domain Taxonomies (`BlindA` & `BlindB`) -/

abbrev BlindAEcclesialOrderName := FormalCCC.BlindA.Pillar2.HolyOrders.EcclesialOrderName
abbrev BlindBEcclesialOrdoKind := FormalCCC.BlindB.Pillar2.HolyOrders.EcclesialOrdoKind
abbrev PriesthoodMode := FormalCCC.BlindA.Pillar2.HolyOrders.PriesthoodMode
abbrev BlindBPriesthoodMode := FormalCCC.BlindB.Pillar2.HolyOrders.PriesthoodParticipationMode
abbrev OldCovenantFigure := FormalCCC.BlindA.Pillar2.HolyOrders.OldCovenantFigure
abbrev SacredMunus := FormalCCC.BlindA.Pillar2.HolyOrders.SacredMunus
abbrev BlindBMunusKind := FormalCCC.BlindB.Pillar2.HolyOrders.MunusKind
abbrev OrdinationTradition := FormalCCC.BlindA.Pillar2.HolyOrders.OrdinationTradition
abbrev BlindBTradition := FormalCCC.BlindB.Pillar2.HolyOrders.ChurchDisciplineTradition
abbrev AdditionalRiteKind := FormalCCC.BlindA.Pillar2.HolyOrders.AdditionalRiteKind
abbrev BiologicalSex := FormalCCC.BlindA.Pillar2.HolyOrders.BiologicalSex
abbrev BlindBCandidateSex := FormalCCC.BlindB.Pillar2.HolyOrders.CandidateSex
abbrev ExerciseStatus := FormalCCC.BlindA.Pillar2.HolyOrders.ExerciseStatus
abbrev CelibacyPolicyKind := FormalCCC.BlindA.Pillar2.HolyOrders.CelibacyPolicyKind
abbrev DesignationMode := FormalCCC.BlindB.Pillar2.HolyOrders.DesignationMode
abbrev MaritalStatus := FormalCCC.BlindB.Pillar2.HolyOrders.MaritalStatus
abbrev ExplanatoryRiteSign := FormalCCC.BlindB.Pillar2.HolyOrders.ExplanatoryRiteSign

abbrev InitiationFoundation := FormalCCC.BlindA.Pillar2.HolyOrders.InitiationFoundation
abbrev ServiceOfCommunionProfile := FormalCCC.BlindA.Pillar2.HolyOrders.ServiceOfCommunionProfile
abbrev ServiceSacramentOrientation := FormalCCC.BlindB.Pillar2.HolyOrders.ServiceSacramentOrientation
abbrev ApostolicMinistrySpec := FormalCCC.BlindB.Pillar2.HolyOrders.ApostolicMinistrySpec
abbrev OrdinationConcept := FormalCCC.BlindA.Pillar2.HolyOrders.OrdinationConcept
abbrev OldCovenantPriesthood := FormalCCC.BlindA.Pillar2.HolyOrders.OldCovenantPriesthood
abbrev ChristUniquePriesthoodOntology := FormalCCC.BlindA.Pillar2.HolyOrders.ChristUniquePriesthoodOntology
abbrev TwoPriesthoodsRelation := FormalCCC.BlindA.Pillar2.HolyOrders.TwoPriesthoodsRelation
abbrev MinisterialRepresentation := FormalCCC.BlindA.Pillar2.HolyOrders.MinisterialRepresentation
abbrev OrganicMinistryTriad := FormalCCC.BlindA.Pillar2.HolyOrders.OrganicMinistryTriad
abbrev EpiscopateProfile := FormalCCC.BlindA.Pillar2.HolyOrders.EpiscopateProfile
abbrev PresbyterateProfile := FormalCCC.BlindA.Pillar2.HolyOrders.PresbyterateProfile
abbrev DiaconateProfile := FormalCCC.BlindA.Pillar2.HolyOrders.DiaconateProfile
abbrev EpiscopalCollegialStatus := FormalCCC.BlindB.Pillar2.HolyOrders.EpiscopalCollegialStatus
abbrev PresbyteriumBond := FormalCCC.BlindB.Pillar2.HolyOrders.PresbyteriumBond
abbrev DiaconalServiceScope := FormalCCC.BlindB.Pillar2.HolyOrders.DiaconalServiceScope
abbrev OrdinationLiturgicalSetting := FormalCCC.BlindA.Pillar2.HolyOrders.OrdinationLiturgicalSetting
abbrev ApostolicMinister := FormalCCC.BlindA.Pillar2.HolyOrders.ApostolicMinister
abbrev OrdinationSubject := FormalCCC.BlindA.Pillar2.HolyOrders.OrdinationSubject
abbrev UnworthyMinisterEfficacy := FormalCCC.BlindA.Pillar2.HolyOrders.UnworthyMinisterEfficacy
abbrev OrdinationEffects := FormalCCC.BlindA.Pillar2.HolyOrders.OrdinationEffects
abbrev HolinessCallObligation := FormalCCC.BlindB.Pillar2.HolyOrders.HolinessCallObligation
abbrev BlindAHolyOrdersBody := FormalCCC.BlindA.Pillar2.HolyOrders.HolyOrdersBody
abbrev BlindBUniquePriesthood := FormalCCC.BlindB.Pillar2.HolyOrders.UniquePriesthoodOntology

/-! ## Section 1: Cluster Descriptor & `B43` Structural Alignment -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Cluster descriptor for `P2_12_HolyOrders` (`CCC 1533..1600`).
-/
def adjClusterRef_P2_12 : ClusterRef :=
  { clusterId := "P2_12_HolyOrders"
    pillar := 2
    startId := 1533
    endId := 1600
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Ordered slice of all `68` structural nodes (`CCC 1533..1600`) from `p2Chunk09` and `p2Chunk10`.
-/
def adjHolyOrdersNodes : List ParagraphNode :=
  p2Chunk09.drop 17 ++ p2Chunk10.take 35

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Alignment theorem confirming `inBriefBlock_43` (`B43`), exact `68`-node range,
and exact primary register counts (`2 R1_ONTOLOGY`, `66 R2_SACRAMENTAL`, `0 R3`, `0 R4`).
-/
theorem adjudicated_inBriefBlock_B43_aligned :
    adjClusterRef_P2_12.isValid = true ∧
    inBriefBlock_43.blockId = "B43" ∧
    inBriefBlock_43.pillar = 2 ∧
    blockValid inBriefBlock_43 = true ∧
    inBriefBlock_43.isCrossArticle = false ∧
    inBriefBlock_43.bodyIds = List.range' 1536 54 ∧
    inBriefBlock_43.inBriefIds = List.range' 1590 11 ∧
    adjHolyOrdersNodes.length = 68 ∧
    adjHolyOrdersNodes.map (·.cccId) = List.range' 1533 68 ∧
    adjHolyOrdersNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 2 ∧
    adjHolyOrdersNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 66 ∧
    adjHolyOrdersNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjHolyOrdersNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 0 ∧
    adjHolyOrdersNodes.all nodeValid = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Track-A / Track-B Bijections & Equivalence Proofs -/

/--
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
Forward map from Track-A `EcclesialOrderName` to Track-B `EcclesialOrdoKind`.
-/
def orderNameToOrdoKind : BlindAEcclesialOrderName → BlindBEcclesialOrdoKind
  | .ordoEpiscoporum => .episcoporum
  | .ordoPresbyterorum => .presbyterorum
  | .ordoDiaconorum => .diaconorum
  | .catechumens => .catechumenorum
  | .virgins => .virginum
  | .spouses => .coniugatorum
  | .widows => .viduarum

/--
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
Inverse map from Track-B `EcclesialOrdoKind` to Track-A `EcclesialOrderName`.
-/
def ordoKindToOrderName : BlindBEcclesialOrdoKind → BlindAEcclesialOrderName
  | .episcoporum => .ordoEpiscoporum
  | .presbyterorum => .ordoPresbyterorum
  | .diaconorum => .ordoDiaconorum
  | .catechumenorum => .catechumens
  | .virginum => .virgins
  | .coniugatorum => .spouses
  | .viduarum => .widows

/--
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Exact bijection between Track-A and Track-B ecclesial order enumerations,
preserving sacramental-ordination status and `Kernel.HolyOrdersDegree` mapping.
-/
theorem canonical_blindA_blindB_order_names_equiv :
    (∀ x, ordoKindToOrderName (orderNameToOrdoKind x) = x) ∧
    (∀ y, orderNameToOrdoKind (ordoKindToOrderName y) = y) ∧
    (∀ x, x.isSacramentalOrdination = (orderNameToOrdoKind x).isSacramentalOrder) ∧
    (∀ x, x.toDegree? = (orderNameToOrdoKind x).toDegree?) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro z <;> cases z <;> rfl

/--
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
Forward map between Track-A `SacredMunus` and Track-B `MunusKind`.
-/
def munusAToB : SacredMunus → BlindBMunusKind
  | .docendi => .docendi
  | .liturgicum => .liturgicum
  | .regendi => .regendi

/--
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
Inverse map between Track-B `MunusKind` and Track-A `SacredMunus`.
-/
def munusBToA : BlindBMunusKind → SacredMunus
  | .docendi => .docendi
  | .liturgicum => .liturgicum
  | .regendi => .regendi

/--
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
Exact bijection across the threefold office (`tria munera`).
-/
theorem canonical_blindA_blindB_munera_equiv :
    (∀ x, munusBToA (munusAToB x) = x) ∧
    (∀ y, munusAToB (munusBToA y) = y) := by
  refine ⟨?_, ?_⟩ <;> intro z <;> cases z <;> rfl

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Forward map between Track-A `OrdinationTradition` and Track-B `ChurchDisciplineTradition`.
-/
def traditionAToB : OrdinationTradition → BlindBTradition
  | .latinWest => .latinChurch
  | .easternChurches => .easternChurches

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Inverse map between Track-B `ChurchDisciplineTradition` and Track-A `OrdinationTradition`.
-/
def traditionBToA : BlindBTradition → OrdinationTradition
  | .latinChurch => .latinWest
  | .easternChurches => .easternChurches

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Exact bijection across Latin and Eastern ordination traditions.
-/
theorem canonical_blindA_blindB_traditions_equiv :
    (∀ x, traditionBToA (traditionAToB x) = x) ∧
    (∀ y, traditionAToB (traditionBToA y) = y) := by
  refine ⟨?_, ?_⟩ <;> intro z <;> cases z <;> rfl

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
Forward map between Track-A `BiologicalSex` and Track-B `CandidateSex`.
-/
def sexAToB : BiologicalSex → BlindBCandidateSex
  | .male => .male
  | .female => .female

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
Inverse map between Track-B `CandidateSex` and Track-A `BiologicalSex`.
-/
def sexBToA : BlindBCandidateSex → BiologicalSex
  | .male => .male
  | .female => .female

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
Exact bijection between Track-A and Track-B biological sex carriers.
-/
theorem canonical_blindA_blindB_sex_equiv :
    (∀ x, sexBToA (sexAToB x) = x) ∧
    (∀ y, sexAToB (sexBToA y) = y) := by
  refine ⟨?_, ?_⟩ <;> intro z <;> cases z <;> rfl

/--
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
Both tracks agree identically with `Kernel.HolyOrdersDegree.isSacerdotal`.
-/
theorem canonical_blindA_blindB_sacerdotal_equiv (d : HolyOrdersDegree) :
    (FormalCCC.BlindB.Pillar2.HolyOrders.degreeProfile d).isSacerdotal = d.isSacerdotal ∧
    (d.isSacerdotal = true ↔ d = .episcopate ∨ d = .presbyterate) :=
  ⟨FormalCCC.BlindB.Pillar2.HolyOrders.degreeProfile_matches_kernel_sacerdotal d,
   FormalCCC.BlindA.Pillar2.HolyOrders.sacerdotal_iff_episcopate_or_presbyterate d⟩

/--
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Exact agreement between Track-A and Track-B celibacy discipline checks when an
unmarried candidate freely accepts and publicly intends celibacy.
-/
theorem canonical_celibacy_discipline_agreement
    (t : OrdinationTradition) (d : HolyOrdersDegree) (isPerm : Bool)
    (s : OrdinationSubject)
    (hcel : s.isMarried = false →
      s.freelyAcceptsCelibacy = true ∧ s.publicCelibacyIntention = true) :
    FormalCCC.BlindA.Pillar2.HolyOrders.satisfiesCelibacyDiscipline t d s isPerm =
    FormalCCC.BlindB.Pillar2.HolyOrders.celibacyDisciplinePermits
      (traditionAToB t) d (if s.isMarried then .married else .celibate) isPerm := by
  cases hm : s.isMarried with
  | true =>
      cases t <;> cases d <;> cases isPerm <;>
        simp [FormalCCC.BlindA.Pillar2.HolyOrders.satisfiesCelibacyDiscipline,
          FormalCCC.BlindB.Pillar2.HolyOrders.celibacyDisciplinePermits,
          traditionAToB, hm]
  | false =>
      have ⟨hf, hp⟩ := hcel hm
      cases t <;> cases d <;> cases isPerm <;>
        simp [FormalCCC.BlindA.Pillar2.HolyOrders.satisfiesCelibacyDiscipline,
          FormalCCC.BlindB.Pillar2.HolyOrders.celibacyDisciplinePermits,
          traditionAToB, hm, hf, hp] <;> rfl

/-! ## Section 3: Unconstrained Canonical Model (`Ω₀`-Ready & Mutant-Ready) -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Unconstrained canonical data model for `P2_12_HolyOrders`.
Holds ONLY data carriers, records, predicates, and `Prop` fields (no hard doctrinal
proof obligations), enabling both direct `= rfl` projection from `Ω₀` and
counterfeit `M_heretic` mutant models refuted exclusively by `CanonicalHolyOrdersBody`.
-/
structure CanonicalHolyOrdersModel where
  -- Shared `Ω₀` Kernel projections (all bind by `rfl` in Stage 3)
  trinity : TrinitarianOntology
  ecclesial : EcclesialCommunion
  hypostaticUnion : HypostaticUnion
  holyOrdersConfig : HolyOrdersConfig
  -- Decoupled `Person` carrier (binds to `Ω₀.Person` by `rfl`; grace never reads `isBaptized`)
  Person : Type
  personIsLiving : Person → Prop
  personIsBaptized : Person → Prop
  personHasSanctifyingGrace : Person → Prop
  personHasBaptismCharacter : Person → Prop
  personIsConfirmed : Person → Prop
  personIsOrdained : Person → Prop
  personHasOrdersCharacter : Person → Prop
  personIsBishop : Person → Prop
  personIsMarriedInCovenant : Person → Prop
  -- Orthogonal attributes beyond `CanonicalPersonLedger`
  personSex : Person → BiologicalSex
  personExerciseStatus : Person → ExerciseStatus
  personOrdainedDegree : Person → Option HolyOrdersDegree
  personFreelyAcceptsCelibacy : Person → Bool
  personPublicCelibacyIntention : Person → Bool
  personSuitabilityRecognized : Person → Bool
  personCalledByChurchAuthority : Person → Bool
  personClaimsOfficeAsRight : Person → Bool
  -- Sample `Person` witnesses covering decoupled lifecycle states
  layCandidateInGraceSample : Person
  presbyterInGraceSample : Person
  dischargedUnworthyPriestSample : Person
  marriedEasternCandidateSample : Person
  femaleCandidateSample : Person
  -- Identity-preserving lifecycle transition functions (project `Ω₀.stepSacrament` / `Ω₀.stepAct`)
  personAfterOrdination : Person → HolyOrdersDegree → Person
  personAfterGraveSin : Person → Person
  -- Distinct carrier for clerical discharge preserving sanctifying grace
  activePriestSubject : OrdinationSubject
  dischargedPriestSubject : OrdinationSubject
  -- Unique priesthood ontology carriers (`CCC 1544..1545`, `R1_ONTOLOGY`)
  SacrificeAct : Type
  PriestAgent : Type
  christCrossSacrifice : SacrificeAct
  eucharisticCelebration : SacrificeAct
  christHighPriest : PriestAgent
  ordainedMinister : PriestAgent
  isTrueSourcePriest : PriestAgent → Prop
  participatesAsMinister : PriestAgent → Prop
  -- Chapter intro & service orientation (`CCC 1533..1535`)
  initiation : InitiationFoundation
  serviceProfile : ServiceOfCommunionProfile
  serviceOrientationHolyOrders : ServiceSacramentOrientation
  -- Apostolic concept, designation mode & Old Covenant (`CCC 1536..1543`)
  apostolicMinistry : ApostolicMinistrySpec
  ordinationConcept : OrdinationConcept
  designationModeUsed : DesignationMode
  oldCovenant : OldCovenantPriesthood
  -- One priesthood, participation modes & representation (`CCC 1544..1553`)
  christPriesthood : ChristUniquePriesthoodOntology
  twoPriesthoods : TwoPriesthoodsRelation
  representation : MinisterialRepresentation
  bishopIsTyposTouPatros : Bool
  -- Three degrees & collegial / diaconal structures (`CCC 1554..1571`)
  triad : OrganicMinistryTriad
  episcopate : EpiscopateProfile
  presbyterate : PresbyterateProfile
  diaconate : DiaconateProfile
  bishopCollegialStatus : EpiscopalCollegialStatus
  presbyteriumBond : PresbyteriumBond
  diaconalScope : DiaconalServiceScope
  -- Celebration & essential rite (`CCC 1572..1574`)
  setting : OrdinationLiturgicalSetting
  tradition : OrdinationTradition
  preparatoryRites : List AdditionalRiteKind
  explanatoryRites : List AdditionalRiteKind
  bishopImposesHandsOnHead : Bool
  consecratoryPrayerAsksSpiritGifts : Bool
  episcopateSampleCfg : HolyOrdersConfig
  presbyterateSampleCfg : HolyOrdersConfig
  diaconateSampleCfg : HolyOrdersConfig
  invalidNonBishopSampleCfg : HolyOrdersConfig
  -- Apostolic minister, celibacy & post-ordination marriage (`CCC 1575..1580`)
  apostolicMinister : ApostolicMinister
  latinCelibacyRuleActive : Prop
  celibacyIndependentOfValidity : Prop
  additionalRitesDoNotAlterValidity : Prop
  -- *Ex opere operato*, effects & call to holiness (`CCC 1581..1589`)
  unworthyEfficacy : UnworthyMinisterEfficacy
  bishopEffects : OrdinationEffects
  presbyterEffects : OrdinationEffects
  deaconEffects : OrdinationEffects
  holinessCall : HolinessCallObligation
  -- Toggleable doctrinal proposition fields for mutant isolation
  postOrdinationMarriageBlocked : Prop
  noIndividualRightClaim : Prop
  unworthyMinisterValidInKernel : Prop
  -- Toggleable flag for `B43` triad organic necessity (deliberately excluded from `Body`)
  triadIrreplaceableClaim : Prop

/--
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
Derived validity predicate for an ordination celebration on `CanonicalHolyOrdersModel`.
-/
def CanonicalHolyOrdersModel.celebrationIsValid (M : CanonicalHolyOrdersModel) : Bool :=
  M.presbyterateSampleCfg.isValid &&
  M.bishopImposesHandsOnHead &&
  M.consecratoryPrayerAsksSpiritGifts

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
Ordinary recipient validity check on `M.Person`: living, baptized, male.
-/
def CanonicalHolyOrdersModel.isValidOrdinand (M : CanonicalHolyOrdersModel) (p : M.Person) : Prop :=
  M.personIsLiving p ∧ M.personIsBaptized p ∧ M.personSex p = .male

/--
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
Ecclesial call check on `M.Person`: suitability recognized, authority called, no self-claim right.
-/
def CanonicalHolyOrdersModel.isDulyCalled (M : CanonicalHolyOrdersModel) (p : M.Person) : Bool :=
  M.personSuitabilityRecognized p && M.personCalledByChurchAuthority p && !M.personClaimsOfficeAsRight p

/--
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
Helper checking whether a person carries an indelible Holy Orders character via `OrdinationSubject`.
-/
def CanonicalHolyOrdersModel.subjectCanMarryAfterOrdination (s : OrdinationSubject) : Bool :=
  !s.hasIndelibleHolyOrdersCharacter

/-! ## Section 4: Doctrinal Constraint Bundle (`CanonicalHolyOrdersBody`) -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL
@provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
@provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
@provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL
@provenance ccc_id=1549 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL
@provenance ccc_id=1551 span=0..655 register=R2_SACRAMENTAL
@provenance ccc_id=1552 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1555 span=0..395 register=R2_SACRAMENTAL
@provenance ccc_id=1556 span=0..294 register=R2_SACRAMENTAL
@provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1560 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1561 span=0..255 register=R2_SACRAMENTAL
@provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL
@provenance ccc_id=1563 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1565 span=0..388 register=R2_SACRAMENTAL
@provenance ccc_id=1566 span=0..605 register=R2_SACRAMENTAL
@provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL
@provenance ccc_id=1568 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL
@provenance ccc_id=1572 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
@provenance ccc_id=1575 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
@provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
@provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL
@provenance ccc_id=1586 span=0..1231 register=R2_SACRAMENTAL
@provenance ccc_id=1587 span=0..737 register=R2_SACRAMENTAL
@provenance ccc_id=1588 span=0..238 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Doctrinal constraint bundle enforcing `CCC 1533..1589` on a `CanonicalHolyOrdersModel`,
deliberately excluding the six external `B43` bridge conclusions (`IP-1880..IP-1885`).
-/
structure CanonicalHolyOrdersBody (M : CanonicalHolyOrdersModel) : Prop where
  -- Shared Kernel singleton coherence
  hypostaticUnion_trinity_eq : M.hypostaticUnion.trinity = M.trinity
  ecclesial_petrine_primacy : M.ecclesial.foundation.petrinePrimacyAndSuccession = true
  ecclesial_college_communion : M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = true
  holyOrdersConfig_valid : M.holyOrdersConfig.isValid = true
  holyOrdersConfig_isPresbyterate : M.holyOrdersConfig.degree = .presbyterate
  presbyterateSampleCfg_eq : M.presbyterateSampleCfg = M.holyOrdersConfig
  -- Chapter intro (`CCC 1533..1535`)
  initiation_canonical : M.initiation.isCanonical = true
  serviceProfile_canonical : M.serviceProfile.isCanonical = true
  serviceOrientation_holyOrders :
    M.serviceOrientationHolyOrders.sacrament = .holyOrders ∧
    M.serviceOrientationHolyOrders.orderedToOthersSalvation = true ∧
    M.serviceOrientationHolyOrders.requiresPriorInitiation = true
  -- Apostolic concept & Old Covenant (`CCC 1536..1543`)
  apostolicMinistry_canonical :
    M.apostolicMinistry.continuesApostolicMission = true ∧
    M.apostolicMinistry.enduresUntilEndOfTime = true ∧
    M.apostolicMinistry.degreeCount = 3 ∧
    M.apostolicMinistry.includesEpiscopate = true ∧
    M.apostolicMinistry.includesPresbyterate = true ∧
    M.apostolicMinistry.includesDiaconate = true
  ordinationConcept_canonical : M.ordinationConcept.isCanonical = true
  designation_is_sacramental_ordination : M.designationModeUsed = .sacramentalOrdination
  oldCovenant_canonical : M.oldCovenant.isCanonical = true
  -- Unique priesthood ontology (`CCC 1544..1545`, `R1_ONTOLOGY`)
  distinct_ritual_moment : M.christCrossSacrifice ≠ M.eucharisticCelebration
  distinct_priest_agent : M.christHighPriest ≠ M.ordainedMinister
  only_christ_is_source : ∀ a, M.isTrueSourcePriest a ↔ a = M.christHighPriest
  minister_participates_without_rivalry :
    M.participatesAsMinister M.ordainedMinister ∧ ¬ M.isTrueSourcePriest M.ordainedMinister
  christPriesthood_canonical : M.christPriesthood.isCanonical = true
  -- Two priesthoods & ministerial representation (`CCC 1546..1553`)
  twoPriesthoods_canonical : M.twoPriesthoods.isCanonical = true
  representation_canonical : M.representation.isCanonical = true
  representation_typos_tou_patros : M.bishopIsTyposTouPatros = true
  -- Three degrees (`CCC 1554..1571`; excludes `IP-1881` Ignatian necessity claim)
  triad_three_degrees :
    M.triad.episcopateDegree = .episcopate ∧
    M.triad.presbyterateDegree = .presbyterate ∧
    M.triad.diaconateDegree = .diaconate ∧
    M.triad.allThreeConferredByOrdination = true
  episcopate_canonical : M.episcopate.isCanonical = true
  presbyterate_canonical : M.presbyterate.isCanonical = true
  diaconate_canonical : M.diaconate.isCanonical = true
  bishop_college_lawfully_installed : M.bishopCollegialStatus.isLawfullyInstalled = true
  presbyterium_regular_exercise : M.presbyteriumBond.isRegularExercise = true
  diaconal_under_bishop_authority : M.diaconalScope.underBishopAuthority = true
  -- Celebration & essential rite (`CCC 1572..1574`)
  setting_canonical : M.setting.isCanonical = true
  setting_matches_degree : M.setting.degree = M.presbyterateSampleCfg.degree
  celebration_valid : M.celebrationIsValid = true
  episcopateSample_valid :
    M.episcopateSampleCfg.isValid = true ∧ M.episcopateSampleCfg.degree = .episcopate
  diaconateSample_valid :
    M.diaconateSampleCfg.isValid = true ∧ M.diaconateSampleCfg.degree = .diaconate
  invalidNonBishopSample_rejected :
    M.invalidNonBishopSampleCfg.isValid = false ∧
    M.invalidNonBishopSampleCfg.baseConfig.minister.role ≠ .bishop
  additional_rites_invariant : M.additionalRitesDoNotAlterValidity
  -- Minister, decoupled subject states, call & celibacy (`CCC 1575..1580`)
  apostolic_minister_valid :
    M.apostolicMinister.ministerConfig.role = .bishop ∧
    M.apostolicMinister.inApostolicSuccessionLine = true ∧
    M.apostolicMinister.christContinuesActingThrough = true
  lay_candidate_state :
    M.personIsLiving M.layCandidateInGraceSample ∧
    M.personIsBaptized M.layCandidateInGraceSample ∧
    M.personIsConfirmed M.layCandidateInGraceSample ∧
    M.personHasSanctifyingGrace M.layCandidateInGraceSample ∧
    ¬ M.personIsOrdained M.layCandidateInGraceSample ∧
    ¬ M.personHasOrdersCharacter M.layCandidateInGraceSample ∧
    M.personSex M.layCandidateInGraceSample = .male ∧
    ¬ M.personIsMarriedInCovenant M.layCandidateInGraceSample ∧
    M.personFreelyAcceptsCelibacy M.layCandidateInGraceSample = true ∧
    M.personPublicCelibacyIntention M.layCandidateInGraceSample = true ∧
    M.isDulyCalled M.layCandidateInGraceSample = true
  presbyter_in_grace_state :
    M.personIsLiving M.presbyterInGraceSample ∧
    M.personIsBaptized M.presbyterInGraceSample ∧
    M.personIsConfirmed M.presbyterInGraceSample ∧
    M.personHasSanctifyingGrace M.presbyterInGraceSample ∧
    M.personIsOrdained M.presbyterInGraceSample ∧
    M.personHasOrdersCharacter M.presbyterInGraceSample ∧
    M.personSex M.presbyterInGraceSample = .male ∧
    M.personOrdainedDegree M.presbyterInGraceSample = some .presbyterate ∧
    M.personExerciseStatus M.presbyterInGraceSample = .activeMinistry
  discharged_unworthy_priest_state :
    M.personIsLiving M.dischargedUnworthyPriestSample ∧
    M.personIsBaptized M.dischargedUnworthyPriestSample ∧
    ¬ M.personHasSanctifyingGrace M.dischargedUnworthyPriestSample ∧
    M.personIsOrdained M.dischargedUnworthyPriestSample ∧
    M.personHasOrdersCharacter M.dischargedUnworthyPriestSample ∧
    M.personExerciseStatus M.dischargedUnworthyPriestSample = .dischargedOrProhibited
  married_eastern_candidate_state :
    M.personIsLiving M.marriedEasternCandidateSample ∧
    M.personIsBaptized M.marriedEasternCandidateSample ∧
    M.personSex M.marriedEasternCandidateSample = .male ∧
    M.personIsMarriedInCovenant M.marriedEasternCandidateSample
  female_candidate_state :
    M.personIsLiving M.femaleCandidateSample ∧
    M.personIsBaptized M.femaleCandidateSample ∧
    M.personSex M.femaleCandidateSample = .female
  samples_distinct :
    M.layCandidateInGraceSample ≠ M.presbyterInGraceSample ∧
    M.presbyterInGraceSample ≠ M.dischargedUnworthyPriestSample ∧
    M.layCandidateInGraceSample ≠ M.femaleCandidateSample
  latin_celibacy_rule : M.latinCelibacyRuleActive
  celibacy_distinct_from_validity : M.celibacyIndependentOfValidity
  post_ordination_marriage_blocked : M.postOrdinationMarriageBlocked
  no_claim_right : M.noIndividualRightClaim
  -- Indelible character, discharge & *ex opere operato* (`CCC 1581..1584`)
  ordination_imprints_character_preserves_grace :
    let p' := M.personAfterOrdination M.layCandidateInGraceSample .presbyterate
    M.personIsBaptized p' ∧
    M.personHasSanctifyingGrace p' ∧
    M.personHasOrdersCharacter p'
  grave_sin_clears_grace_keeps_character :
    let p' := M.personAfterGraveSin M.presbyterInGraceSample
    M.personIsBaptized p' ∧
    ¬ M.personHasSanctifyingGrace p' ∧
    M.personHasOrdersCharacter p'
  discharge_preserves_character_and_grace :
    M.activePriestSubject.hasIndelibleHolyOrdersCharacter = true ∧
    M.activePriestSubject.hasSanctifyingGrace = true ∧
    M.dischargedPriestSubject =
      FormalCCC.BlindA.Pillar2.HolyOrders.dischargeFromExercise M.activePriestSubject
  unworthy_efficacy_canonical :
    M.unworthyEfficacy.ministerInGrace = false ∧
    M.unworthyEfficacy.christActsUltimately = true ∧
    M.unworthyEfficacy.giftRemainsPure = true ∧
    M.unworthyEfficacy.validityPreserved = true
  unworthy_valid_in_kernel : M.unworthyMinisterValidInKernel
  -- Proper effects & call to holiness (`CCC 1585..1589`)
  bishopEffects_canonical :
    M.bishopEffects.isCanonical = true ∧ M.bishopEffects.degree = .episcopate
  presbyterEffects_canonical :
    M.presbyterEffects.isCanonical = true ∧ M.presbyterEffects.degree = .presbyterate
  deaconEffects_canonical :
    M.deaconEffects.isCanonical = true ∧ M.deaconEffects.degree = .diaconate
  holinessCall_canonical :
    M.holinessCall.callsToInteriorConversion = true ∧
    M.holinessCall.callsToConformLifeToChrist = true ∧
    M.holinessCall.holinessRequiredForValidSacrament = false

/-! ## Section 5: Core Adjudicated Coherence & Anti-Collapse Theorems -/

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
Projects any canonical adjudicated model directly into Track-B's `UniquePriesthoodOntology`.
-/
def canonical_to_blindB_unique_priesthood
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    BlindBUniquePriesthood where
  SacrificeAct := M.SacrificeAct
  PriestAgent := M.PriestAgent
  christCrossSacrifice := M.christCrossSacrifice
  eucharisticCelebration := M.eucharisticCelebration
  distinctRitualMoment := H.distinct_ritual_moment
  christHighPriest := M.christHighPriest
  ordainedMinister := M.ordainedMinister
  distinctAgent := H.distinct_priest_agent
  isTrueSourcePriest := M.isTrueSourcePriest
  participatesAsMinister := M.participatesAsMinister
  onlyChristIsSource := H.only_christ_is_source
  ministerParticipatesWithoutRivalry := H.minister_participates_without_rivalry
  fulfilledMelchizedekFigure := M.christPriesthood.prefiguredBy == .melchizedek
  onceForAllPerfected := M.christPriesthood.onceForAllRedemptiveSacrifice
  madePresentInEucharist := M.christPriesthood.madePresentInEucharist
  diminishesUniqueness := M.christPriesthood.ministerialParticipationDiminishesUniqueness
  uniquenessPreserved := by
    have hcp := H.christPriesthood_canonical
    simp only [FormalCCC.BlindA.Pillar2.HolyOrders.ChristUniquePriesthoodOntology.isCanonical,
      Bool.and_eq_true, Bool.not_eq_true'] at hcp
    exact hcp.1.2

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
Projects any canonical adjudicated model directly into Track-A's `HolyOrdersBody`.
-/
def canonical_to_blindA_holyOrdersBody
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    BlindAHolyOrdersBody where
  initiation := M.initiation
  serviceProfile := M.serviceProfile
  concept := M.ordinationConcept
  oldCovenant := M.oldCovenant
  christPriesthood := M.christPriesthood
  twoPriesthoods := M.twoPriesthoods
  representation := M.representation
  triad := M.triad
  episcopate := M.episcopate
  presbyterate := M.presbyterate
  diaconate := M.diaconate
  celebration :=
    { essential := M.presbyterateSampleCfg
      setting := M.setting
      tradition := M.tradition
      preparatoryRites := M.preparatoryRites
      explanatoryRites := M.explanatoryRites
      settingMatchesDegree := H.setting_matches_degree
      bishopImposesHandsOnHead := M.bishopImposesHandsOnHead
      consecratoryPrayerAsksSpiritGifts := M.consecratoryPrayerAsksSpiritGifts }
  bishopEffects := M.bishopEffects
  presbyterEffects := M.presbyterEffects
  deaconEffects := M.deaconEffects

/--
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
Non-collapse theorem: Christ's unique sacrifice and priesthood remain distinct from
the Eucharistic celebration and the human ordained minister.
-/
theorem adjudicated_unique_priesthood_non_collapse
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    M.christCrossSacrifice ≠ M.eucharisticCelebration ∧
    M.christHighPriest ≠ M.ordainedMinister ∧
    M.participatesAsMinister M.ordainedMinister ∧
    ¬ M.isTrueSourcePriest M.ordainedMinister ∧
    M.christPriesthood.ministerialParticipationDiminishesUniqueness = false := by
  have hb := FormalCCC.BlindB.Pillar2.HolyOrders.minister_not_rival_source_priest
    (canonical_to_blindB_unique_priesthood M H)
  exact ⟨H.distinct_ritual_moment, hb.2.2.1, hb.1, hb.2.1, hb.2.2.2⟩

/--
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Decoupling theorem: `isBaptized`, `hasSanctifyingGrace`, `hasIndelibleHolyOrdersCharacter`,
`exerciseStatus`, and `biologicalSex` are pairwise independent across canonical witnesses.
-/
theorem adjudicated_state_and_sex_decoupled
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    (M.personIsBaptized M.layCandidateInGraceSample ∧
     M.personHasSanctifyingGrace M.layCandidateInGraceSample ∧
     ¬ M.personHasOrdersCharacter M.layCandidateInGraceSample) ∧
    (M.personIsBaptized M.dischargedUnworthyPriestSample ∧
     ¬ M.personHasSanctifyingGrace M.dischargedUnworthyPriestSample ∧
     M.personHasOrdersCharacter M.dischargedUnworthyPriestSample ∧
     M.personExerciseStatus M.dischargedUnworthyPriestSample = .dischargedOrProhibited) ∧
    (M.personSex M.femaleCandidateSample = .female ∧
     ¬ M.isValidOrdinand M.femaleCandidateSample) ∧
    (M.dischargedPriestSubject.hasIndelibleHolyOrdersCharacter = true ∧
     M.dischargedPriestSubject.exerciseStatus = .dischargedOrProhibited ∧
     M.dischargedPriestSubject.hasSanctifyingGrace = true) := by
  refine ⟨⟨H.lay_candidate_state.2.1, H.lay_candidate_state.2.2.2.1,
           H.lay_candidate_state.2.2.2.2.2.1⟩,
          ⟨H.discharged_unworthy_priest_state.2.1,
           H.discharged_unworthy_priest_state.2.2.1,
           H.discharged_unworthy_priest_state.2.2.2.2.1,
           H.discharged_unworthy_priest_state.2.2.2.2.2⟩,
          ⟨H.female_candidate_state.2.2, ?_⟩, ?_⟩
  · intro hv
    have hm := hv.2.2
    rw [H.female_candidate_state.2.2] at hm
    cases hm
  · rw [H.discharge_preserves_character_and_grace.2.2]
    have hd := FormalCCC.BlindA.Pillar2.HolyOrders.discharge_preserves_indelible_character
      M.activePriestSubject H.discharge_preserves_character_and_grace.1
    exact ⟨hd.1, hd.2.1, hd.2.2.2.trans H.discharge_preserves_character_and_grace.2.1⟩

/--
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
All three degrees require a bishop minister via `Kernel.holyOrders_requires_bishop_minister`,
and the non-bishop sample is rejected by the Kernel.
-/
theorem adjudicated_bishop_only_validity
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    M.episcopateSampleCfg.baseConfig.minister.role = .bishop ∧
    M.presbyterateSampleCfg.baseConfig.minister.role = .bishop ∧
    M.diaconateSampleCfg.baseConfig.minister.role = .bishop ∧
    M.invalidNonBishopSampleCfg.isValid = false :=
  ⟨holyOrders_requires_bishop_minister H.episcopateSample_valid.1,
   holyOrders_requires_bishop_minister (by rw [H.presbyterateSampleCfg_eq]; exact H.holyOrdersConfig_valid),
   holyOrders_requires_bishop_minister H.diaconateSample_valid.1,
   H.invalidNonBishopSample_rejected.1⟩

/--
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
Anti-Donatist invariance directly lifting `Kernel.valid_independent_of_minister_holiness`
onto `M.holyOrdersConfig`.
-/
theorem adjudicated_ex_opere_operato_invariance
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) (g : Bool) :
    ({ M.holyOrdersConfig with
        baseConfig :=
          { M.holyOrdersConfig.baseConfig with
              minister := { M.holyOrdersConfig.baseConfig.minister with isInStateOfGrace := g } } }).isValid =
    true := by
  rw [FormalCCC.BlindA.Pillar2.HolyOrders.unworthy_minister_does_not_invalidate_orders
    M.holyOrdersConfig g]
  exact H.holyOrdersConfig_valid

/-! ## Section 6: *In Brief* `B43` (`CCC 1590..1600`) Bridges & Entailments -/

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Container of the six *In Brief* `B43` target propositions that require explicit
background bridge premises (`IP-1880..IP-1885`).
-/
structure HolyOrdersInBriefPredicates (M : CanonicalHolyOrdersModel) where
  inBrief1590_paulineWitnessLayingHands : Prop
  inBrief1593_ignatianOrganicNecessity : Prop
  inBrief1594_collegeUnderPetrineSuccessor : Prop
  inBrief1595_parishOrDeterminateOfficeCharge : Prop
  inBrief1596_diaconalServiceUnifiedUnderBishop : Prop
  inBrief1599_latinPresbyterFreePublicCelibacy : Prop

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
Explicit bundle of all six implicit premises isolated in
`FormalCCC.ImplicitPremises.Pillar2.HolyOrders` (`IP-1880..IP-1885`).
-/
structure HolyOrdersBridges
    (M : CanonicalHolyOrdersModel) (IB : HolyOrdersInBriefPredicates M) : Prop where
  ip1880 : IP1880_PaulineApostolicTestimonyBridge
    (M.ordinationConcept.visibleSignLayingHandsAndPrayer = true)
    (M.apostolicMinistry.continuesApostolicMission = true)
    (M.apostolicMinistry.includesEpiscopate = true ∧ M.apostolicMinistry.includesPresbyterate = true)
    IB.inBrief1590_paulineWitnessLayingHands
  ip1881 : IP1881_IgnatianOrganicNecessityBridge
    (M.triad.allThreeConferredByOrdination = true)
    (M.triad.episcopateDegree ≠ M.triad.presbyterateDegree ∧
     M.triad.presbyterateDegree ≠ M.triad.diaconateDegree ∧
     M.triad.episcopateDegree ≠ M.triad.diaconateDegree)
    IB.inBrief1593_ignatianOrganicNecessity
  ip1882 : IP1882_PetrineCollegialAuthorityBridge
    M.ecclesial
    (M.episcopate.fullnessOfHolyOrders = true ∧ M.episcopate.inHierarchicalCommunionWithCollege = true)
    (M.episcopate.visibleHeadOfParticularChurch = true)
    IB.inBrief1594_collegeUnderPetrineSuccessor
  ip1883 : IP1883_ParishDeterminateOfficeBridge
    (M.presbyterate.coWorkerOfEpiscopalOrder = true)
    (M.presbyterate.memberOfDiocesanPresbyterium = true)
    (M.presbyterate.dependentOnBishopCommunion = true)
    IB.inBrief1595_parishOrDeterminateOfficeCharge
  ip1884 : IP1884_DiaconalAuthoritySynthesisBridge
    (M.diaconate.ordainedUntoPriesthood = false)
    (M.diaconate.proclaimsGospelAndPreaches = true ∧ M.diaconate.dedicatesToCharityMinistries = true)
    IB.inBrief1596_diaconalServiceUnifiedUnderBishop
  ip1885 : IP1885_LatinPresbyterCelibacyNormBridge
    M.latinCelibacyRuleActive
    (¬ M.personIsMarriedInCovenant M.layCandidateInGraceSample)
    IB.inBrief1599_latinPresbyterFreePublicCelibacy

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
*In Brief* `1590` entailment consuming `IP-1880`.
-/
theorem body_entails_inBrief1590
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M)
    (IB : HolyOrdersInBriefPredicates M) (B : HolyOrdersBridges M IB) :
    M.ordinationConcept.visibleSignLayingHandsAndPrayer = true ∧
    IB.inBrief1590_paulineWitnessLayingHands := by
  have hc := H.ordinationConcept_canonical
  simp only [FormalCCC.BlindA.Pillar2.HolyOrders.OrdinationConcept.isCanonical, Bool.and_eq_true] at hc
  refine ⟨hc.2, B.ip1880.pastoralEpistlesAttestOrdination hc.2 H.apostolicMinistry_canonical.1
    ⟨H.apostolicMinistry_canonical.2.2.2.1, H.apostolicMinistry_canonical.2.2.2.2.1⟩⟩

/--
@provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL
*In Brief* `1591` entailment (purely body-derived, zero bridge needed).
-/
theorem body_entails_inBrief1591
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    M.twoPriesthoods.bothShareOnePriesthoodOfChrist = true ∧
    M.twoPriesthoods.ministerialServesCommon = true ∧
    M.representation.actsInPersonaChristiCapitis = true :=
  FormalCCC.BlindA.Pillar2.HolyOrders.inBrief_1591_entailed
    (canonical_to_blindA_holyOrdersBody M H)
    H.twoPriesthoods_canonical H.representation_canonical

/--
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
*In Brief* `1592` entailment (purely body-derived, zero bridge needed).
-/
theorem body_entails_inBrief1592
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    M.twoPriesthoods.differEssentially = true ∧
    M.ordinationConcept.confersSacredPowerFromChrist = true ∧
    M.episcopate.confersTeachingOffice = true ∧
    M.episcopate.confersSanctifyingOffice = true ∧
    M.episcopate.confersRulingOffice = true :=
  FormalCCC.BlindA.Pillar2.HolyOrders.inBrief_1592_entailed
    (canonical_to_blindA_holyOrdersBody M H)
    H.twoPriesthoods_canonical H.ordinationConcept_canonical H.episcopate_canonical

/--
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
*In Brief* `1593` entailment consuming `IP-1881`.
-/
theorem body_entails_inBrief1593
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M)
    (IB : HolyOrdersInBriefPredicates M) (B : HolyOrdersBridges M IB) :
    M.triad.episcopateDegree = .episcopate ∧
    M.triad.presbyterateDegree = .presbyterate ∧
    M.triad.diaconateDegree = .diaconate ∧
    IB.inBrief1593_ignatianOrganicNecessity := by
  rcases H.triad_three_degrees with ⟨he, hp, hd, hall⟩
  have hdist :
      M.triad.episcopateDegree ≠ M.triad.presbyterateDegree ∧
      M.triad.presbyterateDegree ≠ M.triad.diaconateDegree ∧
      M.triad.episcopateDegree ≠ M.triad.diaconateDegree := by
    rw [he, hp, hd]
    exact FormalCCC.BlindA.Pillar2.HolyOrders.three_degrees_pairwise_distinct
  exact ⟨he, hp, hd, B.ip1881.threeDegreesAreOrganicallyIrreplaceable hall hdist⟩

/--
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
*In Brief* `1594` entailment consuming `IP-1882`.
-/
theorem body_entails_inBrief1594
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M)
    (IB : HolyOrdersInBriefPredicates M) (B : HolyOrdersBridges M IB) :
    M.episcopate.fullnessOfHolyOrders = true ∧
    M.episcopate.inHierarchicalCommunionWithCollege = true ∧
    M.episcopate.visibleHeadOfParticularChurch = true ∧
    IB.inBrief1594_collegeUnderPetrineSuccessor := by
  have he := H.episcopate_canonical
  simp only [FormalCCC.BlindA.Pillar2.HolyOrders.EpiscopateProfile.isCanonical, Bool.and_eq_true] at he
  have hfull : M.episcopate.fullnessOfHolyOrders = true := he.1.1.1.1.1.1.1.1.2
  have hcol : M.episcopate.inHierarchicalCommunionWithCollege = true := he.1.1.1.1.2
  have hhead : M.episcopate.visibleHeadOfParticularChurch = true := he.1.1.2
  refine ⟨hfull, hcol, hhead,
    B.ip1882.collegeActsUnderPetrineHead
      H.ecclesial_petrine_primacy
      H.ecclesial_college_communion
      ⟨hfull, hcol⟩ hhead⟩

/--
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
*In Brief* `1595` entailment consuming `IP-1883`.
-/
theorem body_entails_inBrief1595
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M)
    (IB : HolyOrdersInBriefPredicates M) (B : HolyOrdersBridges M IB) :
    M.presbyterate.coWorkerOfEpiscopalOrder = true ∧
    M.presbyterate.memberOfDiocesanPresbyterium = true ∧
    M.presbyterate.dependentOnBishopCommunion = true ∧
    IB.inBrief1595_parishOrDeterminateOfficeCharge := by
  have hp := H.presbyterate_canonical
  simp only [FormalCCC.BlindA.Pillar2.HolyOrders.PresbyterateProfile.isCanonical, Bool.and_eq_true] at hp
  exact ⟨hp.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2,
    B.ip1883.presbyterReceivesParishOrOffice
      hp.1.1.1.1.1.1.1.1.1.2 hp.1.1.1.2 hp.1.1.2⟩

/--
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
*In Brief* `1596` entailment consuming `IP-1884`.
-/
theorem body_entails_inBrief1596
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M)
    (IB : HolyOrdersInBriefPredicates M) (B : HolyOrdersBridges M IB) :
    M.diaconate.ordainedUntoPriesthood = false ∧
    M.diaconate.proclaimsGospelAndPreaches = true ∧
    M.diaconate.dedicatesToCharityMinistries = true ∧
    M.deaconEffects.diaconalLiturgyGospelCharityGrace = true ∧
    IB.inBrief1596_diaconalServiceUnifiedUnderBishop := by
  have h1596 := FormalCCC.BlindA.Pillar2.HolyOrders.inBrief_1596_entailed
    (canonical_to_blindA_holyOrdersBody M H)
    H.diaconate_canonical H.deaconEffects_canonical.1 H.deaconEffects_canonical.2
  exact ⟨h1596.1, h1596.2.1, h1596.2.2.1, h1596.2.2.2,
    B.ip1884.synthesizeDiakoniaUnderBishop h1596.1 ⟨h1596.2.1, h1596.2.2.1⟩⟩

/--
@provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL
*In Brief* `1597` entailment (purely body-derived via `Kernel.holyOrders_imprints_character`).
-/
theorem body_entails_inBrief1597
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    M.presbyterateSampleCfg.layingOnOfHands = true ∧
    M.presbyterateSampleCfg.consecratoryPrayerSpoken = true ∧
    (evaluateSacrament M.presbyterateSampleCfg.baseConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament M.presbyterateSampleCfg.baseConfig).character.indelible = true :=
  FormalCCC.BlindA.Pillar2.HolyOrders.inBrief_1597_entailed
    (canonical_to_blindA_holyOrdersBody M H) H.celebration_valid

/--
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
*In Brief* `1598` entailment (purely body-derived, decoupled `isBaptized` / `biologicalSex` / call).
-/
theorem body_entails_inBrief1598
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    M.isValidOrdinand M.layCandidateInGraceSample ∧
    M.isDulyCalled M.layCandidateInGraceSample = true ∧
    M.presbyterateSampleCfg.candidateIsBaptizedMale = true :=
  ⟨⟨H.lay_candidate_state.1, H.lay_candidate_state.2.1, H.lay_candidate_state.2.2.2.2.2.2.1⟩,
   H.lay_candidate_state.2.2.2.2.2.2.2.2.2.2,
   holyOrders_requires_baptized_male (by rw [H.presbyterateSampleCfg_eq]; exact H.holyOrdersConfig_valid)⟩

/--
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
*In Brief* `1599` entailment consuming `IP-1885`.
-/
theorem body_entails_inBrief1599
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M)
    (IB : HolyOrdersInBriefPredicates M) (B : HolyOrdersBridges M IB) :
    ¬ M.personIsMarriedInCovenant M.layCandidateInGraceSample ∧
    M.personFreelyAcceptsCelibacy M.layCandidateInGraceSample = true ∧
    M.personPublicCelibacyIntention M.layCandidateInGraceSample = true ∧
    IB.inBrief1599_latinPresbyterFreePublicCelibacy :=
  ⟨H.lay_candidate_state.2.2.2.2.2.2.2.1,
   H.lay_candidate_state.2.2.2.2.2.2.2.2.1,
   H.lay_candidate_state.2.2.2.2.2.2.2.2.2.1,
   B.ip1885.freePublicCelibacyRequiredNormally
     H.latin_celibacy_rule H.lay_candidate_state.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
*In Brief* `1600` entailment (purely body-derived via `Kernel.holyOrders_requires_bishop_minister`).
-/
theorem body_entails_inBrief1600
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M) :
    M.episcopateSampleCfg.baseConfig.minister.role = .bishop ∧
    M.presbyterateSampleCfg.baseConfig.minister.role = .bishop ∧
    M.diaconateSampleCfg.baseConfig.minister.role = .bishop :=
  ⟨holyOrders_requires_bishop_minister H.episcopateSample_valid.1,
   holyOrders_requires_bishop_minister (by rw [H.presbyterateSampleCfg_eq]; exact H.holyOrdersConfig_valid),
   holyOrders_requires_bishop_minister H.diaconateSample_valid.1⟩

/--
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Combined *In Brief* `B43` entailment theorem uniting all eleven paragraphs `1590..1600`
and explicitly consuming `HolyOrdersBridges` (`IP-1880..IP-1885`).
-/
theorem body_entails_holyOrders_inBrief
    (M : CanonicalHolyOrdersModel) (H : CanonicalHolyOrdersBody M)
    (IB : HolyOrdersInBriefPredicates M) (B : HolyOrdersBridges M IB) :
    IB.inBrief1590_paulineWitnessLayingHands ∧
    M.twoPriesthoods.ministerialServesCommon = true ∧
    M.twoPriesthoods.differEssentially = true ∧
    IB.inBrief1593_ignatianOrganicNecessity ∧
    IB.inBrief1594_collegeUnderPetrineSuccessor ∧
    IB.inBrief1595_parishOrDeterminateOfficeCharge ∧
    IB.inBrief1596_diaconalServiceUnifiedUnderBishop ∧
    (evaluateSacrament M.presbyterateSampleCfg.baseConfig).character.indelible = true ∧
    M.isValidOrdinand M.layCandidateInGraceSample ∧
    IB.inBrief1599_latinPresbyterFreePublicCelibacy ∧
    M.presbyterateSampleCfg.baseConfig.minister.role = .bishop :=
  ⟨(body_entails_inBrief1590 M H IB B).2,
   (body_entails_inBrief1591 M H).2.1,
   (body_entails_inBrief1592 M H).1,
   (body_entails_inBrief1593 M H IB B).2.2.2,
   (body_entails_inBrief1594 M H IB B).2.2.2,
   (body_entails_inBrief1595 M H IB B).2.2.2,
   (body_entails_inBrief1596 M H IB B).2.2.2.2,
   (body_entails_inBrief1597 M H).2.2.2,
   (body_entails_inBrief1598 M H).1,
   (body_entails_inBrief1599 M H IB B).2.2.2,
   (body_entails_inBrief1600 M H).2.1⟩

/-! ## Section 7: Exhaustive `68/68` Structural Provenance Verification -/

/--
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1534 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1535 span=0..437 register=R2_SACRAMENTAL
@provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1538 span=0..809 register=R2_SACRAMENTAL
@provenance ccc_id=1539 span=0..434 register=R2_SACRAMENTAL
@provenance ccc_id=1540 span=0..326 register=R2_SACRAMENTAL
@provenance ccc_id=1541 span=0..601 register=R2_SACRAMENTAL
@provenance ccc_id=1542 span=0..364 register=R2_SACRAMENTAL
@provenance ccc_id=1543 span=0..533 register=R2_SACRAMENTAL
@provenance ccc_id=1544 span=0..475 register=R1_ONTOLOGY
@provenance ccc_id=1545 span=0..373 register=R1_ONTOLOGY
@provenance ccc_id=1546 span=0..439 register=R2_SACRAMENTAL
@provenance ccc_id=1547 span=0..759 register=R2_SACRAMENTAL
@provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL
@provenance ccc_id=1549 span=0..310 register=R2_SACRAMENTAL
@provenance ccc_id=1550 span=0..538 register=R2_SACRAMENTAL
@provenance ccc_id=1551 span=0..655 register=R2_SACRAMENTAL
@provenance ccc_id=1552 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1553 span=0..699 register=R2_SACRAMENTAL
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1555 span=0..395 register=R2_SACRAMENTAL
@provenance ccc_id=1556 span=0..294 register=R2_SACRAMENTAL
@provenance ccc_id=1557 span=0..324 register=R2_SACRAMENTAL
@provenance ccc_id=1558 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1559 span=0..613 register=R2_SACRAMENTAL
@provenance ccc_id=1560 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1561 span=0..255 register=R2_SACRAMENTAL
@provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL
@provenance ccc_id=1563 span=0..523 register=R2_SACRAMENTAL
@provenance ccc_id=1564 span=0..517 register=R2_SACRAMENTAL
@provenance ccc_id=1565 span=0..388 register=R2_SACRAMENTAL
@provenance ccc_id=1566 span=0..605 register=R2_SACRAMENTAL
@provenance ccc_id=1567 span=0..906 register=R2_SACRAMENTAL
@provenance ccc_id=1568 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1569 span=0..319 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1571 span=0..734 register=R2_SACRAMENTAL
@provenance ccc_id=1572 span=0..451 register=R2_SACRAMENTAL
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1574 span=0..1235 register=R2_SACRAMENTAL
@provenance ccc_id=1575 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1578 span=0..422 register=R2_SACRAMENTAL
@provenance ccc_id=1579 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1580 span=0..568 register=R2_SACRAMENTAL
@provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1584 span=0..606 register=R2_SACRAMENTAL
@provenance ccc_id=1585 span=0..153 register=R2_SACRAMENTAL
@provenance ccc_id=1586 span=0..1231 register=R2_SACRAMENTAL
@provenance ccc_id=1587 span=0..737 register=R2_SACRAMENTAL
@provenance ccc_id=1588 span=0..238 register=R2_SACRAMENTAL
@provenance ccc_id=1589 span=0..1193 register=R2_SACRAMENTAL
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1591 span=0..460 register=R2_SACRAMENTAL
@provenance ccc_id=1592 span=0..327 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1594 span=0..384 register=R2_SACRAMENTAL
@provenance ccc_id=1595 span=0..400 register=R2_SACRAMENTAL
@provenance ccc_id=1596 span=0..337 register=R2_SACRAMENTAL
@provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
Re-exports and verifies the exhaustive `68/68` provenance span list against `adjHolyOrdersNodes`.
-/
theorem adjHolyOrdersSpans_fit_pillar2 :
    FormalCCC.BlindA.Pillar2.HolyOrders.holyOrdersSpans.length = 68 ∧
    adjHolyOrdersNodes.length = 68 ∧
    FormalCCC.BlindA.Pillar2.HolyOrders.holyOrdersSpans.map (·.cccId) = List.range' 1533 68 ∧
    (List.zip FormalCCC.BlindA.Pillar2.HolyOrders.holyOrdersSpans adjHolyOrdersNodes).all
      (fun p => p.1.fitsNode p.2) = true :=
  FormalCCC.BlindA.Pillar2.HolyOrders.holyOrdersSpans_fit_pillar2

end FormalCCC.Adjudicated.Pillar2.HolyOrders
