import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar4
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar4.TheWayOfPrayer
import FormalCCC.ImplicitPremises.Pillar4.TheWayOfPrayer

/-!
Adjudicated canonical formalization of Pillar 4 Cluster `P4_05_TheWayOfPrayer`
(`CCC 2663..2682`, `inBriefBlock_75` / `B75`, `isCrossArticle := false`):
- Independent adjudication and textual audit from
  `FormalCCC.BlindA.Pillar4.TheWayOfPrayer` (`BlindB` track not assigned/present
  for this Tier 3 cluster; divergences and cross-register bridges recorded as
  `DIV-P4-05xx` in the adjudication handoff).
- Covers all `20 / 20` paragraphs (`7` `R1_ONTOLOGY`: `2664, 2665, 2666, 2667,
  2670, 2672, 2673`; `13` `R4_PASTORAL`: `2663, 2668, 2669, 2671, 2674..2682`,
  with `7` `LiturgicalPrayerAnchor` wrappers backed by Scripture/Liturgical
  footnotes).
- Separates unconstrained `CanonicalTheWayOfPrayerModel : Type 1` (exposing
  `Ω₀`-ready singletons, `Person`, `PrayerAct`, `toKernelPrayerAct`, and
  toggleable booleans with zero proof fields) from frozen
  `CanonicalTheWayOfPrayerBody : Prop` so every Stage 3 heresy mutant
  (including `OneElementWayOfPrayerCollapse`, anti-Trinitarian mediation,
  magical formula, and Pelagian self-effort) is counterfeit-satisfiable without
  `Body`.
- Explicitly imports and applies `IP-2560 .. IP-2563` from
  `FormalCCC.ImplicitPremises.Pillar4.TheWayOfPrayer` for `CCC 2670` adoration
  and all three `B75` summaries (`2680, 2681, 2682`, incl. `2675`).
-/

namespace FormalCCC.Adjudicated.Pillar4.TheWayOfPrayer

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar4.TheWayOfPrayer

/-! ## Section 0: Re-Exported Unified Taxonomies (`BlindA`) -/

abbrev PrayerScope := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.PrayerScope
abbrev PrayerModality := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.PrayerModality
abbrev ChristologicalInvocationTitle :=
  FormalCCC.BlindA.Pillar4.TheWayOfPrayer.ChristologicalInvocationTitle
abbrev HolyNameAspect := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.HolyNameAspect
abbrev JesusPrayerComponent := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.JesusPrayerComponent
abbrev SpiritPrayerRole := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.SpiritPrayerRole
abbrev InteriorMasterRole := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.InteriorMasterRole
abbrev UnionInPrayerTarget := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.UnionInPrayerTarget
abbrev isDivinePersonAddress := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.isDivinePersonAddress
abbrev TheWayOfPrayer_Core := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.TheWayOfPrayer_Core

/-! ## Section 1: Block `B75` Alignment & Verified `R4_PASTORAL` Anchors (`13/13`) -/

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Verified cluster descriptor for `P4_05_TheWayOfPrayer` (`CCC 2663..2682`).
-/
def adjClusterRef_P4_05 : ClusterRef :=
  { clusterId := "P4_05_TheWayOfPrayer"
    pillar := 4
    startId := 2663
    endId := 2682
    dominantRegister := .R4_PASTORAL }

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Ordered slice of all `20` structural nodes (`CCC 2663..2682`) in `p4Chunk02`
(offsets `5..24`).
-/
def adjWayOfPrayerNodes : List ParagraphNode :=
  (p4Chunk02.drop 5).take 20

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
@provenance ccc_id=2668 span=0..456 register=R4_PASTORAL
@provenance ccc_id=2669 span=0..417 register=R4_PASTORAL
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2671 span=0..703 register=R4_PASTORAL
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2674 span=0..501 register=R4_PASTORAL
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
@provenance ccc_id=2676 span=0..1701 register=R4_PASTORAL
@provenance ccc_id=2677 span=0..1003 register=R4_PASTORAL
@provenance ccc_id=2678 span=0..483 register=R4_PASTORAL
@provenance ccc_id=2679 span=0..401 register=R4_PASTORAL
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Full structural alignment proof for `inBriefBlock_75` (`B75`), exact `20`-node
IDs, `nodeValid`, and primary register totals (`7 R1, 0 R2, 0 R3, 13 R4`).
-/
theorem adjudicated_inBriefBlock_B75_aligned :
    adjClusterRef_P4_05.isValid = true ∧
    inBriefBlock_75.blockId = "B75" ∧
    inBriefBlock_75.pillar = 4 ∧
    blockValid inBriefBlock_75 = true ∧
    inBriefBlock_75.isCrossArticle = false ∧
    inBriefBlock_75.bodyIds = List.range' 2663 17 ∧
    inBriefBlock_75.inBriefIds = List.range' 2680 3 ∧
    adjWayOfPrayerNodes.length = 20 ∧
    adjWayOfPrayerNodes.map (·.cccId) = List.range' 2663 20 ∧
    adjWayOfPrayerNodes.all nodeValid = true ∧
    adjWayOfPrayerNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 7 ∧
    adjWayOfPrayerNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 0 ∧
    adjWayOfPrayerNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjWayOfPrayerNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 13 := by
  decide

abbrev adjPastoralAnchor2663 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2663
abbrev adjPastoralAnchor2668 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2668
abbrev adjLiturgicalAnchor2668 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.liturgicalAnchor2668
abbrev adjPastoralAnchor2669 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2669
abbrev adjPastoralAnchor2671 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2671
abbrev adjLiturgicalAnchor2671 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.liturgicalAnchor2671
abbrev adjPastoralAnchor2674 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2674
abbrev adjPastoralAnchor2675 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2675
abbrev adjLiturgicalAnchor2675 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.liturgicalAnchor2675
abbrev adjPastoralAnchor2676 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2676
abbrev adjLiturgicalAnchor2676 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.liturgicalAnchor2676
abbrev adjPastoralAnchor2677 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2677
abbrev adjLiturgicalAnchor2677 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.liturgicalAnchor2677
abbrev adjPastoralAnchor2678 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2678
abbrev adjPastoralAnchor2679 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2679
abbrev adjLiturgicalAnchor2679 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.liturgicalAnchor2679
abbrev adjPastoralAnchor2680 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2680
abbrev adjPastoralAnchor2681 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2681
abbrev adjLiturgicalAnchor2681 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.liturgicalAnchor2681
abbrev adjPastoralAnchor2682 := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoralAnchor2682
abbrev adjAllPastoralAnchors := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.allPastoralAnchors
abbrev adjAllLiturgicalAnchors := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.allLiturgicalAnchors

/--
@provenance ccc_id=2663 span=0..419 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Confirms all `13` `R4_PASTORAL` anchors and `7` `LiturgicalPrayerAnchor` wrappers
for `P4_05_TheWayOfPrayer` remain verified, unique, and properly typed.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjAllPastoralAnchors.length = 13 ∧
    adjAllLiturgicalAnchors.length = 7 ∧
    (adjAllPastoralAnchors.map (fun pa => pa.node.cccId)).Nodup ∧
    adjAllPastoralAnchors.all (fun pa => pa.node.primaryRegister == .R4_PASTORAL) = true ∧
    adjAllPastoralAnchors.all (fun pa => pa.span.fitsNode pa.node) = true ∧
    adjAllLiturgicalAnchors.all (fun la => la.disposesToOpenReception) = true :=
  FormalCCC.BlindA.Pillar4.TheWayOfPrayer.pastoral_anchors_verified

/-! ## Section 2: Unconstrained `Ω₀`-Ready Canonical Model -/

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
Unconstrained model signature for `P4_05_TheWayOfPrayer`.
Zero proof fields: every heresy mutant (anti-Trinitarian mediation, creature as
mediator, Pelagian self-effort, magical coercion, and one-element collapse) is
counterfeit-satisfiable without `CanonicalTheWayOfPrayerBody`.
Shared `Ω₀` singletons and carriers (`Person`, `PrayerAct`, `toKernelPrayerAct`)
bind directly by `rfl` in Stage 3 `Models/Pillar4/TheWayOfPrayer.lean`.
-/
structure CanonicalTheWayOfPrayerModel : Type 1 where
  -- Shared `Ω₀` ontological & prayer singletons
  trinity : TrinitarianOntology
  grace : GraceGift
  cooperation : GraceFreeWillCooperation
  prayerMediation : PrayerMediation
  prayerTaxonomy : PrayerTaxonomy
  filialPetitionOrder : FilialPetitionOrder
  prayerPerseverance : PrayerPerseverance
  -- Shared `Ω₀` carriers & exemplars
  Person : Type
  PrayerAct : Type
  toKernelPrayerAct : PrayerAct → MoralAct
  prayingPerson : Person
  unrepentantPerson : Person
  personIsBaptized : Person → Prop
  personOpenToGrace : Person → Prop
  adorationAct : PrayerAct
  magicalPrayerAct : PrayerAct
  -- Verified `R4_PASTORAL` anchor slots used in `B75` cross-register bridges
  anchor2671 : LiturgicalPrayerAnchor
  anchor2674 : PastoralAnchor
  anchor2675 : LiturgicalPrayerAnchor
  anchor2680 : PastoralAnchor
  anchor2681 : LiturgicalPrayerAnchor
  anchor2682 : PastoralAnchor
  -- Toggleable `R1_ONTOLOGY` fields (`2664..2667, 2670, 2672, 2673`)
  accessToFatherOnlyInChrist : PrayerScope → PrayerModality → Bool
  sacredHumanityIsWayOfSpirit : Bool
  noAlternativeWayToFather : Bool
  directPrayerTargetForChrist : PrayerAddressTarget
  directPrayerToChristAuthorized : Bool
  christInvocationTitles : List ChristologicalInvocationTitle
  holyNameAspectHeld : HolyNameAspect → Bool
  divineNameIneffableApartFromIncarnation : Bool
  uniqueNameWithRealSignifiedPresence : Bool
  jesusPrayerComponentHeld : JesusPrayerComponent → Bool
  spiritRoleHeld : SpiritPrayerRole → Bool
  spiritDirectInvocationInvited : Bool
  interiorMasterRoleHeld : InteriorMasterRole → Bool
  diversePersonalPathsCompatibleWithOneSpirit : Bool
  unionTargetHeld : UnionInPrayerTarget → Bool
  unionWithMaryMediatedThroughSon : Bool
  -- Unconstrained `IP-2560 .. IP-2563` targets (NOT locked in `Body`)
  spiritWorthyOfAdorationByBridge : Prop
  b75_2680_summaryHolds : Prop
  b75_2681_summaryHolds : Prop
  b75_2682_summaryHolds : Prop

/-! ## Section 3: Frozen Canonical Body (`CCC 2663..2679`) -/

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
@provenance ccc_id=2667 span=0..478 register=R1_ONTOLOGY
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2674 span=0..501 register=R4_PASTORAL
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
Frozen canonical Body specification for `P4_05_TheWayOfPrayer`.
The four `IP-2560 .. IP-2563` target propositions remain deliberately
unconstrained so each `implicit-premise` stays strictly non-redundant.
-/
structure CanonicalTheWayOfPrayerBody (M : CanonicalTheWayOfPrayerModel) : Prop where
  -- Shared `Ω₀` singleton coherence & canonicality
  mediationTrinityEq : M.prayerMediation.trinity = M.trinity
  mediationGraceEq : M.prayerMediation.grace = M.grace
  perseveranceCooperationEq : M.prayerPerseverance.cooperation = M.cooperation
  mediationCanonical : M.prayerMediation.isCanonical = true
  taxonomyCanonical : M.prayerTaxonomy.isCanonical = true
  petitionOrderCanonical : M.filialPetitionOrder.isCanonical = true
  perseveranceCanonical : M.prayerPerseverance.isCanonical = true
  -- Non-degenerate `Person` & `PrayerAct` witnesses
  distinctPersons : M.prayingPerson ≠ M.unrepentantPerson
  prayingBaptized : M.personIsBaptized M.prayingPerson
  prayingOpenToGrace : M.personOpenToGrace M.prayingPerson
  unrepentantClosedToGrace : ¬ M.personOpenToGrace M.unrepentantPerson
  distinctPrayerActs : M.adorationAct ≠ M.magicalPrayerAct
  adorationGood : (M.toKernelPrayerAct M.adorationAct).evaluateObjective = .morallyGood
  magicalEvil : (M.toKernelPrayerAct M.magicalPrayerAct).evaluateObjective = .morallyEvil
  -- Verified `R4_PASTORAL` anchor bindings
  anchor2671Id : M.anchor2671.anchor.node.cccId = 2671
  anchor2671Open : M.anchor2671.disposesToOpenReception = true
  anchor2674Id : M.anchor2674.node.cccId = 2674
  anchor2675Id : M.anchor2675.anchor.node.cccId = 2675
  anchor2680Id : M.anchor2680.node.cccId = 2680
  anchor2681Id : M.anchor2681.anchor.node.cccId = 2681
  anchor2682Id : M.anchor2682.node.cccId = 2682
  -- CCC 2664: Exclusive Christic way to the Father
  accessAllScopes : ∀ s m, M.accessToFatherOnlyInChrist s m = true
  sacredHumanityWay : M.sacredHumanityIsWayOfSpirit = true
  noAlternativeWay : M.noAlternativeWayToFather = true
  -- CCC 2665: Direct prayer to Christ consistent with Father primacy
  directTargetIsSon : M.directPrayerTargetForChrist = .toSonAsGod
  directChristAuthorized : M.directPrayerToChristAuthorized = true
  christTitlesNonEmpty : M.christInvocationTitles ≠ []
  -- CCC 2666: Unique incarnate divine name
  holyNameAll : ∀ a, M.holyNameAspectHeld a = true
  ineffableApartFromIncarnation : M.divineNameIneffableApartFromIncarnation = true
  realSignifiedPresence : M.uniqueNameWithRealSignifiedPresence = true
  -- CCC 2667: Classical Jesus Prayer components
  jesusPrayerAll : ∀ c, M.jesusPrayerComponentHeld c = true
  -- CCC 2670: Pneumatological prayer roles
  spiritRolesAll : ∀ r, M.spiritRoleHeld r = true
  spiritInvocationInvited : M.spiritDirectInvocationInvited = true
  -- CCC 2672: Interior Master and plurality of paths
  interiorMasterAll : ∀ r, M.interiorMasterRoleHeld r = true
  diversePathsCompatible : M.diversePersonalPathsCompatibleWithOneSpirit = true
  -- CCC 2673: Communion with the Mother of Jesus through the Son
  unionTargetsAll : ∀ t, M.unionTargetHeld t = true
  maryMediatedThroughSon : M.unionWithMaryMediatedThroughSon = true

/-! ## Section 4: Lossless Projection to `BlindA` & Substantive `R1` Theorems -/

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
Lossless projection from an adjudicated `(M, hB)` pair into
`FormalCCC.BlindA.Pillar4.TheWayOfPrayer.TheWayOfPrayer_Core`.
-/
def canonical_to_blindA_core (M : CanonicalTheWayOfPrayerModel)
    (hB : CanonicalTheWayOfPrayerBody M) : TheWayOfPrayer_Core where
  mediation := M.prayerMediation
  mediationIsCanonical := hB.mediationCanonical
  directChristTaxonomy := M.prayerTaxonomy
  directChristTaxonomyCanonical := hB.taxonomyCanonical
  accessToFatherOnlyInChrist := M.accessToFatherOnlyInChrist
  sacredHumanityIsWayOfSpirit := M.sacredHumanityIsWayOfSpirit
  noAlternativeWayToFather := M.noAlternativeWayToFather
  directPrayerTargetForChrist := M.directPrayerTargetForChrist
  directPrayerToChristAuthorized := M.directPrayerToChristAuthorized
  christInvocationTitles := M.christInvocationTitles
  holyNameAspectHeld := M.holyNameAspectHeld
  divineNameIneffableApartFromIncarnation := M.divineNameIneffableApartFromIncarnation
  uniqueNameWithRealSignifiedPresence := M.uniqueNameWithRealSignifiedPresence
  jesusPrayerComponentHeld := M.jesusPrayerComponentHeld
  spiritRoleHeld := M.spiritRoleHeld
  spiritDirectInvocationInvited := M.spiritDirectInvocationInvited
  interiorMasterRoleHeld := M.interiorMasterRoleHeld
  diversePersonalPathsCompatibleWithOneSpirit := M.diversePersonalPathsCompatibleWithOneSpirit
  unionTargetHeld := M.unionTargetHeld
  unionWithMaryMediatedThroughSon := M.unionWithMaryMediatedThroughSon

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
Every model satisfying `CanonicalTheWayOfPrayerBody` projects to an orthodox
`BlindA.TheWayOfPrayer_Core`.
-/
theorem canonical_to_blindA_isOrthodox {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M) :
    (canonical_to_blindA_core M hB).isOrthodox = true := by
  simp [FormalCCC.BlindA.Pillar4.TheWayOfPrayer.TheWayOfPrayer_Core.isOrthodox,
    canonical_to_blindA_core,
    hB.accessAllScopes, hB.sacredHumanityWay, hB.noAlternativeWay,
    hB.directTargetIsSon, hB.directChristAuthorized, hB.christTitlesNonEmpty,
    hB.holyNameAll, hB.ineffableApartFromIncarnation, hB.realSignifiedPresence,
    hB.jesusPrayerAll, hB.spiritRolesAll, hB.spiritInvocationInvited,
    hB.interiorMasterAll, hB.diversePathsCompatible, hB.unionTargetsAll,
    hB.maryMediatedThroughSon]
  rfl

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
Zero heresy modes for any canonical `P4_05_TheWayOfPrayer` model via
`Kernel.evaluatePrayerHeresy`.
-/
theorem adjudicated_p4_05_zero_heresy {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M) :
    evaluatePrayerHeresy M.prayerMediation M.filialPetitionOrder M.prayerPerseverance = none :=
  canonical_prayer_has_no_heresy hB.mediationCanonical hB.petitionOrderCanonical hB.perseveranceCanonical

/--
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
Exclusive Christic access to the Father across all scopes and modalities.
-/
theorem adjudicated_ccc2664_exclusive_way {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M) (s : PrayerScope) (m : PrayerModality) :
    M.accessToFatherOnlyInChrist s m = true ∧
    M.sacredHumanityIsWayOfSpirit = true ∧
    M.noAlternativeWayToFather = true ∧
    M.prayerMediation.mediationMode ≠ .mechanicalMagicFormula ∧
    M.prayerMediation.mediationMode ≠ .byHumanEffortAlone := by
  have h := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.ccc2664_exclusive_christic_way
    (canonical_to_blindA_isOrthodox hB) s m
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/--
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
Direct prayer to Christ (`.toSonAsGod`) harmonizes with primary address to the Father (`.toFather`).
-/
theorem adjudicated_ccc2665_direct_christ_prayer {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M) :
    M.prayerMediation.primaryTarget = .toFather ∧
    M.directPrayerTargetForChrist = .toSonAsGod ∧
    M.prayerMediation.primaryTarget ≠ M.directPrayerTargetForChrist ∧
    isDivinePersonAddress M.directPrayerTargetForChrist = true ∧
    M.directPrayerTargetForChrist ≠ .toCreatureAsMediator ∧
    M.directPrayerTargetForChrist ≠ .toIdolOrSelf := by
  have h := FormalCCC.BlindA.Pillar4.TheWayOfPrayer.ccc2665_direct_christ_prayer_consistent_with_father_primacy
    (canonical_to_blindA_isOrthodox hB)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
Applies explicit premise `IP-2560` to derive adoration of the Holy Spirit from
divinization in Baptism and divine personhood.
-/
theorem ccc2670_spirit_adoration_with_ip2560 {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M)
    (hIP : IP2560_DivinizingWorkImpliesWorshipableDivinityBridge
      (M.spiritRoleHeld .divinizesThroughBaptism = true)
      (isDivinePersonAddress .toHolySpiritAsGod = true)
      M.spiritWorthyOfAdorationByBridge) :
    M.spiritWorthyOfAdorationByBridge :=
  hIP.divinizerDeservesLatria (hB.spiritRolesAll .divinizesThroughBaptism) rfl

/-! ## Section 5: `B75` (`2680..2682`) Entailments Using `IP-2560 .. IP-2563` -/

/--
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
Summary core for `B75` paragraph `CCC 2680` (Father primacy and direct invocation of Christ).
-/
structure InBrief2680_Core where
  anchorId : Nat
  primaryAddresseeIsFather : Bool
  directChristInvocationValid : Bool
  holyNameSignifiesPresence : Bool
  bridgeConfirmed : Prop

/--
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
Summary core for `B75` paragraph `CCC 2681` (Holy Spirit as interior teacher and invoked Person).
-/
structure InBrief2681_Core where
  anchorId : Nat
  spiritInvocationInvited : Bool
  spiritTeachesPrayer : Bool
  spiritAdorationConfirmed : Prop
  bridgeConfirmed : Prop

/--
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Summary core for `B75` paragraph `CCC 2682` (prayer in communion with the Mother of Jesus).
-/
structure InBrief2682_Core where
  anchorId : Nat
  marianAnchor2675Id : Nat
  communionWithMaryThroughSon : Bool
  noCreatureMediatorSubstitution : Bool
  bridgeConfirmed : Prop

/--
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
@provenance ccc_id=2664 span=0..298 register=R1_ONTOLOGY
@provenance ccc_id=2665 span=0..620 register=R1_ONTOLOGY
@provenance ccc_id=2666 span=0..622 register=R1_ONTOLOGY
Entails `InBrief2680_Core` from `Body` via explicit premise `IP-2561`.
-/
theorem body_entails_inBrief2680_via_ip2561 {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M)
    (hIP : IP2561_DirectChristInvocationPreservesFatherPrimacyBridge
      (M.sacredHumanityIsWayOfSpirit = true ∧ M.noAlternativeWayToFather = true)
      (M.directPrayerToChristAuthorized = true)
      (M.prayerMediation.addresseePerson ≠ M.prayerMediation.mediatingPerson)
      M.b75_2680_summaryHolds) :
    ∃ s : InBrief2680_Core,
      s.anchorId = 2680 ∧
      s.primaryAddresseeIsFather = true ∧
      s.directChristInvocationValid = true ∧
      s.holyNameSignifiesPresence = true ∧
      s.bridgeConfirmed ∧
      M.b75_2680_summaryHolds := by
  have hdp := prayerMediation_distinct_persons M.prayerMediation
  have hsum : M.b75_2680_summaryHolds :=
    hIP.uniteFatherPrimacyWithDirectChristPrayer
      ⟨hB.sacredHumanityWay, hB.noAlternativeWay⟩ hB.directChristAuthorized hdp.1
  have h65 := adjudicated_ccc2665_direct_christ_prayer hB
  exact ⟨{ anchorId := M.anchor2680.node.cccId
           primaryAddresseeIsFather := M.prayerMediation.primaryTarget == .toFather
           directChristInvocationValid :=
             isDivinePersonAddress M.directPrayerTargetForChrist && M.directPrayerToChristAuthorized
           holyNameSignifiesPresence := M.holyNameAspectHeld .conveysPresenceItSignifies
           bridgeConfirmed := M.b75_2680_summaryHolds },
         hB.anchor2680Id, by rw [h65.1]; rfl,
         by simp [h65.2.2.2.1, hB.directChristAuthorized],
         hB.holyNameAll .conveysPresenceItSignifies, hsum, hsum⟩

/--
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
@provenance ccc_id=2670 span=0..556 register=R1_ONTOLOGY
@provenance ccc_id=2671 span=0..703 register=R4_PASTORAL
@provenance ccc_id=2672 span=0..376 register=R1_ONTOLOGY
Entails `InBrief2681_Core` from `Body` via explicit premises `IP-2560` and `IP-2562`.
-/
theorem body_entails_inBrief2681_via_ip2562 {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M)
    (hIP60 : IP2560_DivinizingWorkImpliesWorshipableDivinityBridge
      (M.spiritRoleHeld .divinizesThroughBaptism = true)
      (isDivinePersonAddress .toHolySpiritAsGod = true)
      M.spiritWorthyOfAdorationByBridge)
    (hIP62 : IP2562_CrossRegisterSpiritTeacherSummaryBridge
      M.anchor2671 M.anchor2681
      (M.spiritRoleHeld .recallsChristAndTeachesPrayer = true)
      (M.interiorMasterRoleHeld .oneSpiritAcrossDiversePersonalPaths = true)
      M.b75_2681_summaryHolds) :
    ∃ s : InBrief2681_Core,
      s.anchorId = 2681 ∧
      s.spiritInvocationInvited = true ∧
      s.spiritTeachesPrayer = true ∧
      s.spiritAdorationConfirmed ∧
      s.bridgeConfirmed ∧
      M.spiritWorthyOfAdorationByBridge ∧
      M.b75_2681_summaryHolds := by
  have hador := ccc2670_spirit_adoration_with_ip2560 hB hIP60
  have hsum : M.b75_2681_summaryHolds :=
    hIP62.synthesizeSpiritOntologyAndInvocation
      hB.anchor2671Id hB.anchor2681Id hB.anchor2671Open
      (hB.spiritRolesAll .recallsChristAndTeachesPrayer)
      (hB.interiorMasterAll .oneSpiritAcrossDiversePersonalPaths)
  exact ⟨{ anchorId := M.anchor2681.anchor.node.cccId
           spiritInvocationInvited := M.spiritDirectInvocationInvited
           spiritTeachesPrayer := M.spiritRoleHeld .recallsChristAndTeachesPrayer
           spiritAdorationConfirmed := M.spiritWorthyOfAdorationByBridge
           bridgeConfirmed := M.b75_2681_summaryHolds },
         hB.anchor2681Id, hB.spiritInvocationInvited,
         hB.spiritRolesAll .recallsChristAndTeachesPrayer, hador, hsum, hador, hsum⟩

/--
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
@provenance ccc_id=2673 span=0..188 register=R1_ONTOLOGY
@provenance ccc_id=2674 span=0..501 register=R4_PASTORAL
@provenance ccc_id=2675 span=0..605 register=R4_PASTORAL
Entails `InBrief2682_Core` from `Body` via explicit premise `IP-2563` (joining
`R1` `2673` with `R4` anchors `2674` and `2675`).
-/
theorem body_entails_inBrief2682_via_ip2563 {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M)
    (hIP63 : IP2563_MarianCommunionSubordinatedToChristBridge
      M.anchor2674 M.anchor2675 M.anchor2682
      (M.unionWithMaryMediatedThroughSon = true)
      (M.prayerMediation.primaryTarget ≠ .toCreatureAsMediator)
      M.b75_2682_summaryHolds) :
    ∃ s : InBrief2682_Core,
      s.anchorId = 2682 ∧
      s.marianAnchor2675Id = 2675 ∧
      s.communionWithMaryThroughSon = true ∧
      s.noCreatureMediatorSubstitution = true ∧
      s.bridgeConfirmed ∧
      M.b75_2682_summaryHolds := by
  have hnt := prayerMediation_rejects_nonTrinitarian hB.mediationCanonical
  have hsum : M.b75_2682_summaryHolds :=
    hIP63.subordinateMarianPrayerToUniqueMediator
      hB.anchor2674Id hB.anchor2675Id hB.anchor2682Id
      hB.maryMediatedThroughSon hnt.1
  exact ⟨{ anchorId := M.anchor2682.node.cccId
           marianAnchor2675Id := M.anchor2675.anchor.node.cccId
           communionWithMaryThroughSon := M.unionWithMaryMediatedThroughSon
           noCreatureMediatorSubstitution :=
             !(M.prayerMediation.primaryTarget == .toCreatureAsMediator)
           bridgeConfirmed := M.b75_2682_summaryHolds },
         hB.anchor2682Id, hB.anchor2675Id, hB.maryMediatedThroughSon,
         by cases hpt : M.prayerMediation.primaryTarget <;>
              first | rfl | exact absurd hpt hnt.1,
         hsum, hsum⟩

/--
@provenance ccc_id=2680 span=0..190 register=R4_PASTORAL
@provenance ccc_id=2681 span=0..166 register=R4_PASTORAL
@provenance ccc_id=2682 span=0..247 register=R4_PASTORAL
Master `B75` entailment theorem integrating `IP-2560 .. IP-2563` alongside
zero-heresy verification across `P4_05_TheWayOfPrayer`.
-/
theorem body_entails_b75_complete {M : CanonicalTheWayOfPrayerModel}
    (hB : CanonicalTheWayOfPrayerBody M)
    (hIP60 : IP2560_DivinizingWorkImpliesWorshipableDivinityBridge
      (M.spiritRoleHeld .divinizesThroughBaptism = true)
      (isDivinePersonAddress .toHolySpiritAsGod = true)
      M.spiritWorthyOfAdorationByBridge)
    (hIP61 : IP2561_DirectChristInvocationPreservesFatherPrimacyBridge
      (M.sacredHumanityIsWayOfSpirit = true ∧ M.noAlternativeWayToFather = true)
      (M.directPrayerToChristAuthorized = true)
      (M.prayerMediation.addresseePerson ≠ M.prayerMediation.mediatingPerson)
      M.b75_2680_summaryHolds)
    (hIP62 : IP2562_CrossRegisterSpiritTeacherSummaryBridge
      M.anchor2671 M.anchor2681
      (M.spiritRoleHeld .recallsChristAndTeachesPrayer = true)
      (M.interiorMasterRoleHeld .oneSpiritAcrossDiversePersonalPaths = true)
      M.b75_2681_summaryHolds)
    (hIP63 : IP2563_MarianCommunionSubordinatedToChristBridge
      M.anchor2674 M.anchor2675 M.anchor2682
      (M.unionWithMaryMediatedThroughSon = true)
      (M.prayerMediation.primaryTarget ≠ .toCreatureAsMediator)
      M.b75_2682_summaryHolds) :
    M.spiritWorthyOfAdorationByBridge ∧
    M.b75_2680_summaryHolds ∧
    M.b75_2681_summaryHolds ∧
    M.b75_2682_summaryHolds ∧
    evaluatePrayerHeresy M.prayerMediation M.filialPetitionOrder M.prayerPerseverance = none := by
  have h80 := body_entails_inBrief2680_via_ip2561 hB hIP61
  have h81 := body_entails_inBrief2681_via_ip2562 hB hIP60 hIP62
  have h82 := body_entails_inBrief2682_via_ip2563 hB hIP63
  rcases h80 with ⟨_, _, _, _, _, _, s80⟩
  rcases h81 with ⟨_, _, _, _, _, _, ador, s81⟩
  rcases h82 with ⟨_, _, _, _, _, _, s82⟩
  exact ⟨ador, s80, s81, s82, adjudicated_p4_05_zero_heresy hB⟩

end FormalCCC.Adjudicated.Pillar4.TheWayOfPrayer
