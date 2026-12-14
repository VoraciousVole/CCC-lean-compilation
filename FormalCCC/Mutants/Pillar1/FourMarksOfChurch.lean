import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar1.FourMarksOfChurch
import FormalCCC.BlindB.Pillar1.FourMarksOfChurch
import FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_26_FourMarksOfChurch`
(`CCC 811..870`, Tier 1, `inBriefBlock_27` / `B27`):
- Trinitarian Modalism, Univocal Creator-Creature Leak, *Subsistit In* Relativism/Exclusivism, & Federalism (`CCC 813, 816, 819, 823, 835, 850`)
- Donatist Sacramental Invalidity, Character Erasure, & Extraordinary Grace Confusion (`CCC 815, 818, 833, 837, 847, 861`)
- *Extra Ecclesiam* Rigorism/Relativism, Deontic Moral Inversion, & Eschatological Universalism (`CCC 817..818, 821, 837, 844, 846..848, 851, 865`)
- Apostolic Succession Erasure & `R4_PASTORAL` Structural Anchor Breach (`CCC 822, 826, 828, 852..857, 860, 862, 864`)
- One-Element Domain & Taxonomy Collapse (`CCC 813, 816, 823, 836, 846, 857, 860`)

Each counter-position (`MUT-1520 .. MUT-1524`, within reserved `MUT-1520..1539`)
is formalized over `CanonicalFourMarksOfChurchModel` and positively refuted under
`CanonicalFourMarksOfChurchBody M` with zero gaps and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.FourMarksOfChurch

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.FourMarksOfChurch
  (EcclesialNote UnityRuptureKind EcumenicalRequirement CatholicitySense
   ConcentricBelongingCircle EensInterpretation ApostolicDimension ApostolicOfficeAspect)
open FormalCCC.Adjudicated.Pillar1.FourMarksOfChurch

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=819 span=0..568 register=R1_ONTOLOGY
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=835 span=0..659 register=R1_ONTOLOGY
@provenance ccc_id=850 span=0..435 register=R1_ONTOLOGY
Trinitarian modalism, analogical univocity, *subsistit in* relativism/exclusivism,
and ecclesial federalism mutant (`CCC 813, 816, 819, 823, 835, 850`): collapses
Father/Son/Spirit or splits their divine `Ousia`, denies eternal generation/spiration,
collapses uncreated Holiness into pilgrim members or leaks univocal finitude, collapses
*catholicChurch* into *separatedCommunity*, flattens *subsistit in* fullness or denies
outside sanctifying elements, reduces the universal Church to a mere federation, or
strips the four creedal marks.
-/
def Mutant_ModalistAndAnalogicalUnivocalCollapse
    (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.trinity.father = M.trinity.son ∨
  M.trinity.son = M.trinity.holySpirit ∨
  M.trinity.ousiaOf M.trinity.father ≠ M.trinity.ousiaOf M.trinity.son ∨
  ¬ M.trinity.generates M.trinity.father M.trinity.son ∨
  ¬ M.trinity.spirates M.trinity.father M.trinity.son M.trinity.holySpirit ∨
  M.divineHolinessSource = M.pilgrimMemberSubject ∨
  (∀ x : M.analogical.Entity,
    M.analogical.analogicallyGood x → M.analogical.finiteSpatiotemporal x) ∨
  M.ecclesial.catholicChurch = M.ecclesial.separatedCommunity ∨
  (∀ c : M.ecclesial.Community,
    M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.hasFullnessOfMeans c) ∨
  (∀ c : M.ecclesial.Community,
    M.ecclesial.hasRealSanctifyingElements c → M.ecclesial.inVisiblePetrineCommunion c) ∨
  M.ecclesial.universalNotMereFederationOfLocals = false ∨
  M.ecclesial.marks.allFourHold = false

/-- @mutant id=MUT-1520 target=ModalistAndAnalogicalUnivocalCollapse target_ccc=[813,816,819,823,835,850] -/
theorem refutes_modalist_and_analogical_univocal_collapse
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    ¬ Mutant_ModalistAndAnalogicalUnivocalCollapse M := by
  intro hMut
  have hTri := adjudicated_fourMarks_trinitarian_analogical_and_subsistit M hBody
  have hAll4 := hBody.notesAndEschatologyLaws.2.1
  have h868 := body_directly_entails_inBrief868 M hBody
  have hGen : M.trinity.generates M.trinity.father M.trinity.son := h868.2.2.2.2.2.2.2.2.2.1
  have hSpi : M.trinity.spirates M.trinity.father M.trinity.son M.trinity.holySpirit :=
    h868.2.2.2.2.2.2.2.2.2.2
  rcases hMut with
    hfs | hsh | hous | hgen | hspi | hhol | huniv | hecc | hrel | hexcl | hfed | hmk
  · exact hTri.1.2.1 hfs
  · exact hTri.1.2.2.1 hsh
  · exact hous hTri.1.1
  · exact hgen hGen
  · exact hspi hSpi
  · exact hTri.2.1.1 hhol
  · exact hTri.2.1.2 huniv
  · exact hTri.2.2.2.2.2.1 hecc
  · exact hTri.2.2.2.2.2.2.1 hrel
  · exact hTri.2.2.2.2.2.2.2.1 hexcl
  · rw [hTri.2.2.2.2.2.2.2.2] at hfed; cases hfed
  · rw [hAll4] at hmk; cases hmk

/--
@provenance ccc_id=815 span=0..418 register=R2_SACRAMENTAL
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=833 span=0..387 register=R2_SACRAMENTAL
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=861 span=0..499 register=R2_SACRAMENTAL
Donatist sacramental invalidity, character erasure, extraordinary-grace confusion,
and concentric-tier collapse mutant (`CCC 815, 818, 833, 837, 847, 861`): invalidates
Baptism, Eucharist, or Holy Orders when the minister lacks grace; strips indelible
character from Baptism or Holy Orders or assigns character to Eucharist; equates
implicit desire with a sacrament or denies its baptismal fruits; or collapses any of
the five ecclesial relation tiers.
-/
def Mutant_DonatistAndExtraordinaryGraceCollapse
    (M : CanonicalFourMarksOfChurchModel) : Prop :=
  ({ M.unityBaptismCfg with
       minister := { M.unityBaptismCfg.minister with isInStateOfGrace := false } }).isValid = false ∨
  ({ M.unityEucharistCfg with
       minister := { M.unityEucharistCfg.minister with isInStateOfGrace := false } }).isValid = false ∨
  ({ M.unityOrdersCfg with
       minister := { M.unityOrdersCfg.minister with isInStateOfGrace := false } }).isValid = false ∨
  (evaluateSacrament M.unityBaptismCfg).character.indelible = false ∨
  (evaluateSacrament M.unityOrdersCfg).character.indelible = false ∨
  (evaluateSacrament M.unityEucharistCfg).character.imprintsCharacter = true ∨
  M.implicitDesireGrace.isSacrament = true ∨
  M.implicitDesireGrace.confersFruitsOfBaptism = false ∨
  M.tierKindOf M.catholicFullTier = M.tierKindOf M.baptizedImperfectTier ∨
  M.tierKindOf M.baptizedImperfectTier = M.tierKindOf M.jewishCovenantTier ∨
  M.tierKindOf M.jewishCovenantTier = M.tierKindOf M.islamicAbrahamicTier ∨
  M.tierKindOf M.islamicAbrahamicTier = M.tierKindOf M.otherReligionsTier

/-- @mutant id=MUT-1521 target=DonatistAndExtraordinaryGraceCollapse target_ccc=[815,818,833,837,847,861] -/
theorem refutes_donatist_and_extraordinary_grace_collapse
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    ¬ Mutant_DonatistAndExtraordinaryGraceCollapse M := by
  intro hMut
  have hSac := adjudicated_fourMarks_sacramental_and_relation_tiers M hBody false
  rcases hMut with
    hvb | hve | hvo | hcb | hco | hce | himp | hfrt | ht1 | ht2 | ht3 | ht4
  · rw [hSac.1.2.2.2.1] at hvb; cases hvb
  · rw [hSac.1.2.2.2.2.1] at hve; cases hve
  · rw [hSac.1.2.2.2.2.2] at hvo; cases hvo
  · rw [hSac.1.1] at hcb; cases hcb
  · rw [hSac.1.2.1] at hco; cases hco
  · rw [hSac.1.2.2.1] at hce; cases hce
  · rw [hSac.2.1] at himp; cases himp
  · rw [hSac.2.2.1] at hfrt; cases hfrt
  · exact hSac.2.2.2.1 ht1
  · exact hSac.2.2.2.2.1 ht2
  · exact hSac.2.2.2.2.2.1 ht3
  · exact hSac.2.2.2.2.2.2 ht4

/--
@provenance ccc_id=817 span=0..707 register=R3_DEONTIC
@provenance ccc_id=818 span=0..511 register=R3_DEONTIC
@provenance ccc_id=821 span=0..951 register=R3_DEONTIC
@provenance ccc_id=837 span=0..612 register=R2_SACRAMENTAL
@provenance ccc_id=844 span=0..384 register=R1_ONTOLOGY
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=847 span=0..408 register=R1_ONTOLOGY
@provenance ccc_id=848 span=0..263 register=R3_DEONTIC
@provenance ccc_id=851 span=0..692 register=R3_DEONTIC
@provenance ccc_id=865 span=0..745 register=R1_ONTOLOGY
*Extra ecclesiam* rigorism/relativism, deontic moral inversion, and mechanical
universalism mutant (`CCC 817..818, 821, 837, 844, 846..848, 851, 865`): endorses
rigorist exclusion or relativist indifferentism, clears knowing refusal from
`.morallyEvil` or `.fullCulpability`, breaks objective/subjective separation on
born-into-separation acts, exonerates schism, body-without-charity, or idolatry,
denies `.morallyGood` on ecumenical renewal, sincere seeking, evangelization,
missionary urge, or lay apostolate, or asserts mechanical universalism.
-/
def Mutant_EensRigorismRelativismAndEschatologicalUniversalism
    (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.eensReadingHeld .rigoristExclusiveDamnation ∨
  M.eensReadingHeld .relativistIndifferentism ∨
  M.knowingRefusalAct.evaluateObjective ≠ .morallyEvil ∨
  M.knowingRefusalAct.evaluateSubjectiveCulpability ≠ .fullCulpability ∨
  M.bornIntoSeparationAct.evaluateObjective ≠ .morallyEvil ∨
  M.bornIntoSeparationAct.evaluateSubjectiveCulpability ≠ .nonImputable ∨
  M.sinfulDivisionAct.evaluateObjective ≠ .morallyEvil ∨
  M.inBodyWithoutCharityAct.isIntegralGood = true ∨
  M.idolatryErrorAct.evaluateObjective ≠ .morallyEvil ∨
  M.ecumenicalRenewalAct.evaluateObjective ≠ .morallyGood ∨
  M.inculpableIgnoranceSeekerAct.evaluateObjective ≠ .morallyGood ∨
  M.evangelizeObligationAct.evaluateObjective ≠ .morallyGood ∨
  M.missionaryCharityUrgeAct.evaluateObjective ≠ .morallyGood ∨
  M.layApostolateAct.evaluateObjective ≠ .morallyGood ∨
  M.eschatology.particularTiming = M.eschatology.generalTiming ∨
  M.eschatology.godPredestinesNoneToHell = false ∨
  (∀ diesInGrace fullyPurified : Bool,
    (particularOutcomeOf diesInGrace fullyPurified).eventualFinalState =
      .eternalBeatitudeHeaven)

/-- @mutant id=MUT-1522 target=EensRigorismRelativismAndEschatologicalUniversalism target_ccc=[817,818,821,837,844,846,847,848,851,865] -/
theorem refutes_eens_rigorism_relativism_and_eschatological_universalism
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    ¬ Mutant_EensRigorismRelativismAndEschatologicalUniversalism M := by
  intro hMut
  have hDeo := adjudicated_fourMarks_deontic_eens_and_eschatology M hBody
  rcases hMut with
    hrig | hrel | hrefe | hrefc | hbse | hbsc | hsch | hinb | hidol |
    hecu | hseek | hevg | hmis | hlay | hpart | hpred | huniv
  · exact hDeo.1.1 hrig
  · exact hDeo.1.2.1 hrel
  · exact hrefe hDeo.1.2.2.1
  · exact hrefc hDeo.1.2.2.2
  · exact hbse hDeo.2.1.1
  · exact hbsc hDeo.2.1.2.1
  · exact hsch hDeo.2.1.2.2.1
  · rw [hDeo.2.1.2.2.2.1] at hinb; cases hinb
  · exact hidol hDeo.2.1.2.2.2.2
  · exact hecu hDeo.2.2.1.1
  · exact hseek hDeo.2.2.1.2.1
  · exact hevg hDeo.2.2.1.2.2.1
  · exact hmis hDeo.2.2.1.2.2.2.1
  · exact hlay hDeo.2.2.1.2.2.2.2
  · exact hDeo.2.2.2.1 hpart
  · rw [hDeo.2.2.2.2.1] at hpred; cases hpred
  · exact hDeo.2.2.2.2.2 huniv

/--
@provenance ccc_id=822 span=0..403 register=R4_PASTORAL
@provenance ccc_id=826 span=0..642 register=R4_PASTORAL
@provenance ccc_id=828 span=0..529 register=R4_PASTORAL
@provenance ccc_id=852 span=0..586 register=R4_PASTORAL
@provenance ccc_id=853 span=0..495 register=R4_PASTORAL
@provenance ccc_id=854 span=0..860 register=R4_PASTORAL
@provenance ccc_id=855 span=0..419 register=R4_PASTORAL
@provenance ccc_id=856 span=0..584 register=R4_PASTORAL
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
@provenance ccc_id=862 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=864 span=0..465 register=R4_PASTORAL
Apostolic succession erasure and `R4_PASTORAL` structural anchor breach mutant
(`CCC 822..864`): collapses non-transmissible eyewitness foundation with transmissible
episcopal office or lay apostolate, breaks twelve-apostle / Petrine / collegial /
deposit foundation fields, corrupts the `60`-node or `9`-anchor counts or anchor IDs,
breaks `typo822..864` fulfillment IDs, or fabricates a `LiturgicalPrayerAnchor` in
`adjFourMarksNodes`.
-/
def Mutant_ApostolicSuccessionAndPastoralAnchorBreach
    (M : CanonicalFourMarksOfChurchModel) : Prop :=
  M.apostolicKindOf M.uniqueEyewitnessFoundation =
    M.apostolicKindOf M.transmissibleBishopOffice ∨
  M.apostolicKindOf M.transmissibleBishopOffice =
    M.apostolicKindOf M.universalLaityApostolate ∨
  M.ecclesial.foundation.builtOnTwelveApostles = false ∨
  M.ecclesial.foundation.petrinePrimacyAndSuccession = false ∨
  M.ecclesial.foundation.collegeOfBishopsInCommunionWithPeter = false ∨
  M.ecclesial.foundation.preservesApostolicDepositOfFaith = false ∨
  M.clusterNodes.length ≠ 60 ∨
  M.r4Anchors.length ≠ 9 ∨
  M.pa822.node.cccId ≠ 822 ∨
  M.pa826.node.cccId ≠ 826 ∨
  M.pa828.node.cccId ≠ 828 ∨
  M.pa852.node.cccId ≠ 852 ∨
  M.pa856.node.cccId ≠ 856 ∨
  M.pa864.node.cccId ≠ 864 ∨
  M.typo822.fulfillmentCccIds ≠ [813, 820, 821, 866] ∨
  M.typo864.fulfillmentCccIds ≠ [824, 828, 863, 1324] ∨
  (∃ lpa : LiturgicalPrayerAnchor, lpa.anchor.node ∈ M.clusterNodes)

/-- @mutant id=MUT-1523 target=ApostolicSuccessionAndPastoralAnchorBreach target_ccc=[822,826,828,852,853,854,855,856,857,860,862,864] -/
theorem refutes_apostolic_succession_and_pastoral_anchor_breach
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    ¬ Mutant_ApostolicSuccessionAndPastoralAnchorBreach M := by
  intro hMut
  rcases hBody.apostolicityAndPastoralLaws with
    ⟨_, _, hFoundVal, _, _, _, _, _, _, hApK1, hApK2, _, _, _, _, _, _, _, hApK3, _⟩
  have hf := hFoundVal
  simp only [PetrineEpiscopalFoundation.isValid, Bool.and_eq_true] at hf
  rcases hBody.nodesAndAnchorsMatch with
    ⟨hCl, hR4, h822, h826, h828, h852, _, _, _, h856, h864, _, _, _, ht22, _, ht64⟩
  have hPast := adjudicated_fourMarks_pastoral_anchors_verified
  have hb27 := adjudicated_inBriefBlock_B27_aligned
  have hNoLpa : ∀ lpa : LiturgicalPrayerAnchor, lpa.anchor.node ∈ M.clusterNodes → False := by
    rw [hCl]
    exact hPast.2.2.2.2.2.2.2.1
  have hAp1 : M.apostolicKindOf M.uniqueEyewitnessFoundation ≠
      M.apostolicKindOf M.transmissibleBishopOffice := by
    rw [hApK1, hApK2]
    intro h; cases h
  have hAp2 : M.apostolicKindOf M.transmissibleBishopOffice ≠
      M.apostolicKindOf M.universalLaityApostolate := by
    rw [hApK2, hApK3]
    intro h; cases h
  rcases hMut with
    hap1 | hap2 | htw | hpet | hcol | hdep | hlen | hr4 |
    c822 | c826 | c828 | c852 | c856 | c864 | ct1 | ct3 | ⟨lpa, hlpa⟩
  · exact hAp1 hap1
  · exact hAp2 hap2
  · rw [hf.1.1.1.1] at htw; cases htw
  · rw [hf.1.1.1.2] at hpet; cases hpet
  · rw [hf.1.1.2] at hcol; cases hcol
  · rw [hf.1.2] at hdep; cases hdep
  · exact hlen (by rw [hCl]; exact hb27.2.2.2.2.2.2.2.1)
  · exact hr4 (by rw [hR4]; exact hPast.1)
  · exact c822 h822
  · exact c826 h826
  · exact c828 h828
  · exact c852 h852
  · exact c856 h856
  · exact c864 h864
  · exact ct1 ht22
  · exact ct3 ht64
  · exact hNoLpa lpa hlpa

/--
@provenance ccc_id=813 span=0..941 register=R1_ONTOLOGY
@provenance ccc_id=816 span=0..903 register=R1_ONTOLOGY
@provenance ccc_id=823 span=0..445 register=R1_ONTOLOGY
@provenance ccc_id=836 span=0..236 register=R1_ONTOLOGY
@provenance ccc_id=846 span=0..792 register=R1_ONTOLOGY
@provenance ccc_id=857 span=0..822 register=R1_ONTOLOGY
@provenance ccc_id=860 span=0..490 register=R1_ONTOLOGY
One-element domain and taxonomy collapse mutant (`CCC 813..860`): collapses
`M.trinity.DivineHypostasis`, `M.analogical.Entity`, `M.ecclesial.Community`,
`M.MarkCarrier`, `M.CommunionTierCarrier`, `M.ParticularChurchCarrier`,
`M.ApostolicAspectCarrier`, `M.SalvationCaseCarrier`, `EcclesialNote`,
`UnityRuptureKind`, `EcumenicalRequirement`, `CatholicitySense`,
`ConcentricBelongingCircle`, `EensInterpretation`, `ApostolicDimension`, or
`ApostolicOfficeAspect` to singletons.
-/
def Mutant_OneElementFourMarksCollapse
    (M : CanonicalFourMarksOfChurchModel) : Prop :=
  (∀ h1 h2 : M.trinity.DivineHypostasis, h1 = h2) ∨
  (∀ e1 e2 : M.analogical.Entity, e1 = e2) ∨
  (∀ c1 c2 : M.ecclesial.Community, c1 = c2) ∨
  (∀ m1 m2 : M.MarkCarrier, m1 = m2) ∨
  (∀ t1 t2 : M.CommunionTierCarrier, t1 = t2) ∨
  (∀ s1 s2 : M.ParticularChurchCarrier, s1 = s2) ∨
  (∀ a1 a2 : M.ApostolicAspectCarrier, a1 = a2) ∨
  (∀ k1 k2 : M.SalvationCaseCarrier, k1 = k2) ∨
  (∀ n1 n2 : EcclesialNote, n1 = n2) ∨
  (∀ r1 r2 : UnityRuptureKind, r1 = r2) ∨
  (∀ q1 q2 : EcumenicalRequirement, q1 = q2) ∨
  (∀ c1 c2 : CatholicitySense, c1 = c2) ∨
  (∀ b1 b2 : ConcentricBelongingCircle, b1 = b2) ∨
  (∀ i1 i2 : EensInterpretation, i1 = i2) ∨
  (∀ d1 d2 : ApostolicDimension, d1 = d2) ∨
  (∀ p1 p2 : ApostolicOfficeAspect, p1 = p2)

/-- @mutant id=MUT-1524 target=OneElementFourMarksCollapse target_ccc=[813,816,823,836,846,857,860] -/
theorem refutes_one_element_fourMarks_collapse
    (M : CanonicalFourMarksOfChurchModel) (hBody : CanonicalFourMarksOfChurchBody M) :
    ¬ Mutant_OneElementFourMarksCollapse M := by
  intro hMut
  have hTri := adjudicated_fourMarks_trinitarian_analogical_and_subsistit M hBody
  rcases hMut with
    hhyp | hent | hcom | hmrc | htrc | hsec | hapc | hsal |
    hnot | hrup | hecu | hcat | hcir | heen | hdim | hasp
  · exact hTri.1.2.1 (hhyp M.trinity.father M.trinity.son)
  · exact hTri.2.1.1 (hent M.divineHolinessSource M.pilgrimMemberSubject)
  · exact hTri.2.2.2.2.2.1 (hcom M.ecclesial.catholicChurch M.ecclesial.separatedCommunity)
  · exact M.marksDistinct.1 (hmrc M.oneCarrier M.holyCarrier)
  · exact M.tiersPairwiseDistinct.1 (htrc M.catholicFullTier M.baptizedImperfectTier)
  · exact M.seesDistinct (hsec M.romanSee M.dioceseSee)
  · exact M.apostolicAspectsDistinct.1 (hapc M.uniqueEyewitnessFoundation M.transmissibleBishopOffice)
  · exact M.salvationCasesDistinct (hsal M.knowingRefusalCase M.inculpableSeekingCase)
  · cases (hnot .one .holy)
  · cases (hrup .heresy .schism)
  · cases (hecu .permanentRenewal .commonPrayer)
  · cases (hcat .internalFullnessOfMeans .universalHumanMission)
  · cases (hcir .catholicFull .baptizedSeparated)
  · cases (heen .positiveChristBodyMediation .rigoristExclusiveDamnation)
  · cases (hdim .eyewitnessFoundation .episcopalSuccessionGovernance)
  · cases (hasp .intransmissibleWitness .permanentPastoralOffice)

end FormalCCC.Mutants.Pillar1.FourMarksOfChurch
