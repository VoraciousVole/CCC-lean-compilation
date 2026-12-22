import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Models.CanonicalUniverse
import FormalCCC.BlindA.Pillar2.CelebratingLiturgy
import FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy
import FormalCCC.Adjudicated.Pillar2.CelebratingLiturgy
import FormalCCC.Models.Pillar2.CelebratingLiturgy

/-!
Adversarial Red-Team Mutant Suite for Cluster `P2_04_CelebratingLiturgy`
(`CCC 1135..1199`, reserved `MUT-1720..MUT-1739`):
- `MUT-1720`: `OneElementAssemblyCollapse` (`CCC 1142..1144`)
- `MUT-1721`: `PrivateIndividualistLiturgy` (`CCC 1140`)
- `MUT-1722`: `OrdainedNonOrdainedOrderCollapse` (`CCC 1142..1144`)
- `MUT-1723`: `AbolishCosmicAndSocialSigns` (`CCC 1152, 1155`)
- `MUT-1724`: `IdolatrousIconHonor` (`CCC 1159, 1161, 1192`, explicitly consuming `IP-1721`)
- `MUT-1725`: `ExclusiveSingleSacredSite` (`CCC 1179..1180`)
- `MUT-1726`: `BrokenLiturgyAxesOrModalism` (`CCC 1136, 1140, 1145, 1155`)

Every mutant admits an explicit counterfeit `M_heretic : CanonicalCelebratingLiturgyModel`
witness without `CanonicalCelebratingLiturgyBody` and is machine-checked refuted (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar2.CelebratingLiturgy

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy
open FormalCCC.BlindA.Pillar2.CelebratingLiturgy
  (AssemblyOffice SacredImageSubject ImageHonorMode)
open FormalCCC.Adjudicated.Pillar2.CelebratingLiturgy
open FormalCCC.Models.Pillar2.CelebratingLiturgy

/-! ## MUT-1720: One-Element Assembly Collapse -/

/--
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Collapses distinct liturgical assembly participants (`ordained`, `nonOrdained`, `lay`)
into a single undifferentiated participant.
-/
def Mutant_OneElementAssemblyCollapse (M : CanonicalCelebratingLiturgyModel) : Prop :=
  M.ordainedParticipant = M.nonOrdainedParticipant ∨
  M.nonOrdainedParticipant = M.layParticipant ∨
  M.ordainedParticipant = M.layParticipant

/-- @mutant id=MUT-1720 target=OneElementAssemblyCollapse target_ccc=[1142,1143,1144] -/
theorem refutes_one_element_assembly_collapse
    (M : CanonicalCelebratingLiturgyModel)
    (hBody : CanonicalCelebratingLiturgyBody M) :
    ¬ Mutant_OneElementAssemblyCollapse M := by
  intro hMut
  rcases hMut with h1 | h2 | h3
  · exact hBody.orderedParticipantsAndExclusiveOffices.1 h1
  · exact hBody.orderedParticipantsAndExclusiveOffices.2.2.1 h2
  · exact hBody.orderedParticipantsAndExclusiveOffices.2.1 h3

/-- Counterfeit `M_heretic` witness collapsing `AssemblyParticipant` to `Unit` without `Body`. -/
theorem counterfeit_satisfies_one_element_assembly_collapse :
    ∃ M_heretic : CanonicalCelebratingLiturgyModel,
      Mutant_OneElementAssemblyCollapse M_heretic := by
  refine ⟨{ canonicalCelebratingLiturgyModel with
              AssemblyParticipant := Unit
              ordainedParticipant := ()
              nonOrdainedParticipant := ()
              layParticipant := ()
              officeOf := fun _ => .baptizedFaithful
              performsPart := fun _ _ => false }, Or.inl rfl⟩

/-! ## MUT-1721: Private Individualist Liturgy -/

/--
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
Treats liturgical celebration as a private individual function rather than the public
action of the whole Church preferring communal assembly.
-/
def Mutant_PrivateIndividualistLiturgy (M : CanonicalCelebratingLiturgyModel) : Prop :=
  M.isPrivateFunction = true ∨
  M.isCelebrationOfWholeChurch = false ∨
  M.prefersCommunalCelebration = false

/-- @mutant id=MUT-1721 target=PrivateIndividualistLiturgy target_ccc=[1140] -/
theorem refutes_private_individualist_liturgy
    (M : CanonicalCelebratingLiturgyModel)
    (hBody : CanonicalCelebratingLiturgyBody M) :
    ¬ Mutant_PrivateIndividualistLiturgy M := by
  intro hMut
  have hnp := liturgy_never_private_under_body hBody
  rcases hMut with h1 | h2 | h3
  · rw [hnp.1] at h1; cases h1
  · rw [hnp.2.1] at h2; cases h2
  · rw [hnp.2.2] at h3; cases h3

/-- Counterfeit `M_heretic` witness setting `isPrivateFunction := true` without `Body`. -/
theorem counterfeit_satisfies_private_individualist_liturgy :
    ∃ M_heretic : CanonicalCelebratingLiturgyModel,
      Mutant_PrivateIndividualistLiturgy M_heretic :=
  ⟨{ canonicalCelebratingLiturgyModel with isPrivateFunction := true }, Or.inl rfl⟩

/-! ## MUT-1722: Ordained / Non-Ordained Order Collapse -/

/--
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Collapses the sacramental distinction between ordained ministry conferred by Holy Orders
and non-ordained liturgical offices.
-/
def Mutant_OrdainedNonOrdainedOrderCollapse (M : CanonicalCelebratingLiturgyModel) : Prop :=
  M.nonOrdainedConferredByHolyOrders = true ∨
  M.ordainedConsecratedByHolyOrders = false ∨
  M.officeOf M.ordainedParticipant = M.officeOf M.nonOrdainedParticipant

/-- @mutant id=MUT-1722 target=OrdainedNonOrdainedOrderCollapse target_ccc=[1142,1143,1144] -/
theorem refutes_ordained_nonordained_order_collapse
    (M : CanonicalCelebratingLiturgyModel)
    (hBody : CanonicalCelebratingLiturgyBody M) :
    ¬ Mutant_OrdainedNonOrdainedOrderCollapse M := by
  intro hMut
  have hsep := ordained_distinct_from_nonordained_under_body hBody
  rcases hMut with h1 | h2 | h3
  · rw [hsep.2.1] at h1; cases h1
  · rw [hsep.1] at h2; cases h2
  · exact hsep.2.2.2 h3

/-- Counterfeit `M_heretic` witness setting `nonOrdainedConferredByHolyOrders := true`. -/
theorem counterfeit_satisfies_ordained_nonordained_order_collapse :
    ∃ M_heretic : CanonicalCelebratingLiturgyModel,
      Mutant_OrdainedNonOrdainedOrderCollapse M_heretic :=
  ⟨{ canonicalCelebratingLiturgyModel with nonOrdainedConferredByHolyOrders := true }, Or.inl rfl⟩

/-! ## MUT-1723: Abolition of Cosmic and Social Signs -/

/--
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Claims sacramental signs abolish rather than purify cosmic and social signs, or severs
the sacramental word from accomplishing what it signifies.
-/
def Mutant_AbolishCosmicAndSocialSigns (M : CanonicalCelebratingLiturgyModel) : Prop :=
  M.abolishesCosmicAndSocialSigns = true ∨
  M.purifiesAndIntegratesCosmicAndSocialSigns = false ∨
  M.inseparableAsAccomplishingSignified = false

/-- @mutant id=MUT-1723 target=AbolishCosmicAndSocialSigns target_ccc=[1152,1155] -/
theorem refutes_abolish_cosmic_and_social_signs
    (M : CanonicalCelebratingLiturgyModel)
    (hBody : CanonicalCelebratingLiturgyBody M) :
    ¬ Mutant_AbolishCosmicAndSocialSigns M := by
  intro hMut
  have hsw := signs_and_word_action_under_body hBody
  rcases hMut with h1 | h2 | h3
  · rw [hsw.1] at h1; cases h1
  · rw [hsw.2.1] at h2; cases h2
  · rw [hsw.2.2.2] at h3; cases h3

/-- Counterfeit `M_heretic` witness setting `abolishesCosmicAndSocialSigns := true`. -/
theorem counterfeit_satisfies_abolish_cosmic_and_social_signs :
    ∃ M_heretic : CanonicalCelebratingLiturgyModel,
      Mutant_AbolishCosmicAndSocialSigns M_heretic :=
  ⟨{ canonicalCelebratingLiturgyModel with abolishesCosmicAndSocialSigns := true }, Or.inl rfl⟩

/-! ## MUT-1724: Idolatrous Icon Honor (`IP-1721` Nicaea II Separation) -/

/--
@provenance ccc_id=1159 span=0..496 register=R4_PASTORAL
@provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
Renders divine adoration (`latria`) to created subjects (Mary, angels, or saints).
-/
def Mutant_IdolatrousIconHonor (M : CanonicalCelebratingLiturgyModel) : Prop :=
  M.iconHonorOf .motherOfGod = .adoration ∨
  M.iconHonorOf .holyAngels = .adoration ∨
  M.iconHonorOf .saintsAndJust = .adoration

/--
@mutant id=MUT-1724 target=IdolatrousIconHonor target_ccc=[1159,1161,1192]
Because `DIV-P2-0402` deliberately isolates Nicaea II's `latria`/`dulia` split outside
`CanonicalCelebratingLiturgyBody` inside `IP-1721`, refuting idolatry explicitly requires
`ip1721` together with its `iconHonorOf` synchronization (`hHonorSync`).
-/
theorem refutes_idolatrous_icon_honor
    (M : CanonicalCelebratingLiturgyModel)
    (hBody : CanonicalCelebratingLiturgyBody M)
    (ip1721 : IP1721_IconAdorationVenerationSplit
      (M.iconsOfChristAndSaintsVenerable = true)
      M.christReceivesAdorationOnly
      M.creaturesReceiveVenerationOnly)
    (hHonorSync : M.creaturesReceiveVenerationOnly →
      ∀ s : SacredImageSubject, s ≠ .christIncarnate → M.iconHonorOf s = .veneration) :
    ¬ Mutant_IdolatrousIconHonor M := by
  intro hMut
  have h1192 := adjudicated_entails_1192 M hBody ip1721
  have hv := hHonorSync h1192.2.2.2.2
  rcases hMut with h1 | h2 | h3
  · rw [hv .motherOfGod (by decide)] at h1; cases h1
  · rw [hv .holyAngels (by decide)] at h2; cases h2
  · rw [hv .saintsAndJust (by decide)] at h3; cases h3

/-- Sanity witness confirming `hBody`, `ip1721`, and `hHonorSync` are jointly satisfiable. -/
theorem idolatrous_icon_honor_hypotheses_jointly_satisfiable :
    ∃ (M : CanonicalCelebratingLiturgyModel),
      CanonicalCelebratingLiturgyBody M ∧
      IP1721_IconAdorationVenerationSplit
        (M.iconsOfChristAndSaintsVenerable = true)
        M.christReceivesAdorationOnly
        M.creaturesReceiveVenerationOnly ∧
      (M.creaturesReceiveVenerationOnly →
        ∀ s : SacredImageSubject, s ≠ .christIncarnate → M.iconHonorOf s = .veneration) :=
  ⟨canonicalCelebratingLiturgyModel,
   canonicalCelebratingLiturgyBody,
   canonicalCelebratingLiturgyIPs.ip1721,
   fun h => h⟩

/-- Counterfeit `M_heretic` witness giving `.adoration` to creatures without `IP-1721`. -/
theorem counterfeit_satisfies_idolatrous_icon_honor :
    ∃ M_heretic : CanonicalCelebratingLiturgyModel,
      Mutant_IdolatrousIconHonor M_heretic :=
  ⟨{ canonicalCelebratingLiturgyModel with iconHonorOf := fun _ => .adoration }, Or.inl rfl⟩

/-! ## MUT-1725: Exclusive Single Sacred Site -/

/--
@provenance ccc_id=1179 span=0..511 register=R4_PASTORAL
@provenance ccc_id=1180 span=0..285 register=R4_PASTORAL
Restricts New Covenant worship exclusively to a single geographical place or denies
that Christ is the true spiritual temple signified by visible church buildings.
-/
def Mutant_ExclusiveSingleSacredSite (M : CanonicalCelebratingLiturgyModel) : Prop :=
  M.tiedExclusivelyToOnePlace = true ∨
  M.christIsTrueSpiritualTemple = false ∨
  M.visibleBuildingsSignifyLivingChurch = false

/-- @mutant id=MUT-1725 target=ExclusiveSingleSacredSite target_ccc=[1179,1180] -/
theorem refutes_exclusive_single_sacred_site
    (M : CanonicalCelebratingLiturgyModel)
    (hBody : CanonicalCelebratingLiturgyBody M) :
    ¬ Mutant_ExclusiveSingleSacredSite M := by
  intro hMut
  have hg := grace_and_nonlocal_worship_under_body hBody
  have h1197 := adjudicated_entails_1197 M hBody
  rcases hMut with h1 | h2 | h3
  · rw [hg.2.1] at h1; cases h1
  · rw [h1197.2.1] at h2; cases h2
  · rw [hg.2.2] at h3; cases h3

/-- Counterfeit `M_heretic` witness setting `tiedExclusivelyToOnePlace := true`. -/
theorem counterfeit_satisfies_exclusive_single_sacred_site :
    ∃ M_heretic : CanonicalCelebratingLiturgyModel,
      Mutant_ExclusiveSingleSacredSite M_heretic :=
  ⟨{ canonicalCelebratingLiturgyModel with tiedExclusivelyToOnePlace := true }, Or.inl rfl⟩

/-! ## MUT-1726: Broken Liturgy Axes or Trinitarian Modalism -/

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Breaks `Kernel.SacramentsExt` axis synchronization, rejects canonical Trinitarian liturgy,
or collapses distinct divine Hypostases.
-/
def Mutant_BrokenLiturgyAxesOrModalism (M : CanonicalCelebratingLiturgyModel) : Prop :=
  M.liturgyAxes.isCanonical = false ∨
  M.trinitarianLiturgy.isCanonical = false ∨
  M.trinity.father = M.trinity.son ∨
  M.trinity.son = M.trinity.holySpirit ∨
  M.liturgyAxes.celebratedByWholeChrist ≠ M.actionOfWholeChrist

/-- @mutant id=MUT-1726 target=BrokenLiturgyAxesOrModalism target_ccc=[1136,1140,1145,1155] -/
theorem refutes_broken_liturgy_axes_or_modalism
    (M : CanonicalCelebratingLiturgyModel)
    (hBody : CanonicalCelebratingLiturgyBody M) :
    ¬ Mutant_BrokenLiturgyAxesOrModalism M := by
  intro hMut
  have hs := hBody.kernelLiturgySync
  rcases hMut with h1 | h2 | h3 | h4 | h5
  · rw [hs.2.2.1] at h1; cases h1
  · rw [hs.2.1] at h2; cases h2
  · exact hs.2.2.2.2.2.2.2.2.1 h3
  · exact hs.2.2.2.2.2.2.2.2.2.1 h4
  · exact h5 hs.2.2.2.1

/-- Counterfeit `M_heretic` witness flipping `liturgyAxes.celebratedByWholeChrist := false`. -/
theorem counterfeit_satisfies_broken_liturgy_axes_or_modalism :
    ∃ M_heretic : CanonicalCelebratingLiturgyModel,
      Mutant_BrokenLiturgyAxesOrModalism M_heretic :=
  ⟨{ canonicalCelebratingLiturgyModel with
       liturgyAxes := { Ω₀.liturgicalEconomy.axes with celebratedByWholeChrist := false } },
   Or.inl rfl⟩

end FormalCCC.Mutants.Pillar2.CelebratingLiturgy
