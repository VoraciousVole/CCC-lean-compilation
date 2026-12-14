import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Pastoral
import FormalCCC.BlindA.Pillar1.CreedsIntro
import FormalCCC.Adjudicated.Pillar1.CreedsIntro

/-!
Adversarial Red-Team Mutant Suite for Cluster `P1_07_CreedsIntro` (`CCC 185..198`):
- Baptismal Formula & Trinitarian Rule Collapse (`CCC 189, 190, 198`)
- Apostles' / Nicene Erasure & Conciliar Supersession (`CCC 192..196`)
- `R4_PASTORAL` Anchor & Liturgical Disposition Violation (`CCC 188, 197`)
- One-Element Creedal Domain & Twelve-Article Collapse (`CCC 185..187, 190..193`)

Each counter-position (`MUT-1140 .. MUT-1143`, within reserved `MUT-1140..1159`)
is formalized over `CanonicalCreedsIntroModel` and positively refuted under
`CanonicalCreedsIntroBody M` with zero `sorry`s and zero custom axioms (`T5-ADV-03`).
-/

namespace FormalCCC.Mutants.Pillar1.CreedsIntro

open FormalCCC.Kernel
open FormalCCC.BlindA.Pillar1.CreedsIntro
  (SymbolonMeaning CreedDesignation ScripturalTestamentSpan
   CreedThreefoldChapter HistoricalCreedGenre MajorCreedKind)
open FormalCCC.Adjudicated.Pillar1.CreedsIntro

/--
@provenance ccc_id=189 span=0..339 register=R2_SACRAMENTAL
@provenance ccc_id=190 span=0..369 register=R1_ONTOLOGY
@provenance ccc_id=198 span=0..347 register=R1_ONTOLOGY
Baptismal formula and Trinitarian chapter collapse mutant (`CCC 189, 190, 198`):
rejects baptismal validity or Trinitarian invocation, equates Father/Son/Spirit or
creedal chapters, denies *ex nihilo* eternal Creator origin, or strips Fatherhood
relation of origin.
-/
def Mutant_BaptismalFormulaCollapse (M : CanonicalCreedsIntroModel) : Prop :=
  M.baptismalConfig.sacrament ≠ .baptism ∨
  M.baptismalConfig.isValid = false ∨
  M.baptismalConfig.form.trinitarianInvocation = false ∨
  M.trinity.father = M.trinity.son ∨
  M.trinity.son = M.trinity.holySpirit ∨
  M.trinity.father = M.trinity.holySpirit ∨
  M.chapterPerson .firstPersonCreation = M.chapterPerson .secondPersonRedemption ∨
  M.chapterPerson .secondPersonRedemption = M.chapterPerson .thirdPersonSanctification ∨
  M.creation.primaryCause.exNihilo = false ∨
  M.creation.primaryCause.creator.isEternal = false ∨
  M.trinity.personalPropriety M.trinity.father ≠ .paternity

/-- @mutant id=MUT-1140 target=BaptismalFormulaCollapse target_ccc=[189,190,198] -/
theorem refutes_baptismal_formula_collapse
    (M : CanonicalCreedsIntroModel) (hBody : CanonicalCreedsIntroBody M) :
    ¬ Mutant_BaptismalFormulaCollapse M := by
  intro hMut
  have hTri := adjudicated_creedsIntro_triune_and_antiSupersession M hBody
  have hbap := hBody.baptismalRuleValidAndTriune
  have hbeg := hBody.beginsWithGodAlphaOmegaFatherAndCreation
  rcases hMut with hsac | hval | hinv | hfs | hsh | hfh | hc12 | hc23 | hex | het | hpat
  · exact hsac hbap.1
  · rw [hbap.2.1] at hval; cases hval
  · rw [hbap.2.2.1] at hinv; cases hinv
  · exact hbap.2.2.2.1 hfs
  · exact hbap.2.2.2.2.1 hsh
  · exact hbap.2.2.2.2.2.1 hfh
  · exact hTri.2.2.2.1 hc12
  · exact hTri.2.2.2.2.1 hc23
  · rw [hbeg.1] at hex; cases hex
  · rw [hbeg.2.1] at het; cases het
  · exact hpat hbeg.2.2.1

/--
@provenance ccc_id=192 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=193 span=0..292 register=R1_ONTOLOGY
@provenance ccc_id=194 span=0..336 register=R2_SACRAMENTAL
@provenance ccc_id=195 span=0..235 register=R1_ONTOLOGY
@provenance ccc_id=196 span=0..258 register=R1_ONTOLOGY
Apostles' and Nicene Creed erasure mutant (`CCC 192..196`): declares an earlier
creed obsolete or non-edifying, collapses the two preeminent symbols, merges distinct
historical creedal genres, alters the 325/381 council dates, or severs Petrine-Roman
primacy and Nicene completion of the Apostles' catechetical outline.
-/
def Mutant_ApostlesNiceneErasure (M : CanonicalCreedsIntroModel) : Prop :=
  (∃ s : M.HistoricalSymbol, M.supersededOrIrrelevant s ∨ ¬ M.deepensFaithOfAllEras s) ∨
  M.majorSymbolOf .apostlesCreed = M.majorSymbolOf .nicenoConstantinopolitanCreed ∨
  (∃ g1 g2 : HistoricalCreedGenre, g1 ≠ g2 ∧ M.genreWitnessed g1 = M.genreWitnessed g2) ∨
  M.nicaeaYear ≠ 325 ∨
  M.constantinopleYear ≠ 381 ∨
  M.ecclesial.foundation.petrinePrimacyAndSuccession = false ∨
  M.ecclesial.foundation.preservesApostolicDepositOfFaith = false ∨
  M.apostlesOutlineCompletedByNiceneDetail = false

/-- @mutant id=MUT-1141 target=ApostlesNiceneErasure target_ccc=[192,193,194,195,196] -/
theorem refutes_apostles_nicene_erasure
    (M : CanonicalCreedsIntroModel) (hBody : CanonicalCreedsIntroBody M) :
    ¬ Mutant_ApostlesNiceneErasure M := by
  intro hMut
  rcases hMut with ⟨s, hbad⟩ | hmaj | ⟨g1, g2, hne, heq⟩ | h325 | h381 | hpet | hdep | hcomp
  · have hsup := hBody.noEarlierCreedSuperseded.1 s
    rcases hbad with hirr | hnd
    · exact hsup.1 hirr
    · exact hnd hsup.2
  · exact hBody.noEarlierCreedSuperseded.2.1 hmaj
  · exact hBody.historicalGenresPairwiseDistinct.1 g1 g2 hne heq
  · exact h325 hBody.niceneFirstTwoCouncilsAndEastWestCommon.1
  · exact h381 hBody.niceneFirstTwoCouncilsAndEastWestCommon.2.1
  · rw [hBody.apostlesCreedRomanBaptismalAndPetrine.2.1] at hpet; cases hpet
  · rw [hBody.apostlesCreedRomanBaptismalAndPetrine.2.2] at hdep; cases hdep
  · rw [hBody.apostlesOutlineCompletedByNiceneDetailHolds.2.1] at hcomp; cases hcomp

/--
@provenance ccc_id=188 span=0..476 register=R4_PASTORAL
@provenance ccc_id=197 span=0..470 register=R4_PASTORAL
`R4_PASTORAL` anchor violation mutant (`CCC 188, 197`): detaches `pastoral188` or
`liturgical197` from their verified `R4_PASTORAL` paragraph IDs or registers, disables
`disposesToOpenReception`, denies one of the classical *symbolon* meanings, or denies
creedal communion orientation.
-/
def Mutant_PastoralAnchorViolation (M : CanonicalCreedsIntroModel) : Prop :=
  M.pastoral188.node.cccId ≠ 188 ∨
  M.pastoral188.node.primaryRegister ≠ .R4_PASTORAL ∨
  M.liturgical197.anchor.node.cccId ≠ 197 ∨
  M.liturgical197.anchor.node.primaryRegister ≠ .R4_PASTORAL ∨
  M.liturgical197.disposesToOpenReception = false ∨
  (∃ s : SymbolonMeaning, ¬ M.symbolonRoleHeld s) ∨
  M.creedFostersTriuneAndEcclesialCommunion = false

/-- @mutant id=MUT-1142 target=PastoralAnchorViolation target_ccc=[188,197] -/
theorem refutes_pastoral_anchor_violation
    (M : CanonicalCreedsIntroModel) (hBody : CanonicalCreedsIntroBody M) :
    ¬ Mutant_PastoralAnchorViolation M := by
  intro hMut
  have hp := hBody.pastoralAnchorsIntact
  rcases hMut with h188 | hr188 | h197 | hr197 | hdisp | ⟨s, hnos⟩ | hcomm
  · exact h188 hp.1
  · exact hr188 hp.2.1
  · exact h197 hp.2.2.2.2.1
  · exact hr197 hp.2.2.2.2.2.1
  · rw [hp.2.2.2.2.2.2.2.2.1] at hdisp; cases hdisp
  · exact hnos (hp.2.2.2.2.2.2.2.2.2.1 s)
  · rw [hp.2.2.2.2.2.2.2.2.2.2] at hcomm; cases hcomm

/--
@provenance ccc_id=185 span=0..187 register=R1_ONTOLOGY
@provenance ccc_id=186 span=0..730 register=R2_SACRAMENTAL
@provenance ccc_id=187 span=0..248 register=R1_ONTOLOGY
@provenance ccc_id=190 span=0..369 register=R1_ONTOLOGY
@provenance ccc_id=191 span=0..628 register=R1_ONTOLOGY
@provenance ccc_id=192 span=0..430 register=R1_ONTOLOGY
@provenance ccc_id=193 span=0..292 register=R1_ONTOLOGY
One-element creedal domain and article-count collapse mutant (`CCC 185..187, 190..193`):
collapses Trinitarian hypostases, historical genres, threefold chapters, designations,
testament corpora, major creeds, or symbolon roles to singletons, or alters the twelve
apostolic articles.
-/
def Mutant_OneElementCreedalCollapse (M : CanonicalCreedsIntroModel) : Prop :=
  (∀ x y : M.trinity.DivineHypostasis, x = y) ∨
  (∀ g1 g2 : HistoricalCreedGenre, g1 = g2) ∨
  (∀ c1 c2 : CreedThreefoldChapter, c1 = c2) ∨
  (∀ d1 d2 : CreedDesignation, d1 = d2) ∨
  (∀ t1 t2 : ScripturalTestamentSpan, t1 = t2) ∨
  (∀ m1 m2 : MajorCreedKind, m1 = m2) ∨
  (∀ s1 s2 : SymbolonMeaning, s1 = s2) ∨
  M.articleCount ≠ 12

/-- @mutant id=MUT-1143 target=OneElementCreedalCollapse target_ccc=[185,186,187,190,191,192,193] -/
theorem refutes_one_element_creedal_collapse
    (M : CanonicalCreedsIntroModel) (hBody : CanonicalCreedsIntroBody M) :
    ¬ Mutant_OneElementCreedalCollapse M := by
  intro hMut
  rcases hMut with hhyp | hgen | hchap | hdes | hspan | hmaj | hsym | hart
  · exact hBody.baptismalRuleValidAndTriune.2.2.2.1 (hhyp M.trinity.father M.trinity.son)
  · cases (hgen .ancientApostolicChurches .quicumqueAthanasian)
  · cases (hchap .firstPersonCreation .secondPersonRedemption)
  · cases (hdes .professionOfFaith .symbolOfFaith)
  · cases (hspan .oldTestamentCorpus .newTestamentCorpus)
  · cases (hmaj .apostlesCreed .nicenoConstantinopolitanCreed)
  · cases (hsym .recognitionSealHalves .catecheticalSummaryCollection)
  · exact hart hBody.twelveApostolicArticlesHold.2.2.1

end FormalCCC.Mutants.Pillar1.CreedsIntro
