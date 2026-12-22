import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral

/-!
Catalog of unstated Scriptural-Christological, Creator-Canonical, Sacramental-Grace,
Consensual-Canonical, Liturgical-Ecclesiological, Moral-Ontological, Pastoral-Canonical,
and Cross-Register implicit bridge premises (`IP-1900 .. IP-1907`, reserved block
`1900..1919`) isolated during dual-blind adjudication of Cluster `P2_13_Matrimony`
(`CCC 1601..1666`, `inBriefBlock_44` / `B44`).

Every entry is formalized as an explicit `Prop`-valued `structure` (never a bare
postulate) with a constructive non-redundancy countermodel proving that omitting the
bridge leaves its summary target unprovable even when all body hypotheses hold.
-/

namespace FormalCCC.ImplicitPremises.Pillar2.Matrimony

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1900 tradition="Scriptural-Christological" bridges_ccc=[1616->1659] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1659,body_entails_matrimony_inBrief] rationale="Body 1616 develops the Pauline mystery of spouses imaging Christ and his Bride; summary 1659 compresses that typology into the standalone scriptural definition citing Ephesians 5:25 and 5:32." -/
structure IP1900_PaulineMysterySummaryBridge
    (signifiesChristAndChurchUnion : Prop)
    (paulineEph5SummaryHolds : Prop) : Prop where
  typologyCondensesToEph5Formula :
    signifiesChristAndChurchUnion →
    paulineEph5SummaryHolds

/-! @implicit_premise id=IP-1901 tradition="Creator-Canonical" bridges_ccc=[1601,1603,1617,1652->1660] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1660,body_entails_matrimony_inBrief] rationale="Body 1601, 1603, 1617, and 1652 treat divine institution, spousal purpose, procreation, and baptismal elevation separately; summary 1660 unifies them into the CIC-aligned definition of the baptized covenant raised to sacramental dignity." -/
structure IP1901_CreatorCovenantElevatedBridge
    (authoredByCreator : Prop)
    (bothSpousesBaptized : Prop)
    (orderedToGoodOfSpouses : Prop)
    (orderedToProcreation : Prop)
    (raisedCovenantDefinitionHolds : Prop) : Prop where
  creationAndBaptismYieldCanonicalDefinition :
    authoredByCreator →
    bothSpousesBaptized →
    orderedToGoodOfSpouses →
    orderedToProcreation →
    raisedCovenantDefinitionHolds

/-! @implicit_premise id=IP-1902 tradition="Sacramental-Grace" bridges_ccc=[1616,1617,1641,1642->1661] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1661,body_entails_matrimony_inBrief] rationale="Body 1616..1617 and 1641..1642 state that marriage signifies Christ's ecclesial union and confers proper grace; summary 1661 synthesizes those effects as mutual sanctification aimed explicitly at eternal life." -/
structure IP1902_SpousalGraceSanctificationBridge
    (signifiesChristAndChurchUnion : Prop)
    (perfectsConjugalLove : Prop)
    (strengthensIndissolubleUnity : Prop)
    (sanctifiesTowardEternalLife : Prop) : Prop where
  graceAndSignYieldEternalSanctification :
    signifiesChristAndChurchUnion →
    perfectsConjugalLove →
    strengthensIndissolubleUnity →
    sanctifiesTowardEternalLife

/-! @implicit_premise id=IP-1903 tradition="Consensual-Canonical" bridges_ccc=[1626,1627,1628,1646->1662] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1662,body_entails_matrimony_inBrief] rationale="Body 1626..1628 make free uncoerced consent indispensable while 1646 insists on definitive totality; summary 1662 merges both claims into the concise formula of irrevocable mutual self-donation." -/
structure IP1903_DefinitiveConsentSummaryBridge
    (freeInformedConsent : Prop)
    (noCoercionOrGraveFear : Prop)
    (definitiveMutualGift : Prop)
    (irrevocableSelfGiftFormulaHolds : Prop) : Prop where
  consentAndTotalityYieldIrrevocableFormula :
    freeInformedConsent →
    noCoercionOrGraveFear →
    definitiveMutualGift →
    irrevocableSelfGiftFormulaHolds

/-! @implicit_premise id=IP-1904 tradition="Liturgical-Ecclesiological" bridges_ccc=[1630,1631->1663] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1663,body_entails_matrimony_inBrief] rationale="Body 1630..1631 present liturgical setting, ecclesial rights, and witnessing reasons separately; summary 1663 condenses them into the rule that marriage is publicly celebrated before the Church's representative, witnesses, and faithful assembly." -/
structure IP1904_PublicEcclesialFormBridge
    (ministerReceivesInChurchName : Prop)
    (witnessesPresent : Prop)
    (publicLiturgicalCelebration : Prop)
    (publicAssemblyFormulaHolds : Prop) : Prop where
  liturgicalNormsYieldPublicSummary :
    ministerReceivesInChurchName →
    witnessesPresent →
    publicLiturgicalCelebration →
    publicAssemblyFormulaHolds

/-! @implicit_premise id=IP-1905 tradition="Moral-Ontological" bridges_ccc=[1640,1645,1650,1652->1664] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1664,body_entails_matrimony_inBrief] rationale="Body 1640, 1645, 1650, and 1652 examine indissolubility, monogamy, and fecundity individually; summary 1664 binds them as one essential triad directly excluding polygamy, divorce, and deliberate refusal of fertility." -/
structure IP1905_EssentialTriadSynthesisBridge
    (unityMonogamous : Prop)
    (indissolubleRatifiedConsummated : Prop)
    (opennessToFertility : Prop)
    (triadExcludesCounterActs : Prop) : Prop where
  threePropertiesFormExcludingTriad :
    unityMonogamous →
    indissolubleRatifiedConsummated →
    opennessToFertility →
    triadExcludesCounterActs

/-! @implicit_premise id=IP-1906 tradition="Pastoral-Canonical" bridges_ccc=[1650,1651->1665] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1665,body_entails_matrimony_inBrief] rationale="Body 1650 addresses Eucharistic exclusion after civil remarriage and 1651 urges persistent ecclesial life and child formation; summary 1665 joins divine-law contravention with the ongoing duty to rear children in faith." -/
structure IP1906_RemarriedEcclesialDutyBridge
    (contravenesDivineLaw : Prop)
    (barredFromEucharisticCommunion : Prop)
    (remainsInsideChurch : Prop)
    (childFaithEducationDutyHolds : Prop) : Prop where
  irregularStatusRetainsParentalFaithDuty :
    contravenesDivineLaw →
    barredFromEucharisticCommunion →
    remainsInsideChurch →
    childFaithEducationDutyHolds

/-! @implicit_premise id=IP-1907 tradition="Cross-Register-Pastoral" bridges_ccc=[1655,1656,1657->1666] required_by=[MatrimonyInBriefPredicates,body_entails_inBrief1666,body_entails_matrimony_inBrief] rationale="Paragraphs 1655, 1656, and 1657 are primarily R4_PASTORAL presenting the believing home and baptismal priesthood; summary 1666 crystallizes those pastoral themes as the domestic-church definition for home catechesis and virtues." -/
structure IP1907_DomesticChurchSummaryBridge
    (anchor1655 : PastoralAnchor)
    (anchor1656 : PastoralAnchor)
    (anchor1657 : PastoralAnchor)
    (exercisesBaptismalPriesthood : Prop)
    (domesticChurchDefinitionHolds : Prop) : Prop where
  promotePastoralHomeToDomesticChurchSummary :
    anchor1655.node.cccId = 1655 →
    anchor1656.node.cccId = 1656 →
    anchor1657.node.cccId = 1657 →
    exercisesBaptismalPriesthood →
    domesticChurchDefinitionHolds

/-! ### Non-Redundancy Countermodels (`IP-1900 .. IP-1907`) -/

/-- Countermodel proving `IP-1900` is non-redundant relative to body premises. -/
theorem ip1900_non_redundant :
    ∃ (a b : Prop),
      a ∧ ¬ b ∧
      (IP1900_PaulineMysterySummaryBridge a b → False) := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.typologyCondensesToEph5Formula trivial

/-- Countermodel proving `IP-1901` is non-redundant relative to body premises. -/
theorem ip1901_non_redundant :
    ∃ (a b c d e : Prop),
      a ∧ b ∧ c ∧ d ∧ ¬ e ∧
      (IP1901_CreatorCovenantElevatedBridge a b c d e → False) := by
  refine ⟨True, True, True, True, False, trivial, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.creationAndBaptismYieldCanonicalDefinition trivial trivial trivial trivial

/-- Countermodel proving `IP-1902` is non-redundant relative to body premises. -/
theorem ip1902_non_redundant :
    ∃ (a b c d : Prop),
      a ∧ b ∧ c ∧ ¬ d ∧
      (IP1902_SpousalGraceSanctificationBridge a b c d → False) := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.graceAndSignYieldEternalSanctification trivial trivial trivial

/-- Countermodel proving `IP-1903` is non-redundant relative to body premises. -/
theorem ip1903_non_redundant :
    ∃ (a b c d : Prop),
      a ∧ b ∧ c ∧ ¬ d ∧
      (IP1903_DefinitiveConsentSummaryBridge a b c d → False) := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.consentAndTotalityYieldIrrevocableFormula trivial trivial trivial

/-- Countermodel proving `IP-1904` is non-redundant relative to body premises. -/
theorem ip1904_non_redundant :
    ∃ (a b c d : Prop),
      a ∧ b ∧ c ∧ ¬ d ∧
      (IP1904_PublicEcclesialFormBridge a b c d → False) := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.liturgicalNormsYieldPublicSummary trivial trivial trivial

/-- Countermodel proving `IP-1905` is non-redundant relative to body premises. -/
theorem ip1905_non_redundant :
    ∃ (a b c d : Prop),
      a ∧ b ∧ c ∧ ¬ d ∧
      (IP1905_EssentialTriadSynthesisBridge a b c d → False) := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.threePropertiesFormExcludingTriad trivial trivial trivial

/-- Countermodel proving `IP-1906` is non-redundant relative to body premises. -/
theorem ip1906_non_redundant :
    ∃ (a b c d : Prop),
      a ∧ b ∧ c ∧ ¬ d ∧
      (IP1906_RemarriedEcclesialDutyBridge a b c d → False) := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, ?_⟩
  intro h
  exact h.irregularStatusRetainsParentalFaithDuty trivial trivial trivial

/-- Countermodel proving `IP-1907` is non-redundant relative to pastoral anchors `1655..1657`. -/
theorem ip1907_non_redundant
    (anchor1655 : PastoralAnchor) (anchor1656 : PastoralAnchor) (anchor1657 : PastoralAnchor)
    (hid55 : anchor1655.node.cccId = 1655)
    (hid56 : anchor1656.node.cccId = 1656)
    (hid57 : anchor1657.node.cccId = 1657) :
    ∃ (a b : Prop),
      a ∧ ¬ b ∧
      (IP1907_DomesticChurchSummaryBridge anchor1655 anchor1656 anchor1657 a b → False) := by
  refine ⟨True, False, trivial, id, ?_⟩
  intro h
  exact h.promotePastoralHomeToDomesticChurchSummary hid55 hid56 hid57 trivial

end FormalCCC.ImplicitPremises.Pillar2.Matrimony
