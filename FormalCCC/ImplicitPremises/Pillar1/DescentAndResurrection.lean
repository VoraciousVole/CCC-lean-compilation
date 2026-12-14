import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Pastoral

/-!
Catalog of unstated Creedal, Chalcedonian, Patristic-Eschatological, Paschal-Semiotic,
and Pauline implicit bridge premises (`IP-1420 .. IP-1425`, reserved block `1420..1439`)
uncovered during dual-blind adjudication (`BlindA` vs `BlindB`) of Cluster
`P1_21_DescentAndResurrection` (`CCC 631..658`, `inBriefBlock_20` / `B20` `636..637`
and `inBriefBlock_21` / `B21` `656..658`).

Every bridge premise is formalized as an explicit `Prop`-valued `structure` (never
a bare Lean postulate), annotated with structured bridge metadata, and proved
non-redundant by an explicit constructive Lean countermodel.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection

open FormalCCC.Kernel
open FormalCCC.Structure

/-! @implicit_premise id=IP-1420 tradition="Creedal-Soteriological" bridges_ccc=[631,632,635->636] required_by=[DescentAndResurrectionInBriefPredicates,body_entails_inBrief636,body_entails_descent_B20,canonical_inBrief_iff_blindB,blinda_inBrief_iff_blindb_via_canonical] rationale="Resolves Track A vs Track B boundary on CCC 636: binds the Apostles' Creed attribution in Article 5 intro (631, outside B20.bodyIds), genuine human dying (632), and the Heb 2:14 triumph over death and the devil from R4_PASTORAL node 635 into CCC 636's explicit R1_ONTOLOGY confession that Jesus died for us and vanquished the devil." -/
structure IP1420_ApostlesCreedDescentVictoryFormulaBridge
    (union : HypostaticUnion)
    (pastoral635 : PastoralAnchor)
    (paschalUnityInCreed631 : Prop)
    (realDeathAndSoulSojourn632 : Prop)
    (devilPowerConqueredHeb2_14 : Prop)
    (apostlesCreedDescentConfessesRealDeathAndConquestForUs : Prop) : Prop where
  creedAndPastoralVictoryToInBrief636 :
    union.humanSpec.composition.hasMaterialBody = true →
    union.humanSpec.composition.hasSpiritualSoul = true →
    pastoral635.node.cccId = 635 →
    paschalUnityInCreed631 →
    realDeathAndSoulSojourn632 →
    devilPowerConqueredHeb2_14 →
    apostlesCreedDescentConfessesRealDeathAndConquestForUs

/-! @implicit_premise id=IP-1421 tradition="Chalcedonian-Hypostatic" bridges_ccc=[626,632,650->637] required_by=[DescentAndResurrectionInBriefPredicates,body_entails_inBrief637,body_entails_descent_B20] rationale="Cross-cluster link to CCC 626 (and B21 paragraph 650): extends Christ's human soul sojourn among the dead (632) and the Son's hypostatic ownership of human nature into CCC 637's explicit Christological thesis that his separated human soul stayed united to his divine Person during the descent." -/
structure IP1421_SoulUnitedToDivinePersonInDescentBridge
    (union : HypostaticUnion)
    (soulJoinedDeadAsSavior : Prop)
    (divineUnionWithSeparatedParts : Prop)
    (humanSoulUnitedToDivinePersonInDescent : Prop) : Prop where
  tombHypostaticContinuityToDescent :
    union.natureOwner union.humanNature = union.trinity.son →
    union.withoutDivision = true →
    union.withoutSeparation = true →
    soulJoinedDeadAsSavior →
    divineUnionWithSeparatedParts →
    humanSoulUnitedToDivinePersonInDescent

/-! @implicit_premise id=IP-1422 tradition="Patristic-Eschatological" bridges_ccc=[633->637] required_by=[DescentAndResurrectionInBriefPredicates,body_entails_inBrief637,body_entails_descent_B20] rationale="Elevates Sheol's deprivation of the beatific vision and Christ's deliverance of the just in Abraham's bosom (633, verified via Kernel.CreedExt.EschatologicalJudgment) into CCC 637's explicit heavenly-entry summary stating that he opened heaven's gates for the preceding righteous." -/
structure IP1422_SheolDeliveranceToHeavenGatesBridge
    (esch : EschatologicalJudgment)
    (sheolDeprivedOfVision : Prop)
    (deliveredJustInAbrahamsBosom : Prop)
    (openedHeavensGatesForPriorJust : Prop) : Prop where
  abrahamsBosomReleaseToHeavenGates :
    esch.isCanonical = true →
    sheolDeprivedOfVision →
    deliveredJustInAbrahamsBosom →
    openedHeavensGatesForPriorJust

/-! @implicit_premise id=IP-1423 tradition="Paschal-Semiotic" bridges_ccc=[627,640,648->657] required_by=[DescentAndResurrectionInBriefPredicates,body_entails_inBrief657,body_entails_resurrection_B21] rationale="Cross-cluster link to CCC 627 (incorruption): upgrades the empty tomb and linen cloths as an essential yet non-direct sign (640) alongside Trinitarian raising power (648) into CCC 657's stronger semiotic statement that they signify in themselves escape from death's bonds and corruption." -/
structure IP1423_EmptyTombIncorruptionSignBridge
    (emptyTombEssentialSign : Prop)
    (linenClothsNonHumanAbsence : Prop)
    (trinitarianRaisingPower : Prop)
    (emptyTombSignifiesInItselfCorruptionEscape : Prop) : Prop where
  essentialSignToIncorruptionEscape :
    emptyTombEssentialSign →
    linenClothsNonHumanAbsence →
    trinitarianRaisingPower →
    emptyTombSignifiesInItselfCorruptionEscape

/-! @implicit_premise id=IP-1424 tradition="Paschal-Apologetic" bridges_ccc=[640,641,644->657] required_by=[DescentAndResurrectionInBriefPredicates,body_entails_inBrief657,body_entails_resurrection_B21,canonical_inBrief_iff_blindB,blinda_inBrief_iff_blindb_via_canonical] rationale="Resolves Track A vs Track B boundary on CCC 657: connects discovery of the empty tomb and linen cloths as a first recognition step (640..641) and encounter-generated faith (644) into CCC 657's explicit second sentence stating that those signs prepared the apostles and women to meet the risen Jesus." -/
structure IP1424_EmptyTombPreparesEncounterBridge
    (emptyTombFirstStep : Prop)
    (womenAndPeterDiscoveredTomb : Prop)
    (encounterGeneratedFaith : Prop)
    (emptyTombPreparedDisciplesEncounter : Prop) : Prop where
  tombDiscoveryToEncounterPreparation :
    emptyTombFirstStep →
    womenAndPeterDiscoveredTomb →
    encounterGeneratedFaith →
    emptyTombPreparedDisciplesEncounter

/-! @implicit_premise id=IP-1425 tradition="Pauline-Eschatological" bridges_ccc=[654,655->658] required_by=[DescentAndResurrectionInBriefPredicates,body_entails_inBrief658,body_entails_resurrection_B21] rationale="Synthesizes present Paschal justification and filial adoption (654) with Christ as firstfruits of future bodily resurrection (655) via Col 1:18 and Rom 8:11 into the explicit two-stage partition of CCC 658 contrasting present soul justification with future bodily vivification." -/
structure IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge
    (newLife : SupernaturalLife)
    (esch : EschatologicalJudgment)
    (justificationAndFilialAdoption : Prop)
    (firstfruitsOfFutureResurrection : Prop)
    (col118Rom811SoulNowBodyLaterPartition : Prop) : Prop where
  graceAndFirstfruitsToSoulBodyPartition :
    newLife.isActive = true →
    esch.bodilyResurrectionAllDead = true →
    esch.soulReunitedWithOwnBody = true →
    justificationAndFilialAdoption →
    firstfruitsOfFutureResurrection →
    col118Rom811SoulNowBodyLaterPartition

/-! ### Non-Redundancy Countermodels (`IP-1420 .. IP-1425`) -/

private def probeTrinity : TrinitarianOntology where
  DivineOusia := CanonicalDivineOusia
  DivineHypostasis := CanonicalDivineHypostasis
  OperationAdExtra := Unit
  godOusia := .oneGodhead
  father := .father
  son := .son
  holySpirit := .holySpirit
  ousiaOf := CanonicalDivineHypostasis.ousiaOf
  oneIndivisibleOusia := fun o => by cases o; rfl
  fatherIsGod := rfl
  sonIsGod := rfl
  spiritIsGod := rfl
  threeDistinctHypostases := canonicalHypostasis_distinct
  completeTriad := fun h => by
    cases h
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun h => absurd heq h⟩
    · exact ⟨Or.inr heq, fun h => h⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

private def probeCompositeHuman : CompositeHumanNature where
  creatureProfile :=
    { label := "ProbeRisenHumanity"
      isFinite := true
      isComposite := true
      isTemporal := true
      isSexDifferentiated := true
      isFallible := false }
  hasMaterialBody := true
  hasSpiritualSoul := true
  soulIsFormOfBody := true
  formsSingleHumanNature := true
  soulOrigin := .immediateCreationByGod
  soulIsImmortal := true
  bodyReunitedAtResurrection := true
  spiritOrderedToSupernaturalEnd := true
  noDualityInSoul := true
  bodyIsGood := true

private def probeUnion : HypostaticUnion where
  trinity := probeTrinity
  divineSpec :=
    { creator := { label := "ProbeLogos", isInfinite := true, isSimple := true, isEternal := true }
      consubstantialWithFather := true
      uncreatedAndImpassible := true }
  humanSpec :=
    { composition := probeCompositeHuman
      assumedRationalSoul := true
      trueCorporealFlesh := true
      likeUsExceptSin := true }
  Nature := ChristologicalNatureKind
  Will := ChristologicalWillKind
  divineNature := .divineNature
  humanNature := .humanNature
  twoDistinctNatures := by intro h; cases h
  completeDualNatures := fun n => by
    cases n
    · left; rfl
    · right; rfl
  natureOwner := fun _ => .son
  divineNatureOwnedBySon := rfl
  humanNatureAssumedBySon := rfl
  willOf := fun
    | .divineWill => .divineNature
    | .humanWill => .humanNature
  divineWill := .divineWill
  humanWill := .humanWill
  divineWillBelongsToDivineNature := rfl
  humanWillBelongsToHumanNature := rfl
  withoutConfusion := true
  withoutChange := true
  withoutDivision := true
  withoutSeparation := true
  humanWillCooperatingWithDivine := true
  humanWillNotOpposed := true
  actsAttributedToSonPerson := true

private def probeEschatology : EschatologicalJudgment where
  particularTiming := .particularAtDeath
  generalTiming := .generalFinalAtParousia
  particularPrecedesGeneral := true
  particularAppliesToImmortalSoulAtDeath := true
  generalIncludesBodilyResurrection := true
  generalRevealsCosmicMeaning := true
  bodilyResurrectionAllDead := true
  soulReunitedWithOwnBody := true
  newHeavensAndNewEarth := true
  purgatoryAssuredOfSalvation := true
  purgatoryDistinctFromHell := true
  hellIsRealPossibleState := true
  selfExclusionByUnrepentedMortalSin := true
  godPredestinesNoneToHell := true
  mechanicalUniversalismRejected := true

private def probeNewLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

private def probeNode635 : ParagraphNode where
  cccId := 635
  pillar := 1
  hierarchyPath := ["Part 1", "Article 5"]
  isInBrief := false
  summarizesBodyIds := []
  summarizedByInBriefIds := [636, 637]
  textSha256 := "probe635"
  charLength := 1215
  editionNote := none
  marginCrossRefs := []
  footnotes := [{ footnoteNum := 1, category := .SCRIPTURE }]
  primaryRegister := .R4_PASTORAL
  secondaryRegisters := [.R1_ONTOLOGY]

private def probePastoral635 : PastoralAnchor where
  node := probeNode635
  span := { cccId := 635, spanStart := 0, spanEnd := 1215, register := .R4_PASTORAL }
  isPastoral := rfl
  validNode := rfl
  validSpan := rfl

theorem ip1420_non_redundant :
    ∃ (pCreed pDeath pConq tgt636 : Prop),
      pCreed ∧ pDeath ∧ pConq ∧ ¬ tgt636 ∧
      ¬ IP1420_ApostlesCreedDescentVictoryFormulaBridge
          probeUnion probePastoral635 pCreed pDeath pConq tgt636 := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.creedAndPastoralVictoryToInBrief636 rfl rfl rfl trivial trivial trivial

theorem ip1421_non_redundant :
    ∃ (pSoul pSep tgtPerson : Prop),
      pSoul ∧ pSep ∧ ¬ tgtPerson ∧
      ¬ IP1421_SoulUnitedToDivinePersonInDescentBridge
          probeUnion pSoul pSep tgtPerson := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.tombHypostaticContinuityToDescent rfl rfl rfl trivial trivial

theorem ip1422_non_redundant :
    ∃ (pVis pJust tgtGates : Prop),
      pVis ∧ pJust ∧ ¬ tgtGates ∧
      ¬ IP1422_SheolDeliveranceToHeavenGatesBridge
          probeEschatology pVis pJust tgtGates := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.abrahamsBosomReleaseToHeavenGates rfl trivial trivial

theorem ip1423_non_redundant :
    ∃ (pSign pCloths pPow tgtEsc : Prop),
      pSign ∧ pCloths ∧ pPow ∧ ¬ tgtEsc ∧
      ¬ IP1423_EmptyTombIncorruptionSignBridge pSign pCloths pPow tgtEsc := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.essentialSignToIncorruptionEscape trivial trivial trivial

theorem ip1424_non_redundant :
    ∃ (pStep pDisc pGrace tgtPrep : Prop),
      pStep ∧ pDisc ∧ pGrace ∧ ¬ tgtPrep ∧
      ¬ IP1424_EmptyTombPreparesEncounterBridge pStep pDisc pGrace tgtPrep := by
  refine ⟨True, True, True, False, trivial, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.tombDiscoveryToEncounterPreparation trivial trivial trivial

theorem ip1425_non_redundant :
    ∃ (pJust pFirst tgtPart : Prop),
      pJust ∧ pFirst ∧ ¬ tgtPart ∧
      ¬ IP1425_Col1_18Rom8_11SoulBodyResurrectionBridge
          probeNewLife probeEschatology pJust pFirst tgtPart := by
  refine ⟨True, True, False, trivial, trivial, id, fun hbr => ?_⟩
  exact hbr.graceAndFirstfruitsToSoulBodyPartition rfl rfl rfl trivial trivial

end FormalCCC.ImplicitPremises.Pillar1.DescentAndResurrection
