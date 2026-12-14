import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental

/-!
Catalog of unstated Pneumatological-Sacramental, Canonical-Ecclesial, and
Scholastic-Tridentine implicit bridge premises (`IP-1600 .. IP-1603`, reserved block
`1600..1619`) isolated during independent adjudication of Cluster
`P1_30_ForgivenessOfSins` (`CCC 976..983 -> 984..987`, `inBriefBlock_31`).

`InBrief984` requires zero external bridges and is derived directly from `CCC 976`.
Every uncovered bridge premise across `985..987` is formalized as an explicit `Prop`-valued
`structure` (never a bare Lean postulate) with a constructive non-redundancy witness.
-/

namespace FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins

open FormalCCC.Kernel

/-! @implicit_premise id=IP-1600 tradition="Pneumatological-Sacramental" bridges_ccc=[977,981,1215,1262->985] required_by=[ForgivenessOfSinsInBriefPredicates,body_entails_inBrief985,body_entails_forgivenessOfSins_inBrief] rationale="Cross-cluster pneumatological-baptismal link (cf. CCC 1215, 1262): supplements CCC 977's Paschal union and newness-of-life formula with the explicit claim in CCC 985 that Baptism bestows the Holy Spirit." -/
structure IP1600_BaptismImpartsHolySpiritBridge
    (baptismCfg : SacramentalConfig)
    (baptizedLife : SupernaturalLife)
    (baptismBestowsHolySpirit : Prop) : Prop where
  paschalBaptismToSpiritBestowal :
    baptismCfg.sacrament = .baptism →
    baptismCfg.isValid = true →
    baptizedLife.isActive = true →
    baptismBestowsHolySpirit

/-! @implicit_premise id=IP-1601 tradition="Canonical-Ecclesial" bridges_ccc=[981,983,1461,1462->986] required_by=[ForgivenessOfSinsInBriefPredicates,body_entails_inBrief986,body_entails_forgivenessOfSins_inBrief] rationale="Cross-cluster sacramental-order specification (cf. CCC 1461, 1462): synthesizes apostolic-successor mission (981) and Chrysostom's presbyteral power (983) into the explicit dual-order pairing of bishops and priests in CCC 986." -/
structure IP1601_BishopsAndPriestsCollegialOrderBridge
    (bishopMinister : SacramentalMinister)
    (priestMinister : SacramentalMinister)
    (apostolicMinistryActive : Prop)
    (absolutionExercisedByBishopsAndPriests : Prop) : Prop where
  apostolicOrderToBishopPriestPairing :
    bishopMinister.role = .bishop →
    priestMinister.role = .priest →
    apostolicMinistryActive →
    absolutionExercisedByBishopsAndPriests

/-! @implicit_premise id=IP-1602 tradition="Canonical-Sacramental" bridges_ccc=[976,979,980,1446->986] required_by=[ForgivenessOfSinsInBriefPredicates,body_entails_inBrief986,body_entails_forgivenessOfSins_inBrief] rationale="Refines the necessity of post-baptismal Penance (980) alongside Baptism and other forgiving sacraments (976) into CCC 986's canonical ordinary-channel qualifier designating Penance as the normal means." -/
structure IP1602_NormalPenanceChannelBridge
    (penanceCfg : SacramentalConfig)
    (baptismNotSoleUseOfKeys : Prop)
    (exercisedNormallyInPenance : Prop) : Prop where
  postBaptismalKeysToNormalPenanceChannel :
    penanceCfg.sacrament = .penance →
    penanceCfg.isValid = true →
    baptismNotSoleUseOfKeys →
    exercisedNormallyInPenance

/-! @implicit_premise id=IP-1603 tradition="Scholastic-Tridentine" bridges_ccc=[308,977,981,983,1127,1987->987] required_by=[ForgivenessOfSinsInBriefPredicates,body_entails_inBrief987,body_entails_forgivenessOfSins_inBrief] rationale="Cross-pillar Scholastic-Tridentine premise (Roman Catechism I, 11, 6; cf. CCC 308, 1127, 1987): elevates divine confirmation of priestly ministry (983) and baptismal justification (977) into explicit instrumental causality under Christ as sole author of salvation." -/
structure IP1603_RomanCatechismInstrumentalCausalityBridge
    (christPrimaryAuthor : PrimaryCausality)
    (ministerInstrument : SecondaryCausality)
    (baptismCfg : SacramentalConfig)
    (penanceCfg : SacramentalConfig)
    (godConfirmsFromAbove : Prop)
    (romanCatechismInstrumentsAndJustification : Prop) : Prop where
  divineConfirmationToInstrumentalCausality :
    christPrimaryAuthor.sustainsInBeing = true →
    ministerInstrument.sustainedByPrimary = true →
    ministerInstrument.genuineCreatedEfficacy = true →
    baptismCfg.isValid = true →
    penanceCfg.isValid = true →
    godConfirmsFromAbove →
    romanCatechismInstrumentsAndJustification

/-! ### Non-Redundancy Countermodels (`IP-1600 .. IP-1603`) -/

private def mkProbeSacCfg (k : SacramentKind) : SacramentalConfig where
  sacrament := k
  matter := { kind := k, isProperMatter := true, physicalSign := "sacramentalSign" }
  form := { kind := k, isProperForm := true, trinitarianInvocation := (k == .baptism) }
  minister :=
    { role := .priest
      isInStateOfGrace := true
      hasCanonicalJurisdictionOrNecessity := true }
  intention :=
    { voluntary :=
        { isDeliberate := true
          primaryEnd :=
            { targetLabel := "sacramentalAbsolution"
              conformsToTrueGood := true
              orderedToUltimateEnd := true
              isIntrinsicallyEvil := false }
          secondaryEnds := []
          directedToEcclesialAct := true }
      toDoWhatChurchDoes := true }
  recipient :=
    { isLivingHuman := true
      eligibleRecipient := true
      hasFaithOrEcclesialProxy := true
      freeOfMoralObstacle := true
      openToGrace := true }
  context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }

private def probeBaptizedLife : SupernaturalLife where
  grace :=
    { sanctifyingGrace := true
      actualGrace := true
      gratuitouslyGiven := true
      indwellingTrinity := true }
  faith := true
  hope := true
  charity := true
  adoptedFilialStatus := true

private def probeBishop : SacramentalMinister :=
  { role := .bishop, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }

private def probePriest : SacramentalMinister :=
  { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }

private def probePrimaryAuthor : PrimaryCausality :=
  { creator := { label := "ChristSoleAuthor", isInfinite := true, isSimple := true, isEternal := true }
    exNihilo := true
    sustainsInBeing := true
    movesWithoutViolatingFreedom := true }

private def probeMinisterInstrument : SecondaryCausality :=
  { createdAgent :=
      { label := "OrdainedInstrument"
        isFinite := true
        isComposite := true
        isTemporal := true
        isSexDifferentiated := true
        isFallible := true }
    sustainedByPrimary := true
    genuineCreatedEfficacy := true
    autonomousWithinCreatedOrder := true }

theorem ip1600_non_redundant :
    ∃ (tgtSpirit : Prop),
      ¬ tgtSpirit ∧
      ¬ IP1600_BaptismImpartsHolySpiritBridge
          (mkProbeSacCfg .baptism) probeBaptizedLife tgtSpirit := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.paschalBaptismToSpiritBestowal rfl rfl rfl

theorem ip1601_non_redundant :
    ∃ (pMin tgtOrder : Prop),
      pMin ∧ ¬ tgtOrder ∧
      ¬ IP1601_BishopsAndPriestsCollegialOrderBridge
          probeBishop probePriest pMin tgtOrder := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.apostolicOrderToBishopPriestPairing rfl rfl trivial

theorem ip1602_non_redundant :
    ∃ (pKeys tgtNorm : Prop),
      pKeys ∧ ¬ tgtNorm ∧
      ¬ IP1602_NormalPenanceChannelBridge
          (mkProbeSacCfg .penance) pKeys tgtNorm := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.postBaptismalKeysToNormalPenanceChannel rfl rfl trivial

theorem ip1603_non_redundant :
    ∃ (pConf tgtInstr : Prop),
      pConf ∧ ¬ tgtInstr ∧
      ¬ IP1603_RomanCatechismInstrumentalCausalityBridge
          probePrimaryAuthor probeMinisterInstrument
          (mkProbeSacCfg .baptism) (mkProbeSacCfg .penance) pConf tgtInstr := by
  refine ⟨True, False, trivial, id, fun hbr => ?_⟩
  exact hbr.divineConfirmationToInstrumentalCausality rfl rfl rfl rfl rfl trivial

end FormalCCC.ImplicitPremises.Pillar1.ForgivenessOfSins
