import FormalCCC.Models.CanonicalUniverse
import FormalCCC.Adjudicated.Pillar2.PaschalMysteryInSacraments
import FormalCCC.ImplicitPremises.Pillar2.PaschalMysteryInSacraments

/-!
Constructive shared-universe (`Ω₀`) model witness for Pillar 2 cluster
`P2_03_PaschalMysteryInSacraments` (`CCC 1113..1134`, Tier 1, `inBriefBlock_35` / `B35`):
- Projects all shared singletons (`trinity`, `hypostaticUnion`, `ecclesial`, `eschatology`,
  `liturgy`, `taxonomy`), carriers (`Person`, `Act`, `SacramentEvent`), and factorization
  maps (`toKernelAct`, `toSacramentalConfig`) directly from `Ω₀` by `rfl`.
- Grounds `hasSanctifyingGrace` and `personLivesForGodInChrist` on
  `(Ω₀.personLedger p).hasSanctifyingGrace = true` (strictly distinct from `isBaptized`).
- Instantiates all three adjudicated structures:
  `CanonicalPaschalMysteryInSacramentsModel`, `CanonicalPaschalMysteryInSacramentsBody`,
  and `PaschalMysteryInBriefPredicates` (via `IP-1700` .. `IP-1704`).
- Exports four strict non-degeneracy witnesses (`WIT-1700` .. `WIT-1703`).
-/

namespace FormalCCC.Models.Pillar2.PaschalMysteryInSacraments

open FormalCCC.Kernel
open FormalCCC.Models.CanonicalUniverse
open FormalCCC.Adjudicated.Pillar2.PaschalMysteryInSacraments
open FormalCCC.ImplicitPremises.Pillar2.PaschalMysteryInSacraments

/-! ## Section 1: Concrete Unconstrained Cluster Carriers & Sub-Record Builders -/

/--
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
Two-element carrier separating earthly visible sign from risen sacramental power.
-/
inductive CanonicalPaschalCarrier where
  | earthlyVisibleSign
  | risenSacramentalPower
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
Faith-content carrier distinguishing the apostolic deposit from a divergent formulation.
-/
inductive CanonicalFaithDeposit where
  | apostolicRuleOfFaith
  | divergentFormulation
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
Liturgical rite carrier separating an established apostolic rite from a lawfully adapted form.
-/
inductive CanonicalRiteForm where
  | apostolicRite
  | lawfullyAdaptedRite
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Canonical character-seal state builder aligned bidirectionally with `SacramentKind.hasCharacter`
and `SacramentKind.isRepeatable` across all seven sacraments.
-/
def mkCanonicalCharacterState (s : SacramentKind) : IndelibleCharacterState :=
  let ch := s.hasCharacter
  { sacrament := s
    hasCharacter := ch
    configuresToChristAndChurch := ch
    positiveDispositionForGrace := ch
    promiseOfDivineProtection := ch
    vocationToWorshipAndService := ch
    remainsForever := ch
    repeatable := s.isRepeatable
    activeGracePresent := true }

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Canonical character-effect builder assigning permanent seal flags strictly to Baptism,
Confirmation, and Holy Orders (never to non-character rites such as Eucharist).
-/
def mkCanonicalCharacterSealEffects (s : SacramentKind) : CharacterSealEffects :=
  let ch := s.hasCharacter
  { sharesChristsPriesthood := ch
    configuresToChristAndChurch := ch
    wroughtByHolySpirit := ch
    indeliblePermanent := ch
    positiveGraceDisposition := ch
    guaranteeOfDivineProtection := ch
    vocationToWorshipAndService := ch
    nonRepeatable := ch }

/--
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
Canonical proper-grace profile builder for each of the seven sacraments.
-/
def mkCanonicalGraceProfile (s : SacramentKind) : SacramentalGraceProfile :=
  { sacrament := s
    necessaryForBelievers := true
    graceOfHolySpiritGivenByChrist := true
    properToThisSacrament := true
    healsAndTransforms := true
    conformsToSonOfGod := true
    filialAdoptionAndDivineParticipation := true
    respectsGodsFreedomOutsideRite := true }

/-! ## Section 2: `Ω₀`-Anchored Canonical Model Witness -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
@provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
@provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Concrete model witness for `P2_03_PaschalMysteryInSacraments` built directly atop the
shared canonical universe `Ω₀`. All grace and life predicates read
`(Ω₀.personLedger p).hasSanctifyingGrace = true` rather than `isBaptized`.
-/
def canonicalPaschalMysteryModel : CanonicalPaschalMysteryInSacramentsModel where
  trinity := Ω₀.trinity
  hypostaticUnion := Ω₀.hypostaticUnion
  ecclesial := Ω₀.ecclesial
  eschatology := Ω₀.eschatology
  liturgy := Ω₀.liturgicalEconomy.trinitarian
  Person := Ω₀.Person
  Act := Ω₀.Act
  SacramentEvent := Ω₀.SacramentEvent
  toKernelAct := Ω₀.toKernelAct
  toSacramentalConfig := Ω₀.toSacramentalConfig
  Phase := ChristMysteryPhase
  Rite := CanonicalRiteForm
  FaithContent := CanonicalFaithDeposit
  PaschalMysteryCarrier := CanonicalPaschalCarrier
  paschalElementA := .earthlyVisibleSign
  paschalElementB := .risenSacramentalPower
  witnessLay := ⟨.adultConvert, .baptizedInGrace⟩
  witnessOrdained := ⟨.parishPriest, .ordainedMinisterInGrace⟩
  witnessUnworthyOrdained := ⟨.unworthyPriest, .unworthyOrdainedMinister⟩
  witnessUnbaptized := ⟨.sincereSeeker, .invincibleIgnoranceGoodFaith⟩
  holyMinisterEvent := .validLicitFruitfulAdultBaptism
  unworthyMinisterEvent := .baptismWithVaingloryEvent
  obexUnfruitfulEvent := .validLicitUnfruitfulBaptism
  invalidFormEvent := .invalidNonTrinitarianBaptism
  vaingloriousMinisterAct := .baptismWithVainglory
  liturgicalCenter :=
    { eucharistAtCenter := true
      enumeratedCount := 7
      coversAllCategories := true }
  taxonomy := Ω₀.sevenSacramentsTaxonomy
  institutedByChrist := fun _ => true
  attestedBy := fun _ => true
  allSevenNewLaw := true
  discernment :=
    { guidedByHolySpirit := true
      parallelsScriptureCanon := true
      parallelsDoctrineFaith := true
      strictSevenIdentified := true
      distinguishesFromOtherRites := true
      inventsNewSacraments := false }
  analogousToScriptureCanonAndDogma := true
  faithfulStewardOfDispensation := true
  foundationFlags :=
    { earthlyMysteriesAnticipatePasch := true
      visibleActsPassIntoMysteries := true
      powersIssueFromRisenBody := true
      actionsOfHolySpiritInChurch := true
      masterworksOfNewCovenant := true }
  earthlyHidden := .hiddenLife
  earthlyPublic := .publicMinistry
  paschalCore := .paschalEvent
  ecclesialMystery := .sacramentalMystery
  anticipates := fun a b => (a = .hiddenLife ∨ a = .publicMinistry) ∧ b = .paschalEvent
  passesOverInto := fun a b => a = .paschalEvent ∧ b = .sacramentalMystery
  salvificPower := fun _ => True
  masterwork :=
    { trinity := Ω₀.trinity
      flowsFromLivingBodyOfChrist := true
      wroughtByHolySpirit := true
      activeInEcclesialBody := true
      newAndEverlastingCovenant := true
      lifeGivingPower := true }
  reciprocity :=
    { byTheChurch_instrumentOfChrist := true
      byTheChurch_throughSpiritMission := true
      forTheChurch_buildsUpCommunity := true
      forTheChurch_trinitarianCommunion := true
      eucharistExemplary := true }
  oneMysticalPersonWithHead := true
  hasBaptismalPriesthood := fun p => (Ω₀.personLedger p).isBaptized = true
  hasOrdainedPriesthood := fun p =>
    p.stage = .ordainedMinisterInGrace ∨ p.stage = .unworthyOrdainedMinister
  baptismalEnabledBy := fun s => s == .baptism || s == .confirmation
  ordainedEnabledBy := fun s => s == .holyOrders
  enabledByBaptismAndConfirmation := fun p _ => (Ω₀.personLedger p).isBaptized = true
  ordainedNourishesWithWordAndGrace := fun p _ =>
    p.stage = .ordainedMinisterInGrace ∨ p.stage = .unworthyOrdainedMinister
  ministerialBond :=
    { servesBaptismalPriesthood := true
      apostolicSuccessionLine := true
      receivesSpiritOfJesus := true
      actsInNameAndPersonOfChrist := true
      linksLiturgyToApostlesAndChrist := true
      replacesBaptismalPriesthood := false }
  guaranteesChristHimselfActs := true
  characterOf := mkCanonicalCharacterState
  characterEffects := mkCanonicalCharacterSealEffects
  evangelization :=
    { preachingWordRequired := true
      faithAssentPrepares := true
      baptismalMissionInsideEvangelization := true
      wordNourishesSacramentalMinistry := true }
  purpose :=
    { sanctifiesHumanity := true
      buildsUpBodyOfChrist := true
      rendersWorshipToGod := true
      instructsAsSign := true
      presupposesFaith := true
      nourishesFaith := true
      strengthensFaith := true
      expressesFaith := true }
  apostolicDeposit := .apostolicRuleOfFaith
  liturgicalConfession := .apostolicRuleOfFaith
  churchFaithPrecedesIndividualFaith := true
  liturgyConstitutiveOfTradition := true
  mayModifyRiteArbitrarily := fun _ _ => false
  modificationFollowsObedienceAndReverence := fun a r =>
    a == .supremeEcclesialAuthority && r == .lawfullyAdaptedRite
  ecumenical :=
    { expressesCommunionOfFaith := true
      developsCommunionOfFaith := true
      lexOrandiEssentialForDialogue := true
      orderedToChristianUnity := true }
  efficacy :=
    { confersSignifiedGrace := true
      christHimselfAtWork := true
      fatherAlwaysHearsChurchPrayer := true
      epiclesisInvokesSpiritPower := true
      spiritTransformsIntoDivineLife := true }
  exOpereOperato :=
    { byChristsOnceForAllWork := true
      notByHumanRighteousness := true
      dependsOnChurchIntention := true
      independentOfMinisterHoliness := true
      fruitsDependOnRecipientDisposition := true }
  hasSanctifyingGrace := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  isBeliever := fun p =>
    (Ω₀.personLedger p).isBaptized = true ∨ (Ω₀.personLedger p).isCatechumen = true
  necessaryForSalvation := fun p =>
    (Ω₀.personLedger p).isBaptized = true ∨ (Ω₀.personLedger p).isCatechumen = true
  properGracePerSacrament := fun _ p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  graceProfileOf := mkCanonicalGraceProfile
  extraordinaryWitness :=
    { mode := .implicitDesire
      isSacrament := false
      confersFruitsOfBaptism := true
      imprintsCharacter := false
      divineFreedomNotBound := true }
  celebratedUntilParousia := true
  drawnBySpiritMaranaTha := true
  guaranteeAndForetasteOfEternalLife := true
  sharesNowInEverlastingLife := true
  commemoratesPassion := .commemorativePastPassion
  demonstratesGrace := .demonstrativePresentGrace
  prefiguresFutureGlory := .prefigurativeFutureGlory
  signHasTemporalAspect := fun _ => true
  visibleRitesMakePresentProperGraces :=
    (Ω₀.toSacramentalConfig .validLicitFruitfulAdultBaptism).isFruitful = true
  spiritPreparesByWordInDisposedHearts :=
    Ω₀.liturgicalEconomy.trinitarian.spiritEpiclesis = true
  personalFruitLifeForGodInChrist :=
    (Ω₀.personLedger ⟨.adultConvert, .baptizedInGrace⟩).hasSanctifyingGrace = true
  personLivesForGodInChrist := fun p => (Ω₀.personLedger p).hasSanctifyingGrace = true
  ecclesialFruitIncreaseInCharity :=
    Ω₀.ecclesial.includesSinnersWhileRemainingHoly = true
  ecclesialFruitMissionOfWitness :=
    Ω₀.liturgicalEconomy.axes.celebratedByWholeChrist = true

/--
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Definitional (`= rfl`) projection theorem binding all shared singletons, carriers, and
factorization maps of `canonicalPaschalMysteryModel` identically to `Ω₀`.
-/
theorem paschalMysteryModel_projects_omega0 :
    canonicalPaschalMysteryModel.trinity = Ω₀.trinity ∧
    canonicalPaschalMysteryModel.hypostaticUnion = Ω₀.hypostaticUnion ∧
    canonicalPaschalMysteryModel.ecclesial = Ω₀.ecclesial ∧
    canonicalPaschalMysteryModel.eschatology = Ω₀.eschatology ∧
    canonicalPaschalMysteryModel.liturgy = Ω₀.liturgicalEconomy.trinitarian ∧
    canonicalPaschalMysteryModel.liturgy.trinity = Ω₀.trinity ∧
    canonicalPaschalMysteryModel.masterwork.trinity = Ω₀.trinity ∧
    canonicalPaschalMysteryModel.taxonomy = Ω₀.sevenSacramentsTaxonomy ∧
    canonicalPaschalMysteryModel.Person = Ω₀.Person ∧
    canonicalPaschalMysteryModel.Act = Ω₀.Act ∧
    canonicalPaschalMysteryModel.SacramentEvent = Ω₀.SacramentEvent ∧
    canonicalPaschalMysteryModel.toKernelAct = Ω₀.toKernelAct ∧
    canonicalPaschalMysteryModel.toSacramentalConfig = Ω₀.toSacramentalConfig :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Instantiation of `Body`, Implicit Premises, & `InBrief` (`B35`) -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Verified proof that `canonicalPaschalMysteryModel` satisfies the locked canonical body
doctrine `CanonicalPaschalMysteryInSacramentsBody` (`CCC 1113..1130`).
-/
theorem canonicalPaschalMysteryBody :
    CanonicalPaschalMysteryInSacramentsBody canonicalPaschalMysteryModel where
  sharedOntologyCoherence := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩ <;> intro h <;> cases h
  institutionAndDiscernmentCoherence := by
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  paschalFoundationCoherence := by
    refine ⟨rfl, rfl, ?_, ⟨Or.inl rfl, rfl⟩, ⟨Or.inr rfl, rfl⟩, ⟨rfl, rfl⟩,
      trivial, trivial, trivial, trivial⟩
    intro h
    cases h
  ecclesialAndPriesthoodCoherence := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_,
      rfl, ?_, Or.inl rfl, Or.inr rfl, ?_⟩
    · intro p hp
      rcases hp with h | h <;> cases p <;> subst h <;> rfl
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
  characterCoherence := by
    constructor
    · intro s
      cases s <;> exact ⟨rfl, rfl⟩
    · intro s hs
      cases s <;> simp [SacramentKind.hasCharacter] at hs ⊢ <;> rfl
  faithLexOrandiCoherence := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, rfl⟩
    intro a r hmod
    simp only [canonicalPaschalMysteryModel, Bool.and_eq_true] at hmod
    cases a
    · cases hmod.1
    · cases hmod.1
    · rfl
  efficacyAndExOpereOperatoCoherence := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  salvationNecessityCoherence := by
    refine ⟨fun _ h => h, fun s => ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
  eschatologicalSignCoherence := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Concrete instantiation of the five isolated implicit bridge premises (`IP-1700` .. `IP-1704`)
over `canonicalPaschalMysteryModel`.
-/
theorem canonicalPaschalMysteryImplicitPremises :
    PaschalMysteryImplicitPremiseBundle
      canonicalPaschalMysteryModel.Person
      (canonicalPaschalMysteryModel.foundationFlags.visibleActsPassIntoMysteries = true)
      (canonicalPaschalMysteryModel.purpose.instructsAsSign = true)
      (canonicalPaschalMysteryModel.efficacy.confersSignifiedGrace = true)
      (∀ s : SacramentKind, (canonicalPaschalMysteryModel.graceProfileOf s).properToThisSacrament = true)
      canonicalPaschalMysteryModel.visibleRitesMakePresentProperGraces
      (canonicalPaschalMysteryModel.foundationFlags.actionsOfHolySpiritInChurch = true)
      (canonicalPaschalMysteryModel.evangelization.faithAssentPrepares = true)
      (canonicalPaschalMysteryModel.efficacy.spiritTransformsIntoDivineLife = true)
      canonicalPaschalMysteryModel.spiritPreparesByWordInDisposedHearts
      ((canonicalPaschalMysteryModel.graceProfileOf .baptism).filialAdoptionAndDivineParticipation = true)
      canonicalPaschalMysteryModel.hasSanctifyingGrace
      canonicalPaschalMysteryModel.personalFruitLifeForGodInChrist
      canonicalPaschalMysteryModel.personLivesForGodInChrist
      (canonicalPaschalMysteryModel.reciprocity.forTheChurch_buildsUpCommunity = true)
      (canonicalPaschalMysteryModel.purpose.buildsUpBodyOfChrist = true)
      canonicalPaschalMysteryModel.ecclesialFruitIncreaseInCharity
      (canonicalPaschalMysteryModel.evangelization.baptismalMissionInsideEvangelization = true)
      canonicalPaschalMysteryModel.ecclesialFruitMissionOfWitness where
  ip1700 := { visibleSignEconomyMakesPresentProperGrace := fun _ _ _ _ => rfl }
  ip1701 := { spiritPreparesPriorToReception := fun _ _ _ => rfl }
  ip1702 :=
    { adoptionGroundsPersonalLifeForGod := fun _ => rfl
      graceYieldsPersonalLifeForGod := fun _ h => h }
  ip1703 := { communionAndBodyBuildingIncreaseCharity := fun _ _ => rfl }
  ip1704 := { evangelizationCommunionGroundsWitness := fun _ _ => rfl }

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Instantiation of `PaschalMysteryInBriefPredicates` (`B35`: `CCC 1131..1134`) derived from
`canonicalPaschalMysteryBody` and `canonicalPaschalMysteryImplicitPremises`.
-/
theorem canonicalPaschalMysteryInBrief :
    PaschalMysteryInBriefPredicates canonicalPaschalMysteryModel :=
  body_entails_paschalMystery_inBrief
    canonicalPaschalMysteryBody
    canonicalPaschalMysteryImplicitPremises

/-! ## Section 4: Strict Non-Vacuous Witness Theorems (`WIT-1700` .. `WIT-1703`) -/

/--
@non_trivial_witness id=WIT-1700 register=R2_SACRAMENTAL
Proves multi-element separation across the cluster carrier (`paschalElementA ≠ paschalElementB`),
Christological phases (`earthlyPublic ≠ ecclesialMystery`), four well-formed `Ω₀.Person`
witnesses, baptismal vs. ordained priesthood, and `hasSanctifyingGrace` (reading
`Ω₀.personLedger.hasSanctifyingGrace`, distinct from `isBaptized`).
-/
theorem witness_paschal_distinct_carriers_persons_and_phases :
    canonicalPaschalMysteryModel.paschalElementA ≠
      canonicalPaschalMysteryModel.paschalElementB ∧
    canonicalPaschalMysteryModel.earthlyPublic ≠
      canonicalPaschalMysteryModel.ecclesialMystery ∧
    canonicalPaschalMysteryModel.witnessLay ≠
      canonicalPaschalMysteryModel.witnessOrdained ∧
    canonicalPaschalMysteryModel.witnessOrdained ≠
      canonicalPaschalMysteryModel.witnessUnworthyOrdained ∧
    canonicalPaschalMysteryModel.witnessLay ≠
      canonicalPaschalMysteryModel.witnessUnbaptized ∧
    canonicalPaschalMysteryModel.witnessLay.isWellFormed = true ∧
    canonicalPaschalMysteryModel.witnessOrdained.isWellFormed = true ∧
    canonicalPaschalMysteryModel.witnessUnworthyOrdained.isWellFormed = true ∧
    canonicalPaschalMysteryModel.witnessUnbaptized.isWellFormed = true ∧
    canonicalPaschalMysteryModel.hasBaptismalPriesthood canonicalPaschalMysteryModel.witnessLay ∧
    ¬ canonicalPaschalMysteryModel.hasOrdainedPriesthood canonicalPaschalMysteryModel.witnessLay ∧
    canonicalPaschalMysteryModel.hasOrdainedPriesthood canonicalPaschalMysteryModel.witnessOrdained ∧
    canonicalPaschalMysteryModel.hasSanctifyingGrace canonicalPaschalMysteryModel.witnessOrdained ∧
    ¬ canonicalPaschalMysteryModel.hasSanctifyingGrace
        canonicalPaschalMysteryModel.witnessUnworthyOrdained ∧
    ¬ canonicalPaschalMysteryModel.hasSanctifyingGrace
        canonicalPaschalMysteryModel.witnessUnbaptized ∧
    canonicalPaschalMysteryModel.personLivesForGodInChrist
      canonicalPaschalMysteryModel.witnessOrdained ∧
    ¬ canonicalPaschalMysteryModel.personLivesForGodInChrist
        canonicalPaschalMysteryModel.witnessUnworthyOrdained := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl, rfl, ?_, ?_, rfl, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; rcases h with h | h <;> cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
@non_trivial_witness id=WIT-1701 register=R2_SACRAMENTAL
Proves pairwise separation across the four sacramental event witnesses on `Ω₀` and
exhibits the anti-Donatist / anti-automatism split on `canonicalPaschalMysteryModel`:
vainglorious baptism is personally evil yet ecclesially valid and fruitful, recipient
*obex* yields valid-yet-unfruitful reception, and non-Trinitarian form is invalid.
-/
theorem witness_paschal_ex_opere_operato_vainglory_split :
    canonicalPaschalMysteryModel.holyMinisterEvent ≠
      canonicalPaschalMysteryModel.unworthyMinisterEvent ∧
    canonicalPaschalMysteryModel.holyMinisterEvent ≠
      canonicalPaschalMysteryModel.obexUnfruitfulEvent ∧
    canonicalPaschalMysteryModel.holyMinisterEvent ≠
      canonicalPaschalMysteryModel.invalidFormEvent ∧
    (Ω₀.toKernelAct canonicalPaschalMysteryModel.vaingloriousMinisterAct).evaluateObjective =
      .morallyEvil ∧
    (Ω₀.toKernelAct canonicalPaschalMysteryModel.vaingloriousMinisterAct).intention.voluntary.satisfiesChurchIntention =
      true ∧
    (Ω₀.toSacramentalConfig canonicalPaschalMysteryModel.unworthyMinisterEvent).minister.isInStateOfGrace =
      false ∧
    (Ω₀.toSacramentalConfig canonicalPaschalMysteryModel.unworthyMinisterEvent).isValid = true ∧
    (Ω₀.toSacramentalConfig canonicalPaschalMysteryModel.unworthyMinisterEvent).isFruitful = true ∧
    (Ω₀.toSacramentalConfig canonicalPaschalMysteryModel.obexUnfruitfulEvent).isValid = true ∧
    (Ω₀.toSacramentalConfig canonicalPaschalMysteryModel.obexUnfruitfulEvent).isFruitful = false ∧
    (Ω₀.toSacramentalConfig canonicalPaschalMysteryModel.invalidFormEvent).isValid = false := by
  have hv := canonical_vainglorious_ministry_split canonicalPaschalMysteryBody
  have ho := canonical_obex_blocks_fruit_despite_validity canonicalPaschalMysteryBody
  refine ⟨?_, ?_, ?_, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, ho.1, ho.2.1, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/--
@non_trivial_witness id=WIT-1702 register=R2_SACRAMENTAL
Proves pairwise non-collapse of the Thomistic threefold temporal sign axes and exact
partition of the seven sacraments into character-imprinting (`.baptism`, `.confirmation`,
`.holyOrders`) vs. non-character (`.eucharist`, `.penance`, `.anointingOfSick`, `.matrimony`).
-/
theorem witness_paschal_threefold_sign_and_character_partition :
    canonicalPaschalMysteryModel.commemoratesPassion ≠
      canonicalPaschalMysteryModel.demonstratesGrace ∧
    canonicalPaschalMysteryModel.demonstratesGrace ≠
      canonicalPaschalMysteryModel.prefiguresFutureGlory ∧
    canonicalPaschalMysteryModel.commemoratesPassion ≠
      canonicalPaschalMysteryModel.prefiguresFutureGlory ∧
    (canonicalPaschalMysteryModel.characterOf .baptism).hasCharacter = true ∧
    (canonicalPaschalMysteryModel.characterOf .confirmation).hasCharacter = true ∧
    (canonicalPaschalMysteryModel.characterOf .holyOrders).hasCharacter = true ∧
    (canonicalPaschalMysteryModel.characterOf .eucharist).hasCharacter = false ∧
    (canonicalPaschalMysteryModel.characterOf .penance).hasCharacter = false ∧
    (canonicalPaschalMysteryModel.characterOf .anointingOfSick).hasCharacter = false ∧
    (canonicalPaschalMysteryModel.characterOf .matrimony).hasCharacter = false ∧
    (canonicalPaschalMysteryModel.characterEffects .eucharist).indeliblePermanent = false := by
  have hdist := canonical_threefold_sign_axes_distinct canonicalPaschalMysteryBody
  exact ⟨hdist.1, hdist.2.1, hdist.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@non_trivial_witness id=WIT-1703 register=R2_SACRAMENTAL
Proves identity-preserving grace-loss and reconciliation lifecycle on `.parishPriest` over
`Ω₀`: committing `.baptismWithVainglory` flips sanctifying grace from true to false while
preserving the `.parishPriest` identity, both indelible baptismal and Holy Orders characters,
and ordained priesthood; subsequent `.validPenanceAbsolution` restores sanctifying grace on
the identical person identity.
-/
theorem witness_paschal_ordained_vainglory_grace_flip_same_id :
    let p0 : CanonicalPerson := ⟨.parishPriest, .ordainedMinisterInGrace⟩
    let p1 : CanonicalPerson := Ω₀.stepAct p0 .baptismWithVainglory
    let p2 : CanonicalPerson := Ω₀.stepSacrament p1 .validPenanceAbsolution
    p0 ≠ p1 ∧
    p1 ≠ p2 ∧
    p0.id = p1.id ∧
    p1.id = p2.id ∧
    p0.id = .parishPriest ∧
    canonicalPaschalMysteryModel.hasSanctifyingGrace p0 ∧
    ¬ canonicalPaschalMysteryModel.hasSanctifyingGrace p1 ∧
    canonicalPaschalMysteryModel.hasSanctifyingGrace p2 ∧
    canonicalPaschalMysteryModel.hasOrdainedPriesthood p1 ∧
    canonicalPaschalMysteryModel.hasBaptismalPriesthood p1 ∧
    (Ω₀.personLedger p1).hasIndelibleBaptismalCharacter = true ∧
    (Ω₀.personLedger p1).hasIndelibleHolyOrdersCharacter = true := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, Or.inr rfl, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

end FormalCCC.Models.Pillar2.PaschalMysteryInSacraments
