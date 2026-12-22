import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Track A formalization of `P2_03_PaschalMysteryInSacraments` (`CCC 1113..1134`):
- Body paragraphs: `CCC 1113..1130` (18 paragraphs: `R1_ONTOLOGY` = `1115, 1116`;
  `R2_SACRAMENTAL` = `1113, 1114, 1117..1130`)
- *In Brief* block `B35`: `CCC 1131..1134` (4 `R2_SACRAMENTAL` paragraphs)

Design principles:
1. Reuse shared types and theorems from `FormalCCC.Kernel` (`SacramentKind`,
   `SacramentCategory`, `SacramentalConfig`, `SacramentalOutcome`, `evaluateSacrament`,
   `MinisterialIntention`, `MinisterialRole`, `TrinitarianLiturgy`, `SevenSacramentsTaxonomy`,
   `ExtraordinaryGraceWitness`) and anchor cluster bounds against `FormalCCC.Structure.InBriefMap`.
2. Capture every paragraph `1113..1134` substantively with valid `@provenance` tags matching
   `charLength` and `primaryRegister` in `FormalCCC.Structure.Pillar2`.
3. Enforce anti-smoothing rigor in *In Brief* `B35` entailment lemmas (`entails_1131`..`entails_1134`):
   unstated bridge assumptions between body paragraphs and summary clauses are exposed explicitly
   as theorem parameters rather than hidden inside the body doctrine structure.
4. Zero `sorry`, zero `admit`, zero custom `axiom`/`constant`/`opaque`, zero `native_decide`,
   and zero vacuous `True` theorems. All summaries are original prose.
-/

namespace FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & Structural Anchors (`CCC 1113..1134`) -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
Cluster descriptor for `P2_03_PaschalMysteryInSacraments` (`CCC 1113..1134`).
-/
def clusterRef_P2_03 : ClusterRef :=
  { clusterId := "P2_03_PaschalMysteryInSacraments"
    pillar := 2
    startId := 1113
    endId := 1134
    dominantRegister := .R2_SACRAMENTAL }

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
Validates that `clusterRef_P2_03` stays inside Pillar 2 canonical paragraph boundaries.
-/
theorem clusterRef_P2_03_valid : clusterRef_P2_03.isValid = true := rfl

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Validates structural integrity of In-Brief block `B35` (`1131..1134` summarizing `1113..1130`).
-/
theorem inBriefBlock_B35_valid : blockValid inBriefBlock_35 = true := rfl

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
Confirms the exact `B35` target paragraph identifiers in `InBriefMap`.
-/
theorem inBriefBlock_B35_ids :
    inBriefBlock_35.inBriefIds = [1131, 1132, 1133, 1134] := rfl

/-! ## Section 1: Domain Enumerations & Sub-Records (`CCC 1113..1130`) -/

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
Canonical list of the seven sacraments structuring liturgical life.
-/
def canonicalSevenSacraments : List SacramentKind :=
  [.baptism, .confirmation, .eucharist, .penance, .anointingOfSick, .holyOrders, .matrimony]

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
Exact cardinality of the Church's strict-sense sacramental roster.
-/
theorem canonicalSevenSacraments_length : canonicalSevenSacraments.length = 7 := rfl

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
Every constructor of `SacramentKind` appears in `canonicalSevenSacraments`.
-/
theorem mem_canonicalSevenSacraments (s : SacramentKind) :
    s ∈ canonicalSevenSacraments := by
  cases s <;> simp [canonicalSevenSacraments]

/--
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
Witness sources attesting dominical institution of the New Law sacraments.
-/
inductive InstitutionAttestation where
  | sacredScripture
  | apostolicTradition
  | patristicConsensus
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
Dual ecclesial orientation of the sacraments relative to the Church.
-/
inductive EcclesialSacramentDirection where
  | byTheChurch
  | forTheChurch
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
Two distinct participations in Christ's priesthood within the liturgical assembly.
-/
inductive PriesthoodParticipation where
  | baptismalCommon
  | ministerialOrdained
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
Categories of agents considered for sacramental rite modification.
-/
inductive RiteAgentKind where
  | individualMinister
  | localCommunity
  | supremeEcclesialAuthority
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Thomistic threefold temporal reference of each sacramental sign.
-/
inductive SignTemporalAspect where
  | commemorativePassion
  | demonstrativePresentGrace
  | prognosticFutureGlory
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
Ontological foundation linking Christ's earthly mysteries, his risen Body, and Spirit-wrought
sacramental powers inside the new covenant.
-/
structure PaschalMysteryFoundation where
  earthlyMysteriesAnticipatePasch : Bool
  visibleActsPassIntoMysteries : Bool
  powersIssueFromRisenBody : Bool
  actionsOfHolySpiritInChurch : Bool
  masterworksOfNewCovenant : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
Canonical predicate confirming both ontological pillars (`1115`, `1116`).
-/
def PaschalMysteryFoundation.isCanonical (f : PaschalMysteryFoundation) : Bool :=
  f.earthlyMysteriesAnticipatePasch &&
  f.visibleActsPassIntoMysteries &&
  f.powersIssueFromRisenBody &&
  f.actionsOfHolySpiritInChurch &&
  f.masterworksOfNewCovenant

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
Institution and historical ecclesial discernment of the seven strict-sense sacraments.
-/
structure InstitutionAndDiscernment where
  liturgyCentersOnEucharistAndSeven : Bool
  taxonomy : SevenSacramentsTaxonomy
  institutedByChrist : SacramentKind → Bool
  attestedBy : InstitutionAttestation → Bool
  churchDiscernsGraduallyBySpirit : Bool
  analogousToScriptureCanonAndDogma : Bool
  faithfulStewardOfDispensation : Bool
  strictSacramentCount : Nat

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
Canonical predicate verifying Christ's institution and the Church's discernment of seven rites.
-/
def InstitutionAndDiscernment.isCanonical (i : InstitutionAndDiscernment) : Bool :=
  i.liturgyCentersOnEucharistAndSeven &&
  i.taxonomy.isCanonical &&
  canonicalSevenSacraments.all i.institutedByChrist &&
  i.attestedBy .sacredScripture &&
  i.attestedBy .apostolicTradition &&
  i.attestedBy .patristicConsensus &&
  i.churchDiscernsGraduallyBySpirit &&
  i.analogousToScriptureCanonAndDogma &&
  i.faithfulStewardOfDispensation &&
  (i.strictSacramentCount == 7)

/--
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
Ecclesial agency and organic distinction between common baptismal priesthood and ordained service.
-/
structure EcclesialPriesthoodStructure (Person : Type) where
  churchIsSacramentOfChristBySpirit : Bool
  sacramentsMakeChurchByCommunion : Bool
  eucharistSupremeCommunionSign : Bool
  oneMysticalPersonWithHead : Bool
  hasBaptismalPriesthood : Person → Prop
  hasOrdainedPriesthood : Person → Prop
  enabledByBaptismAndConfirmation : ∀ p, hasBaptismalPriesthood p → Prop
  ordainedNourishesWithWordAndGrace : ∀ p, hasOrdainedPriesthood p → Prop
  ministerialServesBaptismal : Bool
  apostolicSuccessionTiesToChrist : Bool
  guaranteesChristHimselfActs : Bool
  actsInPersonaChristi : Bool
  ordainedImpliesBaptismal : ∀ p, hasOrdainedPriesthood p → hasBaptismalPriesthood p

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Properties of the indelible sacramental character ("seal") conferred by Baptism, Confirmation,
and Holy Orders alongside grace.
-/
structure CharacterSealEffects where
  sharesChristsPriesthood : Bool
  configuresToChristAndChurch : Bool
  wroughtByHolySpirit : Bool
  indeliblePermanent : Bool
  positiveGraceDisposition : Bool
  guaranteeOfDivineProtection : Bool
  vocationToWorshipAndService : Bool
  nonRepeatable : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Canonical check capturing all facets of the indelible sacramental character.
-/
def CharacterSealEffects.isCanonical (c : CharacterSealEffects) : Bool :=
  c.sharesChristsPriesthood &&
  c.configuresToChristAndChurch &&
  c.wroughtByHolySpirit &&
  c.indeliblePermanent &&
  c.positiveGraceDisposition &&
  c.guaranteeOfDivineProtection &&
  c.vocationToWorshipAndService &&
  c.nonRepeatable

/--
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
@provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
Faith-preparation, *lex orandi* / *lex credendi*, liturgical rite custody, and ecumenical role.
-/
structure FaithAndLexOrandi (Rite : Type) where
  missionToBaptizeInsideEvangelization : Bool
  wordAndFaithPrepareSacraments : Bool
  preachingRequiredForSacramentalMinistry : Bool
  purposeSanctifiesBuildsBodyWorshipsGod : Bool
  signsInstructByWordsAndObjects : Bool
  presupposesNourishesStrengthensExpressesFaith : Bool
  churchFaithPrecedesIndividualFaith : Bool
  lexOrandiEqualsLexCredendi : Bool
  liturgyConstitutiveOfLivingTradition : Bool
  essentialCriterionForEcumenicalDialogue : Bool
  mayModifyRiteArbitrarily : RiteAgentKind → Rite → Bool
  modificationFollowsObedienceAndReverence : RiteAgentKind → Rite → Bool
  noArbitraryModification : ∀ a r, mayModifyRiteArbitrarily a r = false
  onlySupremeAuthorityMayAdapt :
    ∀ a r, modificationFollowsObedienceAndReverence a r = true →
      a = .supremeEcclesialAuthority

/--
@provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Objective efficacy (*ex opere operato*), necessity for salvation, and eschatological signhood.
-/
structure EfficacySalvationEschatology (Person : Type) where
  confersSignifiedGraceWhenWorthy : Bool
  christHimselfActsInSacraments : Bool
  fatherAlwaysHearsChurchEpiclesis : Bool
  spiritTransformsIntoDivineLife : Bool
  exOpereOperatoByChristsWork : Bool
  notWroughtByHumanRighteousness : Bool
  fruitsDependOnRecipientDisposition : Bool
  isBeliever : Person → Prop
  necessaryForSalvation : Person → Prop
  ordinaryNecessityForBelievers : ∀ p, isBeliever p → necessaryForSalvation p
  properGracePerSacrament : SacramentKind → Person → Prop
  healsAndConformsToSon : Bool
  adoptionMakesPartakerOfDivineNature : Bool
  celebratedUntilParousia : Bool
  guaranteeAndForetasteOfEternalLife : Bool
  signHasTemporalAspect : SignTemporalAspect → Bool
  allThreeTemporalAspects : ∀ t, signHasTemporalAspect t = true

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
Top-level doctrinal structure packaging body paragraphs `CCC 1113..1130` over abstract
carriers (`Person`, `Rite`), integrated with `Kernel.TrinitarianLiturgy` and
`Kernel.SacramentalConfig`.
-/
structure PaschalSacramentsSystem where
  Person : Type
  Rite : Type
  liturgy : TrinitarianLiturgy
  foundation : PaschalMysteryFoundation
  institution : InstitutionAndDiscernment
  ecclesial : EcclesialPriesthoodStructure Person
  characterEffects : SacramentKind → CharacterSealEffects
  faithLex : FaithAndLexOrandi Rite
  efficacy : EfficacySalvationEschatology Person
  extraordinaryWitness : ExtraordinaryGraceWitness
  liturgyCanonical : liturgy.isCanonical = true
  foundationCanonical : foundation.isCanonical = true
  institutionCanonical : institution.isCanonical = true
  characterCanonical : ∀ s, s.hasCharacter = true → (characterEffects s).isCanonical = true
  extraordinaryCanonical : extraordinaryWitness.isCanonical = true
  ecclesialCommunionHolds :
    ecclesial.churchIsSacramentOfChristBySpirit = true ∧
    ecclesial.sacramentsMakeChurchByCommunion = true ∧
    ecclesial.eucharistSupremeCommunionSign = true ∧
    ecclesial.oneMysticalPersonWithHead = true ∧
    ecclesial.ministerialServesBaptismal = true ∧
    ecclesial.apostolicSuccessionTiesToChrist = true ∧
    ecclesial.guaranteesChristHimselfActs = true ∧
    ecclesial.actsInPersonaChristi = true
  faithLexHolds :
    faithLex.missionToBaptizeInsideEvangelization = true ∧
    faithLex.wordAndFaithPrepareSacraments = true ∧
    faithLex.preachingRequiredForSacramentalMinistry = true ∧
    faithLex.purposeSanctifiesBuildsBodyWorshipsGod = true ∧
    faithLex.signsInstructByWordsAndObjects = true ∧
    faithLex.presupposesNourishesStrengthensExpressesFaith = true ∧
    faithLex.churchFaithPrecedesIndividualFaith = true ∧
    faithLex.lexOrandiEqualsLexCredendi = true ∧
    faithLex.liturgyConstitutiveOfLivingTradition = true ∧
    faithLex.essentialCriterionForEcumenicalDialogue = true
  efficacyHolds :
    efficacy.confersSignifiedGraceWhenWorthy = true ∧
    efficacy.christHimselfActsInSacraments = true ∧
    efficacy.fatherAlwaysHearsChurchEpiclesis = true ∧
    efficacy.spiritTransformsIntoDivineLife = true ∧
    efficacy.exOpereOperatoByChristsWork = true ∧
    efficacy.notWroughtByHumanRighteousness = true ∧
    efficacy.fruitsDependOnRecipientDisposition = true ∧
    efficacy.healsAndConformsToSon = true ∧
    efficacy.adoptionMakesPartakerOfDivineNature = true ∧
    efficacy.celebratedUntilParousia = true ∧
    efficacy.guaranteeAndForetasteOfEternalLife = true

/-! ## Section 2: Substantive Doctrinal Theorems (`CCC 1113..1130`) -/

/--
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Anti-Donatist *ex opere operato* invariance: toggling the minister's personal state of grace
leaves both sacramental validity and character imprinting completely unchanged.
-/
theorem ex_opere_operato_minister_holiness_invariance
    (cfg : SacramentalConfig) (g : Bool) :
    let cfg' := { cfg with minister := { cfg.minister with isInStateOfGrace := g } }
    cfg'.isValid = cfg.isValid ∧
    (evaluateSacrament cfg').character = (evaluateSacrament cfg).character := by
  have hv := valid_independent_of_minister_holiness cfg g
  refine ⟨hv, ?_⟩
  simp only [evaluateSacrament, hv]

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
A valid character-imprinting sacrament confers its indelible, non-repeatable seal even when
the recipient lacks the openness/freedom from obstacle required for fruitfulness.
-/
theorem valid_character_independent_of_fruitfulness
    (cfg : SacramentalConfig)
    (hval : cfg.isValid = true)
    (hch : cfg.sacrament.hasCharacter = true)
    (hobex : cfg.recipient.freeOfMoralObstacle = false) :
    (evaluateSacrament cfg).isValid = true ∧
    (evaluateSacrament cfg).isFruitful = false ∧
    (evaluateSacrament cfg).character.imprintsCharacter = true ∧
    (evaluateSacrament cfg).character.indelible = true ∧
    (evaluateSacrament cfg).character.nonRepeatable = true := by
  simp [evaluateSacrament, SacramentalConfig.isFruitful, hval, hch, hobex]

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Exact classification of the three character-imprinting sacraments and their non-repeatability.
-/
theorem character_sacraments_exact_iff (s : SacramentKind) :
    (s.hasCharacter = true ↔ s = .baptism ∨ s = .confirmation ∨ s = .holyOrders) ∧
    (s.hasCharacter = true → s.isRepeatable = false) :=
  character_imprinting_subset s

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Splits the seven sacraments into strictly three non-repeatable character rites and four
repeatable rites without character.
-/
theorem three_non_repeatable_four_repeatable :
    (canonicalSevenSacraments.filter (fun s => !s.isRepeatable)) =
      [.baptism, .confirmation, .holyOrders] ∧
    (canonicalSevenSacraments.filter SacramentKind.isRepeatable) =
      [.eucharist, .penance, .anointingOfSick, .matrimony] := by
  decide

/--
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
Every character-imprinting sacrament in `PaschalSacramentsSystem` carries all canonical
seal properties (priesthood participation, indelibility, divine protection, worship vocation,
and non-repeatability).
-/
theorem system_character_seal_complete (M : PaschalSacramentsSystem)
    {s : SacramentKind} (hch : s.hasCharacter = true) :
    (M.characterEffects s).sharesChristsPriesthood = true ∧
    (M.characterEffects s).indeliblePermanent = true ∧
    (M.characterEffects s).guaranteeOfDivineProtection = true ∧
    (M.characterEffects s).vocationToWorshipAndService = true ∧
    (M.characterEffects s).nonRepeatable = true := by
  have hc := M.characterCanonical s hch
  simp only [CharacterSealEffects.isCanonical, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

/--
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
Every one of the seven sacraments is affirmed as instituted by Christ with all three
historical attestations and stewarded by the discerning Church.
-/
theorem all_seven_instituted_and_discerned (M : PaschalSacramentsSystem) (s : SacramentKind) :
    M.institution.institutedByChrist s = true ∧
    M.institution.attestedBy .sacredScripture = true ∧
    M.institution.attestedBy .apostolicTradition = true ∧
    M.institution.attestedBy .patristicConsensus = true ∧
    M.institution.strictSacramentCount = 7 := by
  have hi := M.institutionCanonical
  simp only [InstitutionAndDiscernment.isCanonical, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq] at hi
  refine ⟨hi.1.1.1.1.1.1.1.2 s (mem_canonicalSevenSacraments s), ?_, ?_, ?_, hi.2⟩
  · exact hi.1.1.1.1.1.1.2
  · exact hi.1.1.1.1.1.2
  · exact hi.1.1.1.1.2

/--
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
Both directions of the ecclesial relationship hold simultaneously: the sacraments are
celebrated by the Church and actively build up the Church through communion.
-/
theorem sacraments_by_and_for_church (M : PaschalSacramentsSystem)
    (d : EcclesialSacramentDirection) :
    match d with
    | .byTheChurch => M.ecclesial.churchIsSacramentOfChristBySpirit = true
    | .forTheChurch =>
        M.ecclesial.sacramentsMakeChurchByCommunion = true ∧
        M.ecclesial.eucharistSupremeCommunionSign = true := by
  cases d with
  | byTheChurch => exact M.ecclesialCommunionHolds.1
  | forTheChurch => exact ⟨M.ecclesialCommunionHolds.2.1, M.ecclesialCommunionHolds.2.2.1⟩

/--
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
Every ordained minister shares the baptismal priesthood, and ministerial service guarantees
apostolic continuity and Christ's personal agency in the sacraments.
-/
theorem ordained_grounds_christ_action_and_shares_baptismal
    (M : PaschalSacramentsSystem) (p : M.Person)
    (hord : M.ecclesial.hasOrdainedPriesthood p) :
    M.ecclesial.hasBaptismalPriesthood p ∧
    M.ecclesial.ministerialServesBaptismal = true ∧
    M.ecclesial.apostolicSuccessionTiesToChrist = true ∧
    M.ecclesial.guaranteesChristHimselfActs = true ∧
    M.ecclesial.actsInPersonaChristi = true :=
  ⟨M.ecclesial.ordainedImpliesBaptismal p hord,
    M.ecclesialCommunionHolds.2.2.2.2.1,
    M.ecclesialCommunionHolds.2.2.2.2.2.1,
    M.ecclesialCommunionHolds.2.2.2.2.2.2.1,
    M.ecclesialCommunionHolds.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL
Neither an individual minister, a local community, nor even supreme authority may modify a
sacramental rite arbitrarily; lawful adaptation belongs solely to supreme authority acting
in obedience of faith and reverence.
-/
theorem rite_modification_guardrails (M : PaschalSacramentsSystem)
    (a : RiteAgentKind) (r : M.Rite) :
    M.faithLex.mayModifyRiteArbitrarily a r = false ∧
    (M.faithLex.modificationFollowsObedienceAndReverence a r = true →
      a = .supremeEcclesialAuthority) :=
  ⟨M.faithLex.noArbitraryModification a r,
    M.faithLex.onlySupremeAuthorityMayAdapt a r⟩

/--
@provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL
*Lex orandi* binds faith-confession, Tradition, and Christian-unity dialogue together.
-/
theorem lex_orandi_tradition_and_ecumenism (M : PaschalSacramentsSystem) :
    M.faithLex.churchFaithPrecedesIndividualFaith = true ∧
    M.faithLex.lexOrandiEqualsLexCredendi = true ∧
    M.faithLex.liturgyConstitutiveOfLivingTradition = true ∧
    M.faithLex.essentialCriterionForEcumenicalDialogue = true :=
  ⟨M.faithLexHolds.2.2.2.2.2.2.1,
    M.faithLexHolds.2.2.2.2.2.2.2.1,
    M.faithLexHolds.2.2.2.2.2.2.2.2.1,
    M.faithLexHolds.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
For believers, the New Covenant sacraments are necessary for salvation, yet divine freedom
is not negated with respect to extraordinary non-sacramental grace channels (`CCC 1257..1260`).
-/
theorem salvation_necessity_compatible_with_extraordinary_grace
    (M : PaschalSacramentsSystem) (p : M.Person) (hbel : M.efficacy.isBeliever p) :
    M.efficacy.necessaryForSalvation p ∧
    M.extraordinaryWitness.isSacrament = false ∧
    M.extraordinaryWitness.confersFruitsOfBaptism = true ∧
    M.extraordinaryWitness.divineFreedomNotBound = true := by
  have he := M.extraordinaryCanonical
  simp only [ExtraordinaryGraceWitness.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at he
  exact ⟨M.efficacy.ordinaryNecessityForBelievers p hbel,
    he.1.1.1, he.1.1.2, he.2⟩

/--
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Every sacrament exhibits the complete Thomistic threefold temporal sign structure:
commemorative of the Passion, demonstrative of present grace, and prognostic of future glory.
-/
theorem eschatological_tripartite_sign (M : PaschalSacramentsSystem) :
    M.efficacy.signHasTemporalAspect .commemorativePassion = true ∧
    M.efficacy.signHasTemporalAspect .demonstrativePresentGrace = true ∧
    M.efficacy.signHasTemporalAspect .prognosticFutureGlory = true ∧
    M.efficacy.celebratedUntilParousia = true ∧
    M.efficacy.guaranteeAndForetasteOfEternalLife = true :=
  ⟨M.efficacy.allThreeTemporalAspects .commemorativePassion,
    M.efficacy.allThreeTemporalAspects .demonstrativePresentGrace,
    M.efficacy.allThreeTemporalAspects .prognosticFutureGlory,
    M.efficacyHolds.2.2.2.2.2.2.2.2.2.1,
    M.efficacyHolds.2.2.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY
@provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
Trinitarian coherence across the liturgical economy and the Paschal sacraments:
Father as source/epiclesis hearer, Christ acting directly in the rites, and Spirit
transforming recipients into divine life.
-/
theorem trinitarian_sacramental_agency (M : PaschalSacramentsSystem) :
    M.liturgy.fatherSourceAndGoal = true ∧
    M.efficacy.fatherAlwaysHearsChurchEpiclesis = true ∧
    M.liturgy.christPriestlyAction = true ∧
    M.efficacy.christHimselfActsInSacraments = true ∧
    M.foundation.actionsOfHolySpiritInChurch = true ∧
    M.efficacy.spiritTransformsIntoDivineLife = true := by
  have hl := M.liturgyCanonical
  simp only [TrinitarianLiturgy.isCanonical, Bool.and_eq_true] at hl
  have hf := M.foundationCanonical
  simp only [PaschalMysteryFoundation.isCanonical, Bool.and_eq_true] at hf
  exact ⟨hl.1.1.1.1.1.1,
    M.efficacyHolds.2.2.1,
    hl.1.1.1.1.1.2,
    M.efficacyHolds.2.1,
    hf.1.2,
    M.efficacyHolds.2.2.2.1⟩

/-! ## Section 3: *In Brief* Block `B35` Target Types & Entailment Proofs (`CCC 1131..1134`) -/

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
Structured target proposition for *In Brief* paragraph `CCC 1131`.
-/
structure InBrief_1131 (M : PaschalSacramentsSystem)
    (VisibleRitesMakePresentProperGraces : Prop) : Prop where
  efficaciousSignsOfGrace :
    M.efficacy.confersSignifiedGraceWhenWorthy = true ∧
    M.efficacy.exOpereOperatoByChristsWork = true
  institutedByChrist : ∀ s : SacramentKind, M.institution.institutedByChrist s = true
  entrustedToChurch :
    M.institution.faithfulStewardOfDispensation = true ∧
    M.ecclesial.churchIsSacramentOfChristBySpirit = true
  dispensesDivineLife :
    M.efficacy.spiritTransformsIntoDivineLife = true ∧
    M.efficacy.adoptionMakesPartakerOfDivineNature = true
  visibleRitesMakePresentProperGraces : VisibleRitesMakePresentProperGraces
  bearsFruitWithRequiredDispositions : M.efficacy.fruitsDependOnRecipientDisposition = true

/--
@provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL
@provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY
@provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1131`.
Exposes one explicit bridge parameter (`bridge_1131_signsAreVisibleRites`) mapping body
sign-economy (`1115` visible-to-mystery, `1123` words and objects) to the explicit phrase
"visible rites" in `1131`.
-/
theorem entails_1131 (M : PaschalSacramentsSystem)
    (VisibleRitesMakePresentProperGraces : Prop)
    (bridge_1131_signsAreVisibleRites :
      M.foundation.visibleActsPassIntoMysteries = true →
      M.faithLex.signsInstructByWordsAndObjects = true →
      M.efficacy.confersSignifiedGraceWhenWorthy = true →
      VisibleRitesMakePresentProperGraces) :
    InBrief_1131 M VisibleRitesMakePresentProperGraces := by
  have hi := M.institutionCanonical
  simp only [InstitutionAndDiscernment.isCanonical, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq] at hi
  have hf := M.foundationCanonical
  simp only [PaschalMysteryFoundation.isCanonical, Bool.and_eq_true] at hf
  refine
    { efficaciousSignsOfGrace := ⟨M.efficacyHolds.1, M.efficacyHolds.2.2.2.2.1⟩
      institutedByChrist := fun s => hi.1.1.1.1.1.1.1.2 s (mem_canonicalSevenSacraments s)
      entrustedToChurch := ⟨hi.1.2, M.ecclesialCommunionHolds.1⟩
      dispensesDivineLife :=
        ⟨M.efficacyHolds.2.2.2.1, M.efficacyHolds.2.2.2.2.2.2.2.2.1⟩
      visibleRitesMakePresentProperGraces :=
        bridge_1131_signsAreVisibleRites hf.1.1.1.2 M.faithLexHolds.2.2.2.2.1 M.efficacyHolds.1
      bearsFruitWithRequiredDispositions := M.efficacyHolds.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
Structured target proposition for *In Brief* paragraph `CCC 1132`.
-/
structure InBrief_1132 (M : PaschalSacramentsSystem) : Prop where
  churchIsPriestlyCommunity : M.ecclesial.oneMysticalPersonWithHead = true
  ministerialServesCommon : M.ecclesial.ministerialServesBaptismal = true
  structuredByBaptismalAndOrdained :
    ∀ p, M.ecclesial.hasOrdainedPriesthood p → M.ecclesial.hasBaptismalPriesthood p

/--
@provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
Direct body-to-*In Brief* entailment for `CCC 1132` (no extra bridge premise required).
-/
theorem entails_1132 (M : PaschalSacramentsSystem) : InBrief_1132 M :=
  { churchIsPriestlyCommunity := M.ecclesialCommunionHolds.2.2.2.1
    ministerialServesCommon := M.ecclesialCommunionHolds.2.2.2.2.1
    structuredByBaptismalAndOrdained := M.ecclesial.ordainedImpliesBaptismal }

/--
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
Structured target proposition for *In Brief* paragraph `CCC 1133`.
-/
structure InBrief_1133 (M : PaschalSacramentsSystem)
    (SpiritPreparesByWordAndFaith : Prop) : Prop where
  spiritPreparesByWordAndFaithInDisposedHearts : SpiritPreparesByWordAndFaith
  sacramentsStrengthenAndExpressFaith :
    M.faithLex.presupposesNourishesStrengthensExpressesFaith = true

/--
@provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1133`.
Anti-smoothing gap explicitly exposed: `1122` assigns preparation to the Word and faith-assent,
while `1116, 1127, 1129` emphasize Spirit agency in sacraments, without explicitly stating that
the Holy Spirit prepares well-disposed hearts through the Word prior to reception.
-/
theorem entails_1133 (M : PaschalSacramentsSystem)
    (SpiritPreparesByWordAndFaith : Prop)
    (bridge_1133_spiritPreparesViaWordInDisposedHearts :
      M.foundation.actionsOfHolySpiritInChurch = true →
      M.faithLex.wordAndFaithPrepareSacraments = true →
      SpiritPreparesByWordAndFaith) :
    InBrief_1133 M SpiritPreparesByWordAndFaith := by
  have hf := M.foundationCanonical
  simp only [PaschalMysteryFoundation.isCanonical, Bool.and_eq_true] at hf
  exact
    { spiritPreparesByWordAndFaithInDisposedHearts :=
        bridge_1133_spiritPreparesViaWordInDisposedHearts hf.1.2 M.faithLexHolds.2.1
      sacramentsStrengthenAndExpressFaith := M.faithLexHolds.2.2.2.2.2.1 }

/--
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
Structured target proposition for *In Brief* paragraph `CCC 1134`.
-/
structure InBrief_1134
    (PersonalLifeForGod EcclesialCharityIncrease EcclesialMissionOfWitness : Prop) : Prop where
  personalFruitLifeForGodInChrist : PersonalLifeForGod
  ecclesialFruitIncreaseInCharity : EcclesialCharityIncrease
  ecclesialFruitMissionOfWitness : EcclesialMissionOfWitness

/--
@provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL
@provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL
@provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL
@provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
Body-to-*In Brief* entailment for `CCC 1134`.
Anti-smoothing gaps explicitly exposed: `1118`, `1122`, `1123`, and `1129` speak of union
with Christ, communion with the God of love, building up the Body, and evangelizing mission,
without explicitly naming "increase in charity" and "mission of witness" as a paired personal
and ecclesial sacramental fruit.
-/
theorem entails_1134 (M : PaschalSacramentsSystem)
    (PersonalLifeForGod : Prop)
    (EcclesialCharityIncrease : Prop)
    (EcclesialMissionOfWitness : Prop)
    (bridge_1134_unionIsLifeForGod :
      M.efficacy.adoptionMakesPartakerOfDivineNature = true → PersonalLifeForGod)
    (bridge_1134_communionYieldsCharity :
      M.ecclesial.sacramentsMakeChurchByCommunion = true →
      M.faithLex.purposeSanctifiesBuildsBodyWorshipsGod = true →
      EcclesialCharityIncrease)
    (bridge_1134_missionYieldsWitness :
      M.faithLex.missionToBaptizeInsideEvangelization = true →
      EcclesialMissionOfWitness) :
    InBrief_1134 PersonalLifeForGod EcclesialCharityIncrease EcclesialMissionOfWitness :=
  { personalFruitLifeForGodInChrist :=
      bridge_1134_unionIsLifeForGod M.efficacyHolds.2.2.2.2.2.2.2.2.1
    ecclesialFruitIncreaseInCharity :=
      bridge_1134_communionYieldsCharity M.ecclesialCommunionHolds.2.1 M.faithLexHolds.2.2.2.1
    ecclesialFruitMissionOfWitness :=
      bridge_1134_missionYieldsWitness M.faithLexHolds.1 }

/-! ## Section 4: Non-Degenerate Sanity Witness (`|D| > 1`) -/

/--
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
Distinct sample persons illustrating baptized laity, worthy ordained minister, unworthy
ordained minister (still valid *ex opere operato*), and unbaptized seeker.
-/
inductive SamplePerson where
  | baptizedLayFaithful
  | ordainedMinisterInGrace
  | ordainedMinisterInMortalSin
  | unbaptizedSeeker
  deriving DecidableEq, Repr, BEq

private def sampleTrinityWitness : TrinitarianOntology where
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
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  generates := fun a b => a = .father ∧ b = .son
  spirates := fun a b c => a = .father ∧ b = .son ∧ c = .holySpirit
  fatherGeneratesSon := ⟨rfl, rfl⟩
  generatesOnlyFatherToSon := fun _ _ h => h
  onePrincipleSpiration := ⟨rfl, rfl, rfl⟩
  spiratesOnlyFatherSonToSpirit := fun _ _ _ h => h
  opposedByOrigin := fun h1 h2 => h1 ≠ h2
  everythingOneExceptOpposition := fun h1 h2 => by
    by_cases heq : h1 = h2
    · exact ⟨Or.inl heq, fun hne => absurd heq hne⟩
    · exact ⟨Or.inr heq, fun hne => hne⟩
  perichoresis := fun h1 h2 => h1.ousiaOf = h2.ousiaOf
  perichoresisTotal := canonicalHypostasis_same_ousia
  actsAdExtra := fun _ _ => True
  inseparableOperationAdExtra := fun _ _ _ => Iff.rfl
  personalPropriety := CanonicalDivineHypostasis.propriety
  proprietiesMatch := ⟨rfl, rfl, rfl⟩
  personalAppropriation := fun h _ => h.propriety
  appropriationByPropriety := fun _ _ => rfl

/--
@provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL
Constructive witness inhabiting `PaschalSacramentsSystem` with strictly distinct persons
and rites, establishing internal satisfiability of the Blind A formalization.
-/
def witnessPaschalSacramentsSystem : PaschalSacramentsSystem where
  Person := SamplePerson
  Rite := LiturgicalTraditionKind
  liturgy :=
    { trinity := sampleTrinityWitness
      fatherSourceAndGoal := true
      christPriestlyAction := true
      paschalMysteryMadePresent := true
      opusOperatumEfficacy := true
      spiritAnamnesis := true
      spiritEpiclesis := true
      synergyWithChurchFaith := true }
  foundation :=
    { earthlyMysteriesAnticipatePasch := true
      visibleActsPassIntoMysteries := true
      powersIssueFromRisenBody := true
      actionsOfHolySpiritInChurch := true
      masterworksOfNewCovenant := true }
  institution :=
    { liturgyCentersOnEucharistAndSeven := true
      taxonomy :=
        { allSevenInstitutedByChrist := true
          coversWholeChristianLifecycle := true
          eucharistIsCulminationOfInitiation := true
          characterCountIsThree := true }
      institutedByChrist := fun _ => true
      attestedBy := fun _ => true
      churchDiscernsGraduallyBySpirit := true
      analogousToScriptureCanonAndDogma := true
      faithfulStewardOfDispensation := true
      strictSacramentCount := 7 }
  ecclesial :=
    { churchIsSacramentOfChristBySpirit := true
      sacramentsMakeChurchByCommunion := true
      eucharistSupremeCommunionSign := true
      oneMysticalPersonWithHead := true
      hasBaptismalPriesthood := fun p => p ≠ .unbaptizedSeeker
      hasOrdainedPriesthood := fun p =>
        p = .ordainedMinisterInGrace ∨ p = .ordainedMinisterInMortalSin
      enabledByBaptismAndConfirmation := fun p _ => p ≠ .unbaptizedSeeker
      ordainedNourishesWithWordAndGrace := fun p _ =>
        p = .ordainedMinisterInGrace ∨ p = .ordainedMinisterInMortalSin
      ministerialServesBaptismal := true
      apostolicSuccessionTiesToChrist := true
      guaranteesChristHimselfActs := true
      actsInPersonaChristi := true
      ordainedImpliesBaptismal := fun p hord => by
        rcases hord with rfl | rfl <;> intro h <;> cases h }
  characterEffects := fun _ =>
    { sharesChristsPriesthood := true
      configuresToChristAndChurch := true
      wroughtByHolySpirit := true
      indeliblePermanent := true
      positiveGraceDisposition := true
      guaranteeOfDivineProtection := true
      vocationToWorshipAndService := true
      nonRepeatable := true }
  faithLex :=
    { missionToBaptizeInsideEvangelization := true
      wordAndFaithPrepareSacraments := true
      preachingRequiredForSacramentalMinistry := true
      purposeSanctifiesBuildsBodyWorshipsGod := true
      signsInstructByWordsAndObjects := true
      presupposesNourishesStrengthensExpressesFaith := true
      churchFaithPrecedesIndividualFaith := true
      lexOrandiEqualsLexCredendi := true
      liturgyConstitutiveOfLivingTradition := true
      essentialCriterionForEcumenicalDialogue := true
      mayModifyRiteArbitrarily := fun _ _ => false
      modificationFollowsObedienceAndReverence := fun a _ => a == .supremeEcclesialAuthority
      noArbitraryModification := fun _ _ => rfl
      onlySupremeAuthorityMayAdapt := fun a _ h => by
        cases a
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl }
  efficacy :=
    { confersSignifiedGraceWhenWorthy := true
      christHimselfActsInSacraments := true
      fatherAlwaysHearsChurchEpiclesis := true
      spiritTransformsIntoDivineLife := true
      exOpereOperatoByChristsWork := true
      notWroughtByHumanRighteousness := true
      fruitsDependOnRecipientDisposition := true
      isBeliever := fun p => p ≠ .unbaptizedSeeker
      necessaryForSalvation := fun p => p ≠ .unbaptizedSeeker
      ordinaryNecessityForBelievers := fun _ hp => hp
      properGracePerSacrament := fun _ p => p ≠ .unbaptizedSeeker
      healsAndConformsToSon := true
      adoptionMakesPartakerOfDivineNature := true
      celebratedUntilParousia := true
      guaranteeAndForetasteOfEternalLife := true
      signHasTemporalAspect := fun _ => true
      allThreeTemporalAspects := fun _ => rfl }
  extraordinaryWitness :=
    { mode := .implicitDesire
      isSacrament := false
      confersFruitsOfBaptism := true
      imprintsCharacter := false
      divineFreedomNotBound := true }
  liturgyCanonical := rfl
  foundationCanonical := rfl
  institutionCanonical := rfl
  characterCanonical := fun _ _ => rfl
  extraordinaryCanonical := rfl
  ecclesialCommunionHolds := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  faithLexHolds := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  efficacyHolds := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
@provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL
@provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL
@provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL
Non-degeneracy proof distinguishing common baptismal laity, ordained ministers, and
unbaptized seekers within `witnessPaschalSacramentsSystem`.
-/
theorem witnessPaschalSacramentsSystem_nondegenerate :
    ∃ lay ord unworthy seeker : witnessPaschalSacramentsSystem.Person,
      lay ≠ ord ∧ ord ≠ unworthy ∧ lay ≠ seeker ∧
      witnessPaschalSacramentsSystem.ecclesial.hasBaptismalPriesthood lay ∧
      ¬ witnessPaschalSacramentsSystem.ecclesial.hasOrdainedPriesthood lay ∧
      witnessPaschalSacramentsSystem.ecclesial.hasOrdainedPriesthood ord ∧
      witnessPaschalSacramentsSystem.ecclesial.hasOrdainedPriesthood unworthy ∧
      ¬ witnessPaschalSacramentsSystem.ecclesial.hasBaptismalPriesthood seeker := by
  refine ⟨.baptizedLayFaithful, .ordainedMinisterInGrace,
    .ordainedMinisterInMortalSin, .unbaptizedSeeker, ?_⟩
  refine ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
    (by intro h; cases h), ?_, Or.inl rfl, Or.inr rfl, ?_⟩
  · intro h; rcases h with h | h <;> cases h
  · intro h; exact h rfl

end FormalCCC.BlindA.Pillar2.PaschalMysteryInSacraments
