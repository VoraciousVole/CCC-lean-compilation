import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental

/-!
Additive Pillar 2 Sacramental & Liturgical Foundations (`FormalCCC.Kernel.SacramentsExt`):
1. Trinitarian liturgical economy, celebration axes, and rite diversity (`CCC 1077..1112, 1135..1209`).
2. Seven-sacrament taxonomy partitioning initiation, healing, and service (`CCC 1210..1212`).
3. Confirmation configuration: chrism, laying on of hands, minister, character (`CCC 1285..1321`).
4. Eucharistic presence: transubstantiation (substance vs. species/accidents), concomitance,
   *in persona Christi Capitis* consecration, sacrifice, and state-of-grace reception (`CCC 1322..1419`).
5. Penance configuration: penitent quasi-matter, mandatory canonical faculty with danger-of-death
   exception, and inviolable sacramental seal (`CCC 1420..1498`).
6. Anointing of the Sick configuration: oil of the sick, prayer, minister, effects (`CCC 1499..1532`).
7. Holy Orders degrees: episcopate, presbyterate, diaconate, bishop-only validity, character (`CCC 1533..1600`).
8. Matrimonial covenant: spouses as ministers, free consent, unity, indissolubility, fidelity,
   fecundity, and baptized-spouse sacramentality (`CCC 1601..1666`).
9. Sacramentals: ecclesially instituted prayer signs distinct from *ex opere operato* sacraments (`CCC 1667..1679`).

Strictly additive: zero edits to `Core`, `Ontology`, `Sacramental`, `Deontic`, `Pastoral`, or `CreedExt`.
-/

namespace FormalCCC.Kernel

/-!
### 1. Liturgical Economy, Celebration Axes, & Rite Diversity (`CCC 1077..1112, 1135..1209`)
@provenance ccc_id=1077 span=0..444 register=R1_ONTOLOGY
@provenance ccc_id=1083 span=0..773 register=R2_SACRAMENTAL
@provenance ccc_id=1084 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1088 span=0..795 register=R1_ONTOLOGY
@provenance ccc_id=1091 span=0..467 register=R1_ONTOLOGY
@provenance ccc_id=1092 span=0..414 register=R1_ONTOLOGY
@provenance ccc_id=1104 span=0..306 register=R1_ONTOLOGY
@provenance ccc_id=1105 span=0..281 register=R1_ONTOLOGY
@provenance ccc_id=1110 span=0..219 register=R1_ONTOLOGY
@provenance ccc_id=1111 span=0..402 register=R1_ONTOLOGY
@provenance ccc_id=1112 span=0..307 register=R1_ONTOLOGY
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1146 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1153 span=0..509 register=R4_PASTORAL
@provenance ccc_id=1163 span=0..724 register=R4_PASTORAL
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1190 span=0..182 register=R4_PASTORAL
@provenance ccc_id=1200 span=0..265 register=R2_SACRAMENTAL
@provenance ccc_id=1201 span=0..464 register=R2_SACRAMENTAL
@provenance ccc_id=1202 span=0..765 register=R4_PASTORAL
@provenance ccc_id=1203 span=0..553 register=R2_SACRAMENTAL
@provenance ccc_id=1204 span=0..565 register=R4_PASTORAL
@provenance ccc_id=1207 span=0..230 register=R4_PASTORAL
@provenance ccc_id=1208 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1209 span=0..267 register=R2_SACRAMENTAL
-/

/-- Trinitarian structure of Christian liturgy (`CCC 1077..1112`): Father as source and goal,
Christ's priestly action (*opus operatum*), and Holy Spirit anamnesis/epiclesis. -/
structure TrinitarianLiturgy where
  trinity : TrinitarianOntology
  fatherSourceAndGoal : Bool
  christPriestlyAction : Bool
  paschalMysteryMadePresent : Bool
  opusOperatumEfficacy : Bool
  spiritAnamnesis : Bool
  spiritEpiclesis : Bool
  synergyWithChurchFaith : Bool

/-- Canonical criteria for Trinitarian liturgical action (`CCC 1077..1112`). -/
def TrinitarianLiturgy.isCanonical (tl : TrinitarianLiturgy) : Bool :=
  tl.fatherSourceAndGoal &&
  tl.christPriestlyAction &&
  tl.paschalMysteryMadePresent &&
  tl.opusOperatumEfficacy &&
  tl.spiritAnamnesis &&
  tl.spiritEpiclesis &&
  tl.synergyWithChurchFaith

/-- The four celebration axes structuring liturgical practice (`CCC 1135..1199`). -/
structure LiturgicalCelebrationAxes where
  celebratedByWholeChrist : Bool
  usesSensibleSignsAndSymbols : Bool
  integratesWordAndSacrament : Bool
  orderedToSundayAndLiturgicalYear : Bool
  anchoredInSacredPlaceOfAssembly : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff all four liturgical celebration axes remain coherent (`CCC 1145..1190`). -/
def LiturgicalCelebrationAxes.isCanonical (a : LiturgicalCelebrationAxes) : Bool :=
  a.celebratedByWholeChrist &&
  a.usesSensibleSignsAndSymbols &&
  a.integratesWordAndSacrament &&
  a.orderedToSundayAndLiturgicalYear &&
  a.anchoredInSacredPlaceOfAssembly

/-- Major historical ecclesial liturgical tradition identifiers (`CCC 1202..1203`). -/
inductive LiturgicalTraditionKind where
  | romanLatin
  | byzantine
  | alexandrian
  | syriac
  | armenian
  | maronite
  | chaldean
  deriving DecidableEq, Repr, BEq

/-- Unity-in-diversity across legitimate liturgical rites (`CCC 1200..1209`). -/
structure LiturgicalRiteDiversity where
  Rite : Type
  primaryRite : Rite
  secondaryRite : Rite
  distinctRites : primaryRite ≠ secondaryRite
  sharesOneApostolicFaith : Rite → Prop
  preservesValidSacraments : Rite → Prop
  recognizedByApostolicAuthority : Rite → Prop
  primarySharesFaith : sharesOneApostolicFaith primaryRite
  secondarySharesFaith : sharesOneApostolicFaith secondaryRite
  primaryValidSacraments : preservesValidSacraments primaryRite
  secondaryValidSacraments : preservesValidSacraments secondaryRite
  adaptationSubordinateToTradition : Bool

/-- Full liturgical economy integrating Trinitarian action, celebration axes, and rite diversity. -/
structure LiturgicalEconomy where
  trinitarian : TrinitarianLiturgy
  axes : LiturgicalCelebrationAxes
  diversity : LiturgicalRiteDiversity

/-- Canonical integrity of the whole liturgical economy (`CCC 1077..1209`). -/
def LiturgicalEconomy.isCanonical (le : LiturgicalEconomy) : Bool :=
  le.trinitarian.isCanonical &&
  le.axes.isCanonical &&
  le.diversity.adaptationSubordinateToTradition

theorem liturgicalEconomy_trinitarian_and_diverse (le : LiturgicalEconomy)
    (hcan : le.isCanonical = true) :
    le.trinitarian.fatherSourceAndGoal = true ∧
    le.trinitarian.christPriestlyAction = true ∧
    le.trinitarian.spiritEpiclesis = true ∧
    le.diversity.primaryRite ≠ le.diversity.secondaryRite ∧
    le.diversity.sharesOneApostolicFaith le.diversity.primaryRite ∧
    le.diversity.sharesOneApostolicFaith le.diversity.secondaryRite := by
  simp only [LiturgicalEconomy.isCanonical, TrinitarianLiturgy.isCanonical,
    Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨htr, _⟩, _⟩
  rcases htr with ⟨⟨⟨⟨⟨⟨hf, hc⟩, _⟩, _⟩, _⟩, hepi⟩, _⟩
  exact ⟨hf, hc, hepi, le.diversity.distinctRites,
    le.diversity.primarySharesFaith, le.diversity.secondarySharesFaith⟩

/-!
### 2. Seven-Sacrament Taxonomy (`CCC 1210..1212`)
@provenance ccc_id=1210 span=0..467 register=R2_SACRAMENTAL
@provenance ccc_id=1211 span=0..556 register=R2_SACRAMENTAL
@provenance ccc_id=1212 span=0..603 register=R2_SACRAMENTAL
-/

/-- The three canonical groupings of the seven sacraments (`CCC 1211..1212`). -/
inductive SacramentCategory where
  | initiation
  | healing
  | serviceOfCommunion
  deriving DecidableEq, Repr, BEq

/-- Assign each sacrament to its canonical category (`CCC 1211..1212`). -/
def SacramentKind.category : SacramentKind → SacramentCategory
  | .baptism => .initiation
  | .confirmation => .initiation
  | .eucharist => .initiation
  | .penance => .healing
  | .anointingOfSick => .healing
  | .holyOrders => .serviceOfCommunion
  | .matrimony => .serviceOfCommunion

/-- True iff the sacrament may be validly received more than once (`CCC 1121, 1272`). -/
def SacramentKind.isRepeatable : SacramentKind → Bool
  | .baptism => false
  | .confirmation => false
  | .holyOrders => false
  | _ => true

/-- Structural summary of the seven-sacrament organism (`CCC 1210..1212`). -/
structure SevenSacramentsTaxonomy where
  allSevenInstitutedByChrist : Bool
  coversWholeChristianLifecycle : Bool
  eucharistIsCulminationOfInitiation : Bool
  characterCountIsThree : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check on the seven-sacrament taxonomy (`CCC 1210..1212`). -/
def SevenSacramentsTaxonomy.isCanonical (t : SevenSacramentsTaxonomy) : Bool :=
  t.allSevenInstitutedByChrist &&
  t.coversWholeChristianLifecycle &&
  t.eucharistIsCulminationOfInitiation &&
  t.characterCountIsThree

/-- Exact characterization of the three character-imprinting sacraments (`CCC 1121, 1272`). -/
theorem character_imprinting_subset (s : SacramentKind) :
    (s.hasCharacter = true ↔ s = .baptism ∨ s = .confirmation ∨ s = .holyOrders) ∧
    (s.hasCharacter = true → s.isRepeatable = false) := by
  cases s <;> decide

/-- Character-imprinting sacraments form a strict subset of the seven sacraments. -/
theorem character_imprinting_strict_subset :
    ∃ s : SacramentKind, s.hasCharacter = false ∧ s.isRepeatable = true :=
  ⟨.eucharist, rfl, rfl⟩

/-- Repeatable iff non-character-imprinting across all seven sacraments. -/
theorem repeatable_iff_no_character (s : SacramentKind) :
    s.isRepeatable = true ↔ s.hasCharacter = false := by
  cases s <;> decide

/-- Every sacrament belongs to exactly one of the three canonical categories (`CCC 1211`). -/
theorem sacrament_category_partition (s : SacramentKind) :
    s.category = .initiation ∨ s.category = .healing ∨ s.category = .serviceOfCommunion := by
  cases s <;> simp [SacramentKind.category]

/-!
### 3. Confirmation Configuration (`CCC 1285..1321`)
@provenance ccc_id=1285 span=0..564 register=R2_SACRAMENTAL
@provenance ccc_id=1293 span=0..477 register=R2_SACRAMENTAL
@provenance ccc_id=1294 span=0..557 register=R2_SACRAMENTAL
@provenance ccc_id=1299 span=0..672 register=R2_SACRAMENTAL
@provenance ccc_id=1300 span=0..667 register=R2_SACRAMENTAL
@provenance ccc_id=1302 span=0..185 register=R2_SACRAMENTAL
@provenance ccc_id=1303 span=0..903 register=R2_SACRAMENTAL
@provenance ccc_id=1304 span=0..301 register=R2_SACRAMENTAL
@provenance ccc_id=1305 span=0..213 register=R2_SACRAMENTAL
@provenance ccc_id=1312 span=0..584 register=R2_SACRAMENTAL
@provenance ccc_id=1313 span=0..648 register=R2_SACRAMENTAL
@provenance ccc_id=1314 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1316 span=0..343 register=R2_SACRAMENTAL
@provenance ccc_id=1317 span=0..173 register=R2_SACRAMENTAL
@provenance ccc_id=1320 span=0..410 register=R2_SACRAMENTAL
@provenance ccc_id=1321 span=0..276 register=R2_SACRAMENTAL
-/

/-- Input configuration for the Sacrament of Confirmation (`CCC 1285..1321`). -/
structure ConfirmationConfig where
  baseConfig : SacramentalConfig
  sacredChrismAnointing : Bool
  layingOnOfHands : Bool
  ministerIsBishopOrDelegatedPriest : Bool
  subjectAlreadyBaptized : Bool
  perfectsBaptismalGrace : Bool
  bestowsSevenfoldSpiritGifts : Bool
  imprintsIndelibleCharacter : Bool
  strengthensMissionaryWitness : Bool
  deriving DecidableEq, Repr, BEq

/-- Validity check for Confirmation (`CCC 1299..1300, 1312..1314`). -/
def ConfirmationConfig.isValid (c : ConfirmationConfig) : Bool :=
  (c.baseConfig.sacrament == .confirmation) &&
  c.baseConfig.isValid &&
  c.sacredChrismAnointing &&
  c.layingOnOfHands &&
  c.ministerIsBishopOrDelegatedPriest &&
  c.subjectAlreadyBaptized

/-- Fruitfulness check for Confirmation (`CCC 1302..1305, 1316..1317`). -/
def ConfirmationConfig.isFruitful (c : ConfirmationConfig) : Bool :=
  c.isValid &&
  c.baseConfig.isFruitful &&
  c.perfectsBaptismalGrace &&
  c.bestowsSevenfoldSpiritGifts &&
  c.strengthensMissionaryWitness

private theorem sacramentKind_beq_iff (a b : SacramentKind) :
    (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

private theorem ministerialRole_beq_iff (a b : MinisterialRole) :
    (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

theorem confirmation_minister_bishop_or_faculty_priest {c : ConfirmationConfig}
    (hval : c.isValid = true) :
    c.baseConfig.minister.role = .bishop ∨
    (c.baseConfig.minister.role = .priest ∧
      c.baseConfig.minister.hasCanonicalJurisdictionOrNecessity = true) := by
  simp only [ConfirmationConfig.isValid, SacramentalConfig.isValid,
    SacramentalConfig.ministerCapable, Bool.and_eq_true, sacramentKind_beq_iff] at hval
  rcases hval with ⟨⟨⟨⟨⟨hsac, ⟨⟨⟨⟨_, hmin⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩
  rw [hsac] at hmin
  simp only [Bool.or_eq_true, Bool.and_eq_true, ministerialRole_beq_iff] at hmin
  exact hmin

theorem confirmation_imprints_character {c : ConfirmationConfig}
    (hval : c.isValid = true) :
    (evaluateSacrament c.baseConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament c.baseConfig).character.indelible = true ∧
    (evaluateSacrament c.baseConfig).character.nonRepeatable = true := by
  simp only [ConfirmationConfig.isValid, Bool.and_eq_true, sacramentKind_beq_iff] at hval
  rcases hval with ⟨⟨⟨⟨⟨hsac, hbv⟩, _⟩, _⟩, _⟩, _⟩
  simp [evaluateSacrament, hsac, hbv, SacramentKind.hasCharacter]

/-!
### 4. Eucharistic Presence & Transubstantiation (`CCC 1322..1419`)
@provenance ccc_id=1322 span=0..272 register=R2_SACRAMENTAL
@provenance ccc_id=1324 span=0..333 register=R2_SACRAMENTAL
@provenance ccc_id=1333 span=0..847 register=R2_SACRAMENTAL
@provenance ccc_id=1334 span=0..872 register=R4_PASTORAL
@provenance ccc_id=1348 span=0..720 register=R2_SACRAMENTAL
@provenance ccc_id=1362 span=0..285 register=R2_SACRAMENTAL
@provenance ccc_id=1366 span=0..790 register=R2_SACRAMENTAL
@provenance ccc_id=1367 span=0..499 register=R2_SACRAMENTAL
@provenance ccc_id=1373 span=0..466 register=R1_ONTOLOGY
@provenance ccc_id=1374 span=0..720 register=R1_ONTOLOGY
@provenance ccc_id=1376 span=0..596 register=R1_ONTOLOGY
@provenance ccc_id=1377 span=0..303 register=R1_ONTOLOGY
@provenance ccc_id=1378 span=0..532 register=R2_SACRAMENTAL
@provenance ccc_id=1380 span=0..898 register=R4_PASTORAL
@provenance ccc_id=1385 span=0..561 register=R3_DEONTIC
@provenance ccc_id=1390 span=0..521 register=R2_SACRAMENTAL
@provenance ccc_id=1406 span=0..233 register=R2_SACRAMENTAL
@provenance ccc_id=1409 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1411 span=0..148 register=R2_SACRAMENTAL
@provenance ccc_id=1413 span=0..347 register=R1_ONTOLOGY
@provenance ccc_id=1415 span=0..222 register=R3_DEONTIC
@provenance ccc_id=1419 span=0..355 register=R2_SACRAMENTAL
-/

/-- The two consecrated Eucharistic species (`CCC 1333, 1390`). -/
inductive EucharisticSpecies where
  | breadSpecies
  | wineSpecies
  deriving DecidableEq, Repr, BEq

/-- Competing accounts of Eucharistic presence (`CCC 1374, 1376, 1413`). -/
inductive EucharisticPresenceMode where
  | substantialTransubstantiation
  | merelySymbolic
  | consubstantiation
  deriving DecidableEq, Repr, BEq

/--
Metaphysical change of substance preserving visible species/accidents (`CCC 1376..1377, 1390`):
entire substance of bread and wine changes into Christ's Body and Blood, while sensible
accidents remain invariant and the whole Christ is present under either species by concomitance.
-/
structure Transubstantiation where
  Substance : Type
  Accidents : Type
  priorSubstance : Substance
  consecratedSubstance : Substance
  priorAccidents : Accidents
  consecratedAccidents : Accidents
  substanceChanged : priorSubstance ≠ consecratedSubstance
  accidentsPreserved : consecratedAccidents = priorAccidents
  presenceMode : EucharisticPresenceMode
  modeIsTransubstantiation : presenceMode = .substantialTransubstantiation
  bodyBloodSoulDivinityPresent : Bool
  wholeChristUnderEachSpecies : Bool
  persistsWhileSpeciesRemain : Bool

/-- Full Eucharistic celebration, consecration, sacrifice, and reception model (`CCC 1322..1419`). -/
structure EucharisticPresence where
  baseConfig : SacramentalConfig
  transubstantiation : Transubstantiation
  ministerInPersonaChristiCapitis : Bool
  wheatBreadUsed : Bool
  grapeWineUsed : Bool
  wordsOfInstitutionSpoken : Bool
  epiclesisInvoked : Bool
  sacramentalSacrificeRepresented : Bool
  recipientInStateOfGrace : Bool
  recipientConsciousOfGraveSin : Bool

/-- Validity of Eucharistic consecration (`CCC 1333, 1348, 1376, 1411`). -/
def EucharisticPresence.isValidConsecration (e : EucharisticPresence) : Bool :=
  (e.baseConfig.sacrament == .eucharist) &&
  e.baseConfig.isValid &&
  e.ministerInPersonaChristiCapitis &&
  e.wheatBreadUsed &&
  e.grapeWineUsed &&
  e.wordsOfInstitutionSpoken &&
  e.epiclesisInvoked &&
  e.sacramentalSacrificeRepresented &&
  e.transubstantiation.bodyBloodSoulDivinityPresent &&
  e.transubstantiation.wholeChristUnderEachSpecies

/-- Worthy and fruitful Holy Communion requires state of grace free of grave sin (`CCC 1385, 1415`). -/
def EucharisticPresence.isWorthyReception (e : EucharisticPresence) : Bool :=
  e.isValidConsecration &&
  e.baseConfig.isFruitful &&
  e.recipientInStateOfGrace &&
  !e.recipientConsciousOfGraveSin

/-- Transubstantiation changes substance while leaving sensible accidents identical (`CCC 1376, 1413`). -/
theorem transubstantiation_preserves_accidents (t : Transubstantiation) :
    t.priorSubstance ≠ t.consecratedSubstance ∧
    t.consecratedAccidents = t.priorAccidents ∧
    t.presenceMode = .substantialTransubstantiation ∧
    t.presenceMode ≠ .merelySymbolic ∧
    t.presenceMode ≠ .consubstantiation := by
  refine ⟨t.substanceChanged, t.accidentsPreserved, t.modeIsTransubstantiation, ?_, ?_⟩
  · rw [t.modeIsTransubstantiation]; intro h; cases h
  · rw [t.modeIsTransubstantiation]; intro h; cases h

/-- Non-ordained ministers (deacons, laity) cannot validly consecrate the Eucharist (`CCC 1348, 1411`). -/
theorem non_ordained_cannot_consecrate (e : EucharisticPresence)
    (hrole : e.baseConfig.minister.role = .deacon ∨ e.baseConfig.minister.role = .layOrUnbaptized) :
    e.isValidConsecration = false := by
  cases hsac : e.baseConfig.sacrament <;>
    simp only [EucharisticPresence.isValidConsecration, SacramentalConfig.isValid,
      SacramentalConfig.ministerCapable, hsac]
  · simp [show (SacramentKind.baptism == .eucharist) = false by decide]
  · simp [show (SacramentKind.confirmation == .eucharist) = false by decide]
  · rcases hrole with hd | hl
    · simp [hd, show (MinisterialRole.deacon == .bishop) = false by decide,
        show (MinisterialRole.deacon == .priest) = false by decide]
    · simp [hl, show (MinisterialRole.layOrUnbaptized == .bishop) = false by decide,
        show (MinisterialRole.layOrUnbaptized == .priest) = false by decide]
  · simp [show (SacramentKind.penance == .eucharist) = false by decide]
  · simp [show (SacramentKind.anointingOfSick == .eucharist) = false by decide]
  · simp [show (SacramentKind.holyOrders == .eucharist) = false by decide]
  · simp [show (SacramentKind.matrimony == .eucharist) = false by decide]

/-- Worthy Eucharistic reception requires sanctifying grace and absence of conscious grave sin (`CCC 1385`). -/
theorem eucharist_worthy_reception_requires_state_of_grace {e : EucharisticPresence}
    (h : e.isWorthyReception = true) :
    e.recipientInStateOfGrace = true ∧ e.recipientConsciousOfGraveSin = false := by
  simp only [EucharisticPresence.isWorthyReception, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.2, h.2⟩

/-- Whole Christ is present by concomitance under each valid Eucharistic species (`CCC 1390`). -/
theorem concomitance_whole_christ_under_either_species {e : EucharisticPresence}
    (h : e.isValidConsecration = true) :
    e.transubstantiation.bodyBloodSoulDivinityPresent = true ∧
    e.transubstantiation.wholeChristUnderEachSpecies = true := by
  simp only [EucharisticPresence.isValidConsecration, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-!
### 5. Penance & Reconciliation Configuration (`CCC 1420..1498`)
@provenance ccc_id=1420 span=0..321 register=R2_SACRAMENTAL
@provenance ccc_id=1421 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1422 span=0..284 register=R2_SACRAMENTAL
@provenance ccc_id=1431 span=0..532 register=R3_DEONTIC
@provenance ccc_id=1446 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1448 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1449 span=0..652 register=R2_SACRAMENTAL
@provenance ccc_id=1450 span=0..168 register=R3_DEONTIC
@provenance ccc_id=1451 span=0..179 register=R3_DEONTIC
@provenance ccc_id=1455 span=0..355 register=R3_DEONTIC
@provenance ccc_id=1456 span=0..836 register=R3_DEONTIC
@provenance ccc_id=1457 span=0..567 register=R3_DEONTIC
@provenance ccc_id=1459 span=0..640 register=R3_DEONTIC
@provenance ccc_id=1461 span=0..356 register=R2_SACRAMENTAL
@provenance ccc_id=1462 span=0..500 register=R2_SACRAMENTAL
@provenance ccc_id=1463 span=0..479 register=R2_SACRAMENTAL
@provenance ccc_id=1467 span=0..514 register=R2_SACRAMENTAL
@provenance ccc_id=1480 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1485 span=0..281 register=R2_SACRAMENTAL
@provenance ccc_id=1491 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1494 span=0..218 register=R3_DEONTIC
@provenance ccc_id=1496 span=0..420 register=R2_SACRAMENTAL
-/

/-- Quality of the penitent's sorrow for sin (`CCC 1451..1453`). -/
inductive ContritionKind where
  | perfectContrition
  | imperfectAttrition
  | noContrition
  deriving DecidableEq, Repr, BEq

/-- The three acts of the penitent constituting the quasi-matter of Penance (`CCC 1450..1460, 1491`). -/
structure PenitentActs where
  contrition : ContritionKind
  integralConfession : Bool
  firmPurposeOfAmendment : Bool
  willingnessForSatisfaction : Bool
  deriving DecidableEq, Repr, BEq

/-- True iff the penitent supplies sufficient quasi-matter for absolution (`CCC 1450..1460`). -/
def PenitentActs.quasiMatterSufficient (pa : PenitentActs) : Bool :=
  (pa.contrition != .noContrition) &&
  pa.integralConfession &&
  pa.firmPurposeOfAmendment &&
  pa.willingnessForSatisfaction

/-- Complete Penance configuration encoding faculty requirement and sacramental seal (`CCC 1461..1467`). -/
structure PenanceActConfig where
  baseConfig : SacramentalConfig
  penitentActs : PenitentActs
  wordsOfAbsolutionSpoken : Bool
  hasCanonicalFaculty : Bool
  inDangerOfDeath : Bool
  sacramentalSeal : Bool
  sealDisclosurePermitted : Bool
  deriving DecidableEq, Repr, BEq

/-- Ordinary absolution requires canonical faculty; danger of death provides an extraordinary exception (`CCC 1461, 1463`). -/
def PenanceActConfig.hasAbsolutionAuthority (p : PenanceActConfig) : Bool :=
  p.hasCanonicalFaculty || p.inDangerOfDeath

/-- Seal-preservation invariant: absolute secrecy with zero permitted breach (`CCC 1467`). -/
def PenanceActConfig.sealPreserved (p : PenanceActConfig) : Bool :=
  p.sacramentalSeal && !p.sealDisclosurePermitted

/-- Validity of sacramental absolution (`CCC 1448..1467, 1491`). -/
def PenanceActConfig.isValidAbsolution (p : PenanceActConfig) : Bool :=
  (p.baseConfig.sacrament == .penance) &&
  p.baseConfig.isValid &&
  p.penitentActs.quasiMatterSufficient &&
  p.wordsOfAbsolutionSpoken &&
  p.hasAbsolutionAuthority &&
  p.sealPreserved

/-- Outside danger of death, canonical faculty/jurisdiction is mandatory for valid absolution (`CCC 1461`). -/
theorem penance_ordinary_requires_canonical_faculty (p : PenanceActConfig)
    (hnoDanger : p.inDangerOfDeath = false)
    (hnoFaculty : p.hasCanonicalFaculty = false) :
    p.isValidAbsolution = false := by
  simp [PenanceActConfig.isValidAbsolution, PenanceActConfig.hasAbsolutionAuthority,
    hnoDanger, hnoFaculty]

/-- In danger of death, even a priest lacking ordinary faculty holds absolution authority (`CCC 1463`). -/
theorem penance_danger_of_death_exception (p : PenanceActConfig)
    (hdanger : p.inDangerOfDeath = true) :
    p.hasAbsolutionAuthority = true := by
  simp [PenanceActConfig.hasAbsolutionAuthority, hdanger]

/-- The sacramental seal is inviolable in every valid celebration of Penance (`CCC 1467`). -/
theorem seal_inviolable {p : PenanceActConfig} (hval : p.isValidAbsolution = true) :
    p.sacramentalSeal = true ∧ p.sealDisclosurePermitted = false := by
  simp only [PenanceActConfig.isValidAbsolution, PenanceActConfig.sealPreserved,
    Bool.and_eq_true, Bool.not_eq_true'] at hval
  exact hval.2

/-!
### 6. Anointing of the Sick Configuration (`CCC 1499..1532`)
@provenance ccc_id=1499 span=0..329 register=R2_SACRAMENTAL
@provenance ccc_id=1511 span=0..428 register=R2_SACRAMENTAL
@provenance ccc_id=1512 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1513 span=0..554 register=R2_SACRAMENTAL
@provenance ccc_id=1514 span=0..273 register=R2_SACRAMENTAL
@provenance ccc_id=1515 span=0..398 register=R2_SACRAMENTAL
@provenance ccc_id=1516 span=0..489 register=R2_SACRAMENTAL
@provenance ccc_id=1519 span=0..390 register=R2_SACRAMENTAL
@provenance ccc_id=1520 span=0..635 register=R2_SACRAMENTAL
@provenance ccc_id=1523 span=0..747 register=R2_SACRAMENTAL
@provenance ccc_id=1526 span=0..292 register=R2_SACRAMENTAL
@provenance ccc_id=1527 span=0..192 register=R2_SACRAMENTAL
@provenance ccc_id=1528 span=0..152 register=R2_SACRAMENTAL
@provenance ccc_id=1530 span=0..177 register=R2_SACRAMENTAL
@provenance ccc_id=1531 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1532 span=0..538 register=R2_SACRAMENTAL
-/

/-- Input configuration for Anointing of the Sick (`CCC 1499..1532`). -/
structure AnointingConfig where
  baseConfig : SacramentalConfig
  oilOfTheSickUsed : Bool
  anointingForeheadAndHands : Bool
  prayerOfFaithSpoken : Bool
  subjectInGraveIllnessOrOldAge : Bool
  forgivesSinsIfNecessary : Bool
  givesStrengthAndPeace : Bool
  unitesWithPassion : Bool
  deriving DecidableEq, Repr, BEq

/-- Validity check for Anointing of the Sick (`CCC 1513..1516, 1528..1531`). -/
def AnointingConfig.isValid (a : AnointingConfig) : Bool :=
  (a.baseConfig.sacrament == .anointingOfSick) &&
  a.baseConfig.isValid &&
  a.oilOfTheSickUsed &&
  a.anointingForeheadAndHands &&
  a.prayerOfFaithSpoken &&
  a.subjectInGraveIllnessOrOldAge

theorem anointing_minister_bishop_or_priest {a : AnointingConfig}
    (hval : a.isValid = true) :
    a.baseConfig.minister.role = .bishop ∨ a.baseConfig.minister.role = .priest := by
  simp only [AnointingConfig.isValid, SacramentalConfig.isValid,
    SacramentalConfig.ministerCapable, Bool.and_eq_true, sacramentKind_beq_iff] at hval
  rcases hval with ⟨⟨⟨⟨⟨hsac, ⟨⟨⟨⟨_, hmin⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩
  rw [hsac] at hmin
  simp only [Bool.or_eq_true, ministerialRole_beq_iff] at hmin
  exact hmin

theorem anointing_is_repeatable_and_no_character :
    SacramentKind.anointingOfSick.hasCharacter = false ∧
    SacramentKind.anointingOfSick.isRepeatable = true :=
  ⟨rfl, rfl⟩

/-!
### 7. Holy Orders Degrees & Configuration (`CCC 1533..1600`)
@provenance ccc_id=1533 span=0..335 register=R2_SACRAMENTAL
@provenance ccc_id=1536 span=0..447 register=R2_SACRAMENTAL
@provenance ccc_id=1537 span=0..488 register=R2_SACRAMENTAL
@provenance ccc_id=1548 span=0..822 register=R2_SACRAMENTAL
@provenance ccc_id=1554 span=0..1011 register=R2_SACRAMENTAL
@provenance ccc_id=1562 span=0..583 register=R2_SACRAMENTAL
@provenance ccc_id=1570 span=0..611 register=R2_SACRAMENTAL
@provenance ccc_id=1573 span=0..322 register=R2_SACRAMENTAL
@provenance ccc_id=1576 span=0..342 register=R2_SACRAMENTAL
@provenance ccc_id=1577 span=0..545 register=R2_SACRAMENTAL
@provenance ccc_id=1581 span=0..286 register=R2_SACRAMENTAL
@provenance ccc_id=1582 span=0..237 register=R2_SACRAMENTAL
@provenance ccc_id=1583 span=0..374 register=R2_SACRAMENTAL
@provenance ccc_id=1590 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1593 span=0..371 register=R2_SACRAMENTAL
@provenance ccc_id=1597 span=0..257 register=R2_SACRAMENTAL
@provenance ccc_id=1598 span=0..266 register=R2_SACRAMENTAL
@provenance ccc_id=1599 span=0..267 register=R2_SACRAMENTAL
@provenance ccc_id=1600 span=0..75 register=R2_SACRAMENTAL
-/

/-- The three degrees of the Sacrament of Holy Orders (`CCC 1554, 1593`). -/
inductive HolyOrdersDegree where
  | episcopate
  | presbyterate
  | diaconate
  deriving DecidableEq, Repr, BEq

/-- Episcopate and presbyterate share the ministerial priesthood; diaconate is for service (`CCC 1554, 1570`). -/
def HolyOrdersDegree.isSacerdotal : HolyOrdersDegree → Bool
  | .episcopate => true
  | .presbyterate => true
  | .diaconate => false

/-- Complete ordination configuration (`CCC 1573, 1576..1583, 1597..1600`). -/
structure HolyOrdersConfig where
  baseConfig : SacramentalConfig
  degree : HolyOrdersDegree
  layingOnOfHands : Bool
  consecratoryPrayerSpoken : Bool
  candidateIsBaptizedMale : Bool
  imprintsIndelibleCharacter : Bool
  actsInPersonaChristiCapitis : Bool
  deriving DecidableEq, Repr, BEq

/-- Validity check for Holy Orders (`CCC 1573, 1576..1577, 1597..1598`). -/
def HolyOrdersConfig.isValid (ho : HolyOrdersConfig) : Bool :=
  (ho.baseConfig.sacrament == .holyOrders) &&
  ho.baseConfig.isValid &&
  ho.layingOnOfHands &&
  ho.consecratoryPrayerSpoken &&
  ho.candidateIsBaptizedMale &&
  ho.imprintsIndelibleCharacter

/-- Only a validly consecrated bishop can validly confer Holy Orders (`CCC 1576, 1600`). -/
theorem holyOrders_requires_bishop_minister {ho : HolyOrdersConfig}
    (hval : ho.isValid = true) :
    ho.baseConfig.minister.role = .bishop := by
  simp only [HolyOrdersConfig.isValid, SacramentalConfig.isValid,
    SacramentalConfig.ministerCapable, Bool.and_eq_true, sacramentKind_beq_iff] at hval
  rcases hval with ⟨⟨⟨⟨⟨hsac, ⟨⟨⟨⟨_, hmin⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩
  rw [hsac] at hmin
  simpa [ministerialRole_beq_iff] using hmin

/-- Ordinary validity requires a baptized male candidate (`CCC 1577, 1598`). -/
theorem holyOrders_requires_baptized_male {ho : HolyOrdersConfig}
    (hval : ho.isValid = true) :
    ho.candidateIsBaptizedMale = true := by
  simp only [HolyOrdersConfig.isValid, Bool.and_eq_true] at hval
  exact hval.1.2

/-- Valid ordination imprints an indelible, non-repeatable character (`CCC 1581..1582`). -/
theorem holyOrders_imprints_character {ho : HolyOrdersConfig}
    (hval : ho.isValid = true) :
    (evaluateSacrament ho.baseConfig).character.imprintsCharacter = true ∧
    (evaluateSacrament ho.baseConfig).character.indelible = true ∧
    (evaluateSacrament ho.baseConfig).character.nonRepeatable = true := by
  simp only [HolyOrdersConfig.isValid, Bool.and_eq_true, sacramentKind_beq_iff] at hval
  rcases hval with ⟨⟨⟨⟨⟨hsac, hbv⟩, _⟩, _⟩, _⟩, _⟩
  simp [evaluateSacrament, hsac, hbv, SacramentKind.hasCharacter]

/-!
### 8. Matrimonial Covenant (`CCC 1601..1666`)
@provenance ccc_id=1601 span=0..328 register=R2_SACRAMENTAL
@provenance ccc_id=1603 span=0..913 register=R1_ONTOLOGY
@provenance ccc_id=1615 span=0..722 register=R2_SACRAMENTAL
@provenance ccc_id=1616 span=0..375 register=R2_SACRAMENTAL
@provenance ccc_id=1623 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1625 span=0..228 register=R2_SACRAMENTAL
@provenance ccc_id=1626 span=0..163 register=R2_SACRAMENTAL
@provenance ccc_id=1627 span=0..264 register=R2_SACRAMENTAL
@provenance ccc_id=1628 span=0..215 register=R2_SACRAMENTAL
@provenance ccc_id=1640 span=0..448 register=R2_SACRAMENTAL
@provenance ccc_id=1643 span=0..660 register=R3_DEONTIC
@provenance ccc_id=1644 span=0..554 register=R3_DEONTIC
@provenance ccc_id=1645 span=0..250 register=R3_DEONTIC
@provenance ccc_id=1646 span=0..428 register=R3_DEONTIC
@provenance ccc_id=1652 span=0..850 register=R3_DEONTIC
@provenance ccc_id=1654 span=0..222 register=R4_PASTORAL
@provenance ccc_id=1659 span=0..165 register=R2_SACRAMENTAL
@provenance ccc_id=1660 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1661 span=0..362 register=R2_SACRAMENTAL
@provenance ccc_id=1662 span=0..208 register=R2_SACRAMENTAL
@provenance ccc_id=1664 span=0..274 register=R3_DEONTIC
@provenance ccc_id=1665 span=0..291 register=R3_DEONTIC
-/

/-- Structural specification of the matrimonial covenant (`CCC 1601..1666`). -/
structure MatrimonialCovenant where
  baseConfig : SacramentalConfig
  spousesAreMinisters : Bool
  freeInformedConsent : Bool
  bothSpousesBaptized : Bool
  unityMonogamous : Bool
  conjugalFidelity : Bool
  opennessToFecundity : Bool
  orderedToGoodOfSpouses : Bool
  ratified : Bool
  consummated : Bool
  deriving DecidableEq, Repr, BEq

/-- Valid natural or sacramental marriage covenant (`CCC 1623..1628, 1644..1654`). -/
def MatrimonialCovenant.isValidMarriage (m : MatrimonialCovenant) : Bool :=
  (m.baseConfig.sacrament == .matrimony) &&
  m.baseConfig.isValid &&
  m.spousesAreMinisters &&
  m.freeInformedConsent &&
  m.unityMonogamous &&
  m.conjugalFidelity &&
  m.opennessToFecundity &&
  m.orderedToGoodOfSpouses

/-- Marriage is a sacrament when validly contracted between two baptized persons (`CCC 1601, 1660`). -/
def MatrimonialCovenant.isSacramentalMarriage (m : MatrimonialCovenant) : Bool :=
  m.isValidMarriage && m.bothSpousesBaptized

/-- A ratified and consummated sacramental marriage is indissoluble during both spouses' lives (`CCC 1640, 1664`). -/
def MatrimonialCovenant.isAbsolutelyIndissoluble (m : MatrimonialCovenant) : Bool :=
  m.isSacramentalMarriage && m.ratified && m.consummated

/-- Without free informed consent, no valid marriage arises (`CCC 1626..1628, 1662`). -/
theorem matrimony_consent_essential (m : MatrimonialCovenant)
    (hnoConsent : m.freeInformedConsent = false) :
    m.isValidMarriage = false := by
  simp [MatrimonialCovenant.isValidMarriage, hnoConsent]

/-- Sacramental marriage requires both spouses to be baptized (`CCC 1601, 1660`). -/
theorem matrimony_sacramental_requires_baptized_spouses {m : MatrimonialCovenant}
    (hsac : m.isSacramentalMarriage = true) :
    m.isValidMarriage = true ∧ m.bothSpousesBaptized = true := by
  simp only [MatrimonialCovenant.isSacramentalMarriage, Bool.and_eq_true] at hsac
  exact hsac

/-- Indissoluble sacramental marriage entails unity, fidelity, fecundity, and spouses as ministers (`CCC 1623, 1640, 1664`). -/
theorem ratified_consummated_marriage_indissoluble {m : MatrimonialCovenant}
    (hind : m.isAbsolutelyIndissoluble = true) :
    m.spousesAreMinisters = true ∧
    m.unityMonogamous = true ∧
    m.conjugalFidelity = true ∧
    m.opennessToFecundity = true ∧
    m.ratified = true ∧
    m.consummated = true := by
  simp only [MatrimonialCovenant.isAbsolutelyIndissoluble,
    MatrimonialCovenant.isSacramentalMarriage, MatrimonialCovenant.isValidMarriage,
    Bool.and_eq_true] at hind
  rcases hind with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsp⟩, _⟩, huni⟩, hfid⟩, hfec⟩, _⟩, _⟩, hrat⟩, hcons⟩
  exact ⟨hsp, huni, hfid, hfec, hrat, hcons⟩

/-!
### 9. Sacramentals (`CCC 1667..1679`)
@provenance ccc_id=1667 span=0..365 register=R2_SACRAMENTAL
@provenance ccc_id=1668 span=0..555 register=R2_SACRAMENTAL
@provenance ccc_id=1669 span=0..325 register=R2_SACRAMENTAL
@provenance ccc_id=1670 span=0..640 register=R2_SACRAMENTAL
@provenance ccc_id=1671 span=0..349 register=R2_SACRAMENTAL
@provenance ccc_id=1677 span=0..157 register=R2_SACRAMENTAL
@provenance ccc_id=1678 span=0..234 register=R2_SACRAMENTAL
@provenance ccc_id=1679 span=0..313 register=R4_PASTORAL
-/

/-- Typical categories of ecclesial sacramentals (`CCC 1671..1673`). -/
inductive SacramentalSignKind where
  | blessing
  | consecration
  | dedication
  | exorcism
  deriving DecidableEq, Repr, BEq

/-- Sacred signs instituted by the Church, distinct from the seven Christ-instituted sacraments (`CCC 1667..1670`). -/
structure SacramentalSign where
  kind : SacramentalSignKind
  institutedByChurch : Bool
  confersGraceExOpereOperato : Bool
  preparesForSacraments : Bool
  reliesOnChurchIntercession : Bool
  imprintsCharacter : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical check distinguishing sacramentals from *ex opere operato* sacraments (`CCC 1667..1670`). -/
def SacramentalSign.isCanonical (sg : SacramentalSign) : Bool :=
  sg.institutedByChurch &&
  !sg.confersGraceExOpereOperato &&
  sg.preparesForSacraments &&
  sg.reliesOnChurchIntercession &&
  !sg.imprintsCharacter

/-- Canonical sacramentals never confer grace *ex opere operato* and never imprint character (`CCC 1670`). -/
theorem sacramental_distinct_from_seven_sacraments {sg : SacramentalSign}
    (hcan : sg.isCanonical = true) :
    sg.institutedByChurch = true ∧
    sg.confersGraceExOpereOperato = false ∧
    sg.imprintsCharacter = false ∧
    sg.reliesOnChurchIntercession = true := by
  simp only [SacramentalSign.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
  rcases hcan with ⟨⟨⟨⟨hch, hnoex⟩, _⟩, hprayer⟩, hnoch⟩
  exact ⟨hch, hnoex, hnoch, hprayer⟩

/-!
### 10. Constructive Kernel Consistency & Satisfiability Witnesses
-/

private def sampleChurchVoluntary : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "sacramentalAct"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

private def sampleBaseConfig (k : SacramentKind) (role : MinisterialRole)
    (matterLabel : String) (auth : Bool := true) : SacramentalConfig :=
  { sacrament := k
    matter := { kind := k, isProperMatter := true, physicalSign := matterLabel }
    form := { kind := k, isProperForm := true, trinitarianInvocation := true }
    minister := { role := role, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := auth }
    intention := sampleChurchVoluntary
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

private def witnessTrinityForLiturgy : TrinitarianOntology where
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

/-- Constructive satisfiability of `LiturgicalEconomy` with distinct legitimate rites. -/
theorem liturgicalEconomy_satisfiable :
    ∃ le : LiturgicalEconomy,
      le.isCanonical = true ∧ le.diversity.primaryRite ≠ le.diversity.secondaryRite := by
  let le : LiturgicalEconomy :=
    { trinitarian :=
        { trinity := witnessTrinityForLiturgy
          fatherSourceAndGoal := true
          christPriestlyAction := true
          paschalMysteryMadePresent := true
          opusOperatumEfficacy := true
          spiritAnamnesis := true
          spiritEpiclesis := true
          synergyWithChurchFaith := true }
      axes :=
        { celebratedByWholeChrist := true
          usesSensibleSignsAndSymbols := true
          integratesWordAndSacrament := true
          orderedToSundayAndLiturgicalYear := true
          anchoredInSacredPlaceOfAssembly := true }
      diversity :=
        { Rite := LiturgicalTraditionKind
          primaryRite := .romanLatin
          secondaryRite := .byzantine
          distinctRites := fun h => by cases h
          sharesOneApostolicFaith := fun _ => True
          preservesValidSacraments := fun _ => True
          recognizedByApostolicAuthority := fun _ => True
          primarySharesFaith := trivial
          secondarySharesFaith := trivial
          primaryValidSacraments := trivial
          secondaryValidSacraments := trivial
          adaptationSubordinateToTradition := true } }
  exact ⟨le, rfl, le.diversity.distinctRites⟩

/-- Constructive satisfiability of `SevenSacramentsTaxonomy`. -/
theorem sevenSacramentsTaxonomy_satisfiable :
    ∃ t : SevenSacramentsTaxonomy, t.isCanonical = true := by
  refine ⟨{
    allSevenInstitutedByChrist := true
    coversWholeChristianLifecycle := true
    eucharistIsCulminationOfInitiation := true
    characterCountIsThree := true
  }, rfl⟩

/-- Constructive satisfiability of `ConfirmationConfig`. -/
theorem confirmationConfig_satisfiable :
    ∃ c : ConfirmationConfig, c.isValid = true ∧ c.isFruitful = true := by
  refine ⟨{
    baseConfig := sampleBaseConfig .confirmation .bishop "chrism"
    sacredChrismAnointing := true
    layingOnOfHands := true
    ministerIsBishopOrDelegatedPriest := true
    subjectAlreadyBaptized := true
    perfectsBaptismalGrace := true
    bestowsSevenfoldSpiritGifts := true
    imprintsIndelibleCharacter := true
    strengthensMissionaryWitness := true
  }, by decide, by decide⟩

/-- Constructive satisfiability of `EucharisticPresence` and `Transubstantiation`. -/
theorem eucharisticPresence_satisfiable :
    ∃ e : EucharisticPresence,
      e.isValidConsecration = true ∧
      e.isWorthyReception = true ∧
      e.transubstantiation.priorSubstance ≠ e.transubstantiation.consecratedSubstance ∧
      e.transubstantiation.consecratedAccidents = e.transubstantiation.priorAccidents := by
  let t : Transubstantiation :=
    { Substance := Bool
      Accidents := EucharisticSpecies
      priorSubstance := false
      consecratedSubstance := true
      priorAccidents := .breadSpecies
      consecratedAccidents := .breadSpecies
      substanceChanged := fun h => by cases h
      accidentsPreserved := rfl
      presenceMode := .substantialTransubstantiation
      modeIsTransubstantiation := rfl
      bodyBloodSoulDivinityPresent := true
      wholeChristUnderEachSpecies := true
      persistsWhileSpeciesRemain := true }
  let e : EucharisticPresence :=
    { baseConfig := sampleBaseConfig .eucharist .priest "wheatBreadAndGrapeWine"
      transubstantiation := t
      ministerInPersonaChristiCapitis := true
      wheatBreadUsed := true
      grapeWineUsed := true
      wordsOfInstitutionSpoken := true
      epiclesisInvoked := true
      sacramentalSacrificeRepresented := true
      recipientInStateOfGrace := true
      recipientConsciousOfGraveSin := false }
  exact ⟨e, by decide, by decide, t.substanceChanged, t.accidentsPreserved⟩

/-- Constructive satisfiability of `PenanceActConfig` with seal preserved. -/
theorem penanceActConfig_satisfiable :
    ∃ p : PenanceActConfig, p.isValidAbsolution = true ∧ p.sealDisclosurePermitted = false := by
  refine ⟨{
    baseConfig := sampleBaseConfig .penance .priest "penitentActs"
    penitentActs :=
      { contrition := .imperfectAttrition
        integralConfession := true
        firmPurposeOfAmendment := true
        willingnessForSatisfaction := true }
    wordsOfAbsolutionSpoken := true
    hasCanonicalFaculty := true
    inDangerOfDeath := false
    sacramentalSeal := true
    sealDisclosurePermitted := false
  }, by decide, rfl⟩

/-- Constructive satisfiability of `AnointingConfig`. -/
theorem anointingConfig_satisfiable :
    ∃ a : AnointingConfig, a.isValid = true := by
  refine ⟨{
    baseConfig := sampleBaseConfig .anointingOfSick .priest "oilOfTheSick"
    oilOfTheSickUsed := true
    anointingForeheadAndHands := true
    prayerOfFaithSpoken := true
    subjectInGraveIllnessOrOldAge := true
    forgivesSinsIfNecessary := true
    givesStrengthAndPeace := true
    unitesWithPassion := true
  }, by decide⟩

/-- Constructive satisfiability of `HolyOrdersConfig`. -/
theorem holyOrdersConfig_satisfiable :
    ∃ ho : HolyOrdersConfig, ho.isValid = true ∧ ho.degree.isSacerdotal = true := by
  refine ⟨{
    baseConfig := sampleBaseConfig .holyOrders .bishop "layingOnOfHands"
    degree := .presbyterate
    layingOnOfHands := true
    consecratoryPrayerSpoken := true
    candidateIsBaptizedMale := true
    imprintsIndelibleCharacter := true
    actsInPersonaChristiCapitis := true
  }, by decide, rfl⟩

/-- Constructive satisfiability of `MatrimonialCovenant`. -/
theorem matrimonialCovenant_satisfiable :
    ∃ m : MatrimonialCovenant,
      m.isValidMarriage = true ∧
      m.isSacramentalMarriage = true ∧
      m.isAbsolutelyIndissoluble = true := by
  refine ⟨{
    baseConfig := sampleBaseConfig .matrimony .layOrUnbaptized "spousalConsent"
    spousesAreMinisters := true
    freeInformedConsent := true
    bothSpousesBaptized := true
    unityMonogamous := true
    conjugalFidelity := true
    opennessToFecundity := true
    orderedToGoodOfSpouses := true
    ratified := true
    consummated := true
  }, by decide, by decide, by decide⟩

/-- Constructive satisfiability of `SacramentalSign`. -/
theorem sacramentalSign_satisfiable :
    ∃ sg : SacramentalSign,
      sg.isCanonical = true ∧ sg.confersGraceExOpereOperato = false := by
  refine ⟨{
    kind := .blessing
    institutedByChurch := true
    confersGraceExOpereOperato := false
    preparesForSacraments := true
    reliesOnChurchIntercession := true
    imprintsCharacter := false
  }, by decide, rfl⟩

end FormalCCC.Kernel
