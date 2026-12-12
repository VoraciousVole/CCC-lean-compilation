import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology

/-!
Sacramental state machine and validity/liceity/fruitfulness foundations for
`FormalCCC.Kernel` (`CCC 1121, 1127..1131, 1239..1240, 1246, 1256..1260, 1272`).

Separates:
- `isValid` (*ex opere operato*: matter, form, capable minister, intention, eligible recipient)
- `isLicit` (canonical jurisdiction/necessity & liturgical regularity)
- `isFruitful` (*ex opere operantis*: faith/ecclesial proxy, open disposition, freedom from obstacle)
- `SacramentalCharacter` (indelible non-repeatable mark on Baptism, Confirmation, Holy Orders)
- `ExtraordinarySalvationMode` (baptism of blood, explicit desire, implicit desire)
-/

namespace FormalCCC.Kernel

/-!
@provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL
@provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL
@provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL
@provenance ccc_id=1239 span=0..446 register=R2_SACRAMENTAL
@provenance ccc_id=1240 span=0..486 register=R2_SACRAMENTAL
@provenance ccc_id=1246 span=0..78 register=R2_SACRAMENTAL
@provenance ccc_id=1256 span=0..456 register=R2_SACRAMENTAL
@provenance ccc_id=1272 span=82..326 register=R2_SACRAMENTAL
-/

/-- The seven sacraments of the New Covenant. -/
inductive SacramentKind where
  | baptism
  | confirmation
  | eucharist
  | penance
  | anointingOfSick
  | holyOrders
  | matrimony
  deriving DecidableEq, Repr, BEq

/-- True iff the sacrament imprints an indelible spiritual character (CCC 1121, 1272). -/
def SacramentKind.hasCharacter : SacramentKind → Bool
  | .baptism => true
  | .confirmation => true
  | .holyOrders => true
  | _ => false

/-- Material sign-element of a sacramental celebration (CCC 1228, 1239). -/
structure SacramentalMatter where
  kind : SacramentKind
  isProperMatter : Bool
  physicalSign : String
  deriving DecidableEq, Repr, BEq

/-- Essential verbal/signifying form of a sacramental celebration (CCC 1228, 1240). -/
structure SacramentalForm where
  kind : SacramentKind
  isProperForm : Bool
  trinitarianInvocation : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical ecclesiastical order / status of a sacramental minister (CCC 1256). -/
inductive MinisterialRole where
  | bishop
  | priest
  | deacon
  | layOrUnbaptized
  deriving DecidableEq, Repr, BEq

/--
Ministerial intention linked directly to shared `Core.VoluntaryIntention`
(`CCC 1256 -> 1752`): willing to do what the Church does when she celebrates.
-/
structure MinisterialIntention where
  voluntary : VoluntaryIntention
  toDoWhatChurchDoes : Bool
  deriving DecidableEq, Repr, BEq

/-- Minimal validity criterion for ministerial intention (`CCC 1256`). -/
def MinisterialIntention.isSufficient (mi : MinisterialIntention) : Bool :=
  mi.voluntary.satisfiesChurchIntention && mi.toDoWhatChurchDoes

/--
Minister profile separating canonical role/jurisdiction from personal holiness (`isInStateOfGrace`).
Sacramental validity *ex opere operato* never depends on `isInStateOfGrace` (`CCC 1128, 1256`).
-/
structure SacramentalMinister where
  role : MinisterialRole
  isInStateOfGrace : Bool
  hasCanonicalJurisdictionOrNecessity : Bool
  deriving DecidableEq, Repr, BEq

/-- Ordinary ministers of Baptism (`CCC 1256`): bishop, priest, or deacon. -/
def SacramentalMinister.isOrdinaryMinisterForBaptism (m : SacramentalMinister) : Bool :=
  match m.role with
  | .bishop | .priest | .deacon => true
  | .layOrUnbaptized => false

/-- Liturgical and canonical context distinguishing ordinary practice from emergency necessity. -/
structure EcclesialContext where
  isEmergencyNecessity : Bool
  followsLiturgicalNorms : Bool
  deriving DecidableEq, Repr, BEq

/-- Recipient capability and subjective disposition (`CCC 1128, 1246, 1253, 1272`). -/
structure RecipientDisposition where
  isLivingHuman : Bool
  eligibleRecipient : Bool
  hasFaithOrEcclesialProxy : Bool
  freeOfMoralObstacle : Bool
  openToGrace : Bool
  deriving DecidableEq, Repr, BEq

/-- Complete input configuration for evaluating a sacramental act. -/
structure SacramentalConfig where
  sacrament : SacramentKind
  matter : SacramentalMatter
  form : SacramentalForm
  minister : SacramentalMinister
  intention : MinisterialIntention
  recipient : RecipientDisposition
  context : EcclesialContext
  deriving DecidableEq, Repr, BEq

/-- Indelible spiritual mark (*character*) and non-repeatability outcome (`CCC 1121, 1272`). -/
structure SacramentalCharacter where
  imprintsCharacter : Bool
  indelible : Bool
  nonRepeatable : Bool
  deriving DecidableEq, Repr, BEq

/-- Separated sacramental outcome distinguishing valid, licit, fruitful, and character. -/
structure SacramentalOutcome where
  isValid : Bool
  isLicit : Bool
  isFruitful : Bool
  character : SacramentalCharacter
  deriving DecidableEq, Repr, BEq

/-- Capable minister predicate per sacrament (`CCC 1256` emergency rule for Baptism). -/
def SacramentalConfig.ministerCapable (cfg : SacramentalConfig) : Bool :=
  match cfg.sacrament with
  | .baptism => cfg.minister.isOrdinaryMinisterForBaptism || cfg.context.isEmergencyNecessity
  | .confirmation =>
    cfg.minister.role == .bishop ||
    (cfg.minister.role == .priest && cfg.minister.hasCanonicalJurisdictionOrNecessity)
  | .eucharist | .penance | .anointingOfSick =>
    cfg.minister.role == .bishop || cfg.minister.role == .priest
  | .holyOrders => cfg.minister.role == .bishop
  | .matrimony => true

/--
*Ex opere operato* sacramental validity (`CCC 1127..1128, 1239..1240, 1246, 1256`):
depends strictly on matching proper matter, proper form, capable minister,
sufficient ministerial intention, and eligible living recipient—never on the
minister's personal state of grace or recipient's moral perfection.
-/
def SacramentalConfig.isValid (cfg : SacramentalConfig) : Bool :=
  let formOk :=
    cfg.form.kind == cfg.sacrament &&
    cfg.form.isProperForm &&
    (if cfg.sacrament == .baptism then cfg.form.trinitarianInvocation else true)
  cfg.matter.kind == cfg.sacrament &&
  cfg.matter.isProperMatter &&
  formOk &&
  cfg.ministerCapable &&
  cfg.intention.isSufficient &&
  cfg.recipient.isLivingHuman &&
  cfg.recipient.eligibleRecipient

/-- Canonical liceity requires validity plus canonical authority/necessity and liturgical observance. -/
def SacramentalConfig.isLicit (cfg : SacramentalConfig) : Bool :=
  cfg.isValid &&
  cfg.minister.hasCanonicalJurisdictionOrNecessity &&
  cfg.context.followsLiturgicalNorms

/-- Fruitfulness (*ex opere operantis*) requires validity plus faith/proxy, openness, and no obstacle. -/
def SacramentalConfig.isFruitful (cfg : SacramentalConfig) : Bool :=
  cfg.isValid &&
  cfg.recipient.hasFaithOrEcclesialProxy &&
  cfg.recipient.freeOfMoralObstacle &&
  cfg.recipient.openToGrace

/-- Evaluate the full sacramental state transition (`valid`, `licit`, `fruitful`, `character`). -/
def evaluateSacrament (cfg : SacramentalConfig) : SacramentalOutcome :=
  let v := cfg.isValid
  let ch := v && cfg.sacrament.hasCharacter
  { isValid := v
    isLicit := cfg.isLicit
    isFruitful := cfg.isFruitful
    character :=
      { imprintsCharacter := ch
        indelible := ch
        nonRepeatable := ch } }

/--
Anti-Donatist *ex opere operato* theorem (`CCC 1128, 1256`):
toggling the minister's personal state of grace leaves sacramental validity invariant.
-/
theorem valid_independent_of_minister_holiness (cfg : SacramentalConfig) (g : Bool) :
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g } }).isValid = cfg.isValid := by
  cases cfg with
  | mk sac mat frm min intent rec ctx =>
    cases min with
    | mk role grace auth =>
      cases sac <;> rfl

theorem licit_implies_valid {cfg : SacramentalConfig} (h : cfg.isLicit = true) :
    cfg.isValid = true := by
  simp only [SacramentalConfig.isLicit, Bool.and_eq_true] at h
  exact h.1.1

theorem fruitful_implies_valid {cfg : SacramentalConfig} (h : cfg.isFruitful = true) :
    cfg.isValid = true := by
  simp only [SacramentalConfig.isFruitful, Bool.and_eq_true] at h
  exact h.1.1.1

theorem valid_baptism_imprints_indelible_nonrepeatable_character {cfg : SacramentalConfig}
    (hbap : cfg.sacrament = .baptism) (hval : cfg.isValid = true) :
    (evaluateSacrament cfg).character.imprintsCharacter = true ∧
    (evaluateSacrament cfg).character.indelible = true ∧
    (evaluateSacrament cfg).character.nonRepeatable = true := by
  simp [evaluateSacrament, hval, hbap, SacramentKind.hasCharacter]

private def sampleChurchIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "baptize"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

/--
Separation of validity and liceity (`CCC 1256`): a valid sacrament can be illicit
when performed outside canonical authorization/liturgical norms.
-/
theorem valid_not_implies_licit :
    ∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isLicit = false := by
  refine ⟨{
    sacrament := .baptism
    matter := { kind := .baptism, isProperMatter := true, physicalSign := "water" }
    form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .deacon, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := false }
    intention := sampleChurchIntention
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := true
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := false }
  }, ?_⟩
  decide

/--
Separation of validity and fruitfulness (`CCC 1272`): valid Baptism imprints character
even when a recipient obstacle (*obex*) prevents grace fruitfulness.
-/
theorem valid_not_implies_fruitful :
    ∃ cfg : SacramentalConfig, cfg.isValid = true ∧ cfg.isFruitful = false := by
  refine ⟨{
    sacrament := .baptism
    matter := { kind := .baptism, isProperMatter := true, physicalSign := "water" }
    form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .priest, isInStateOfGrace := true, hasCanonicalJurisdictionOrNecessity := true }
    intention := sampleChurchIntention
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := false
        openToGrace := false }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  }, ?_⟩
  decide

/-!
@provenance ccc_id=1257 span=562..661 register=R2_SACRAMENTAL
@provenance ccc_id=1258 span=0..295 register=R2_SACRAMENTAL
@provenance ccc_id=1259 span=0..221 register=R2_SACRAMENTAL
@provenance ccc_id=1260 span=248..527 register=R2_SACRAMENTAL
Extraordinary salvation channels (*baptism of blood*, *explicit desire*, *implicit desire*):
confers fruits of Baptism without being a sacrament (`CCC 1258`).
-/

/-- Extraordinary non-sacramental channels yielding baptismal fruits (`CCC 1258..1260`). -/
inductive ExtraordinarySalvationMode where
  | baptismOfBlood
  | explicitDesire
  | implicitDesire
  deriving DecidableEq, Repr, BEq

/-- Witness record for extraordinary grace reception outside sacramental rite (`CCC 1257..1260`). -/
structure ExtraordinaryGraceWitness where
  mode : ExtraordinarySalvationMode
  isSacrament : Bool
  confersFruitsOfBaptism : Bool
  imprintsCharacter : Bool
  divineFreedomNotBound : Bool
  deriving DecidableEq, Repr, BEq

/-- Canonical constraint on extraordinary channels: fruits without sacrament or character. -/
def ExtraordinaryGraceWitness.isCanonical (w : ExtraordinaryGraceWitness) : Bool :=
  !w.isSacrament &&
  w.confersFruitsOfBaptism &&
  !w.imprintsCharacter &&
  w.divineFreedomNotBound

theorem extraordinary_fruits_without_sacrament :
    ∃ w : ExtraordinaryGraceWitness,
      w.isCanonical = true ∧ w.isSacrament = false ∧ w.confersFruitsOfBaptism = true := by
  refine ⟨{
    mode := .baptismOfBlood
    isSacrament := false
    confersFruitsOfBaptism := true
    imprintsCharacter := false
    divineFreedomNotBound := true
  }, ?_⟩
  decide

end FormalCCC.Kernel
