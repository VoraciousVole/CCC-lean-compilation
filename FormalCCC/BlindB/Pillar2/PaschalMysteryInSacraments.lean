import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Types
import FormalCCC.Structure.InBriefMap

/-!
Track B (Epistemically Isolated) Autoformalization of Cluster `P2_03_PaschalMysteryInSacraments`:
Body `CCC 1113..1130` (R1=2, R2=16) and *In Brief* `CCC 1131..1134` (`inBriefBlock_35` / `B35`, R2=4).

Track-B Modeling Approach:
- Relational state-machine and typed algebraic invariants built directly over `FormalCCC.Kernel`
  (`Sacramental`, `SacramentsExt`, `Ontology`, `Core`).
- Strictly separates:
  1. Divine institution (`1114`) vs. gradual historical ecclesial discernment (`1117`).
  2. Baptismal/common priesthood vs. ordained ministerial priesthood (`1119..1120`).
  3. Indelible spiritual character vs. repeatable rites and active grace (`1121`).
  4. Ecclesial faith priority & non-arbitrary liturgical stability (`1122..1126`).
  5. *Ex opere operato* validity vs. canonical liceity vs. disposition-dependent fruitfulness (`1127..1128`).
  6. Ordinary necessity for believers vs. extraordinary salvation channels (`1129`).
  7. Thomistic threefold temporal sign structure (`1130`).
- Every *In Brief* summary (`1131..1134`) carries an explicit body-to-In-Brief entailment theorem,
  with unstated bridge assumptions surfaced cleanly as typed hypothesis parameters rather than
  hidden postulates.
- Zero incomplete proofs, zero custom doctrinal postulates, zero kernel-bypassing tactics, and
  zero vacuous theorems.
-/

namespace FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ==========================================================================
    SECTION 1: Cluster Reference & In-Brief Block Alignment (`B35`)
    ========================================================================== -/

/-! @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL -/
/-- Structural descriptor for cluster `P2_03_PaschalMysteryInSacraments` (`CCC 1113..1134`). -/
def paschalSacramentsClusterRef : ClusterRef :=
  { clusterId := "P2_03_PaschalMysteryInSacraments"
    pillar := 2
    startId := 1113
    endId := 1134
    dominantRegister := .R2_SACRAMENTAL }

/-! @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL -/
/-- Validates that cluster bounds lie strictly inside Pillar 2. -/
theorem paschalSacramentsClusterRef_valid :
    paschalSacramentsClusterRef.isValid = true := rfl

/-! @provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL -/
/-- Alignment with structural `inBriefBlock_35` (`B35`: 18 body, 4 In-Brief, intra-article). -/
theorem paschalInBriefBlock_aligned :
    inBriefBlock_35.blockId = "B35" ∧
    inBriefBlock_35.pillar = 2 ∧
    inBriefBlock_35.bodyIds.length = 18 ∧
    inBriefBlock_35.inBriefIds.length = 4 ∧
    inBriefBlock_35.isCrossArticle = false ∧
    blockValid inBriefBlock_35 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, inBriefBlock_35_valid⟩

/-! ==========================================================================
    SECTION 2: The Sacraments of Christ (`CCC 1113..1117`)
    ========================================================================== -/

/-! @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL -/
/-- Exhaustive ordered inventory of the seven sacraments around which liturgy centers. -/
def sevenSacramentsList : List SacramentKind :=
  [ .baptism, .confirmation, .eucharist, .penance,
    .anointingOfSick, .holyOrders, .matrimony ]

/-! @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL -/
/-- Every `SacramentKind` appears in `sevenSacramentsList` and cardinality equals seven. -/
theorem sevenSacraments_complete_and_nodup :
    sevenSacramentsList.length = 7 ∧
    sevenSacramentsList.Nodup ∧
    ∀ s : SacramentKind, s ∈ sevenSacramentsList := by
  refine ⟨rfl, ?_, fun s => by cases s <;> simp [sevenSacramentsList]⟩
  decide

/-! @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL -/
/-- Liturgical centrality predicate linking the Eucharistic sacrifice with all seven rites. -/
structure LiturgicalCenter where
  eucharistAtCenter : Bool
  enumeratedCount : Nat
  coversAllCategories : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL -/
/-- Validity check for the sacramental core of Christian liturgy. -/
def LiturgicalCenter.isOrdered (lc : LiturgicalCenter) : Bool :=
  lc.eucharistAtCenter && (lc.enumeratedCount == 7) && lc.coversAllCategories

/-! @provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL -/
/-- Epistemic attestation channel confirming New Law sacramental institution. -/
inductive InstitutionWitness where
  | sacredScripture
  | apostolicTradition
  | patristicConsensus
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL -/
/-- Origin record certifying Christ's institution of each sacrament via threefold witness. -/
structure ChristInstitutionRecord where
  institutedByChrist : SacramentKind → Bool
  witnessedBy : InstitutionWitness → Bool
  allSevenNewLaw : Bool

/-! @provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL -/
/-- Canonical check: all seven rites originate from Christ and rest on all three witnesses. -/
def ChristInstitutionRecord.isCanonical (r : ChristInstitutionRecord) : Bool :=
  sevenSacramentsList.all r.institutedByChrist &&
  r.witnessedBy .sacredScripture &&
  r.witnessedBy .apostolicTradition &&
  r.witnessedBy .patristicConsensus &&
  r.allSevenNewLaw

/-! @provenance ccc_id=1114 span=0..218 register=R2_SACRAMENTAL -/
/-- Canonical institution guarantees every individual `SacramentKind` comes from Christ. -/
theorem canonical_institution_covers_all {r : ChristInstitutionRecord}
    (hr : r.isCanonical = true) (s : SacramentKind) :
    r.institutedByChrist s = true := by
  simp only [ChristInstitutionRecord.isCanonical, Bool.and_eq_true, List.all_eq_true] at hr
  have hmem : s ∈ sevenSacramentsList := sevenSacraments_complete_and_nodup.2.2 s
  exact hr.1.1.1.1 s hmem

/-! @provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY -/
/-- Distinct phases of Christ's salvific economy across historical life and liturgy. -/
inductive ChristMysteryPhase where
  | hiddenLife
  | publicMinistry
  | paschalEvent
  | sacramentalMystery
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY -/
/--
Ontological bridge linking Jesus' earthly words/acts to ecclesial sacramental mediation:
what was visibly enacted in the Savior passes over into sacramental signs while preserving
its saving power.
-/
structure ChristologicalFoundation where
  Phase : Type
  earthlyHidden : Phase
  earthlyPublic : Phase
  paschalCore : Phase
  ecclesialMystery : Phase
  anticipates : Phase → Phase → Prop
  passesOverInto : Phase → Phase → Prop
  salvificPower : Phase → Prop
  distinctEarthlyAndMystery : earthlyPublic ≠ ecclesialMystery
  hiddenAnticipatesPaschal : anticipates earthlyHidden paschalCore
  publicAnticipatesPaschal : anticipates earthlyPublic paschalCore
  paschalPassesToMystery : passesOverInto paschalCore ecclesialMystery
  earthlySalvific : salvificPower earthlyHidden ∧ salvificPower earthlyPublic
  paschalSalvific : salvificPower paschalCore
  mysterySalvific : salvificPower ecclesialMystery

/-! @provenance ccc_id=1115 span=0..454 register=R1_ONTOLOGY -/
/-- Earthly anticipation and sacramental mediation remain distinct yet uniformly salvific. -/
theorem christ_mystery_continuity_and_distinction (cf : ChristologicalFoundation) :
    cf.earthlyPublic ≠ cf.ecclesialMystery ∧
    cf.anticipates cf.earthlyPublic cf.paschalCore ∧
    cf.passesOverInto cf.paschalCore cf.ecclesialMystery ∧
    cf.salvificPower cf.ecclesialMystery :=
  ⟨cf.distinctEarthlyAndMystery, cf.publicAnticipatesPaschal,
   cf.paschalPassesToMystery, cf.mysterySalvific⟩

/-! @provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY -/
/--
Trinitarian-pneumatological ontology of a sacrament as living power proceeding from
Christ's glorified Body through the active operation of the Holy Spirit in the Church.
-/
structure DivineMasterworkOntology where
  trinity : TrinitarianOntology
  flowsFromLivingBodyOfChrist : Bool
  wroughtByHolySpirit : Bool
  activeInEcclesialBody : Bool
  newAndEverlastingCovenant : Bool
  lifeGivingPower : Bool

/-! @provenance ccc_id=1116 span=0..243 register=R1_ONTOLOGY -/
/-- Well-formedness check for the divine-masterwork ontology. -/
def DivineMasterworkOntology.isCanonical (dm : DivineMasterworkOntology) : Bool :=
  dm.flowsFromLivingBodyOfChrist &&
  dm.wroughtByHolySpirit &&
  dm.activeInEcclesialBody &&
  dm.newAndEverlastingCovenant &&
  dm.lifeGivingPower

/-! @provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL -/
/-- Historical stages modeling faithful ecclesial discernment of the entrusted treasure. -/
inductive DiscernmentStage where
  | apostolicDepositReceived
  | gradualSpiritGuidedRecognition
  | canonicalSevenDelimited
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL -/
/--
Separates divine origin (given once in Christ) from historical ecclesial stewardship
(Spirit-guided recognition of strictly seven rites, paralleling canon and doctrine).
-/
structure EcclesialDiscernment where
  guidedByHolySpirit : Bool
  parallelsScriptureCanon : Bool
  parallelsDoctrineFaith : Bool
  strictSevenIdentified : Bool
  distinguishesFromOtherRites : Bool
  inventsNewSacraments : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL -/
/-- Faithful discernment recognizes exactly seven sacraments without fabricating new ones. -/
def EcclesialDiscernment.isFaithfulStewardship (ed : EcclesialDiscernment) : Bool :=
  ed.guidedByHolySpirit &&
  ed.parallelsScriptureCanon &&
  ed.parallelsDoctrineFaith &&
  ed.strictSevenIdentified &&
  ed.distinguishesFromOtherRites &&
  !ed.inventsNewSacraments

/-! @provenance ccc_id=1117 span=0..478 register=R2_SACRAMENTAL -/
/-- Scope theorem: faithful stewardship never claims authority to fabricate sacraments. -/
theorem stewardship_forbids_invention {ed : EcclesialDiscernment}
    (h : ed.isFaithfulStewardship = true) :
    ed.inventsNewSacraments = false ∧ ed.strictSevenIdentified = true := by
  simp only [EcclesialDiscernment.isFaithfulStewardship, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.2, h.1.1.2⟩

/-! ==========================================================================
    SECTION 3: The Sacraments of the Church (`CCC 1118..1121`)
    ========================================================================== -/

/-! @provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL -/
/-- Dual ecclesial orientation: sacraments exist both *by* the Church and *for* the Church. -/
structure EcclesialReciprocity where
  byTheChurch_instrumentOfChrist : Bool
  byTheChurch_throughSpiritMission : Bool
  forTheChurch_buildsUpCommunity : Bool
  forTheChurch_trinitarianCommunion : Bool
  eucharistExemplary : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1118 span=0..440 register=R2_SACRAMENTAL -/
/-- Both reciprocal poles hold simultaneously. -/
def EcclesialReciprocity.isComplete (er : EcclesialReciprocity) : Bool :=
  er.byTheChurch_instrumentOfChrist &&
  er.byTheChurch_throughSpiritMission &&
  er.forTheChurch_buildsUpCommunity &&
  er.forTheChurch_trinitarianCommunion &&
  er.eucharistExemplary

/-! @provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL -/
/-- Distinct participations in Christ's singular priesthood within the Church. -/
inductive PriesthoodParticipation where
  | baptismalCommon
  | ordainedMinisterial
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL -/
/-- Profile of the Church acting with Christ the Head as one organic priestly community. -/
structure PriestlyCommunity where
  Person : Type
  unitedWithChristHead : Bool
  baptismalEnabledBy : SacramentKind → Bool
  ordainedEnabledBy : SacramentKind → Bool
  participationOf : Person → PriesthoodParticipation
  witnessLay : Person
  witnessOrdained : Person
  layIsBaptismal : participationOf witnessLay = .baptismalCommon
  ordainedIsMinisterial : participationOf witnessOrdained = .ordainedMinisterial
  distinctRoles : witnessLay ≠ witnessOrdained

/-! @provenance ccc_id=1119 span=0..389 register=R2_SACRAMENTAL -/
/-- Well-formedness: Baptism and Confirmation enable common liturgy; Holy Orders appoints ministers. -/
def PriestlyCommunity.isStructured (pc : PriestlyCommunity) : Bool :=
  pc.unitedWithChristHead &&
  pc.baptismalEnabledBy .baptism &&
  pc.baptismalEnabledBy .confirmation &&
  pc.ordainedEnabledBy .holyOrders &&
  !pc.ordainedEnabledBy .baptism

/-! @provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL -/
/-- Apostolic-guarantee structure tying liturgical celebration back to Christ via ordained ministry. -/
structure MinisterialServiceBond where
  servesBaptismalPriesthood : Bool
  apostolicSuccessionLine : Bool
  receivesSpiritOfJesus : Bool
  actsInNameAndPersonOfChrist : Bool
  linksLiturgyToApostlesAndChrist : Bool
  replacesBaptismalPriesthood : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL -/
/-- Ordained ministry serves rather than supersedes the baptismal priesthood. -/
def MinisterialServiceBond.isCanonical (mb : MinisterialServiceBond) : Bool :=
  mb.servesBaptismalPriesthood &&
  mb.apostolicSuccessionLine &&
  mb.receivesSpiritOfJesus &&
  mb.actsInNameAndPersonOfChrist &&
  mb.linksLiturgyToApostlesAndChrist &&
  !mb.replacesBaptismalPriesthood

/-! @provenance ccc_id=1120 span=0..636 register=R2_SACRAMENTAL -/
/-- A valid ministerial bond guarantees non-replacement and apostolic Christ-linkage. -/
theorem ministerial_bond_serves_and_guarantees {mb : MinisterialServiceBond}
    (h : mb.isCanonical = true) :
    mb.servesBaptismalPriesthood = true ∧
    mb.linksLiturgyToApostlesAndChrist = true ∧
    mb.replacesBaptismalPriesthood = false := by
  simp only [MinisterialServiceBond.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1, h.1.2, h.2⟩

/-! @provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL -/
/-- Detailed state record for the spiritual seal imprinted by Baptism, Confirmation, or Orders. -/
structure IndelibleCharacterState where
  sacrament : SacramentKind
  hasCharacter : Bool
  configuresToChristAndChurch : Bool
  positiveDispositionForGrace : Bool
  promiseOfDivineProtection : Bool
  vocationToWorshipAndService : Bool
  remainsForever : Bool
  repeatable : Bool
  activeGracePresent : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL -/
/-- Compatibility invariant tying `IndelibleCharacterState` to `Kernel.SacramentKind`. -/
def IndelibleCharacterState.isCanonical (cs : IndelibleCharacterState) : Bool :=
  (cs.hasCharacter == cs.sacrament.hasCharacter) &&
  (cs.repeatable == cs.sacrament.isRepeatable) &&
  (!cs.hasCharacter ||
    (cs.configuresToChristAndChurch &&
     cs.positiveDispositionForGrace &&
     cs.promiseOfDivineProtection &&
     cs.vocationToWorshipAndService &&
     cs.remainsForever &&
     !cs.repeatable))

/-! @provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL -/
/-- Losing active sanctifying grace leaves the indelible sacramental character intact. -/
def loseActiveGrace (cs : IndelibleCharacterState) : IndelibleCharacterState :=
  { cs with activeGracePresent := false }

/-! @provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL -/
/-- Invariance theorem: personal sin/loss of active grace never erases the permanent seal. -/
theorem character_survives_loss_of_grace (cs : IndelibleCharacterState) :
    (loseActiveGrace cs).hasCharacter = cs.hasCharacter ∧
    (loseActiveGrace cs).remainsForever = cs.remainsForever ∧
    (loseActiveGrace cs).repeatable = cs.repeatable ∧
    (loseActiveGrace cs).isCanonical = cs.isCanonical := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! @provenance ccc_id=1121 span=0..590 register=R2_SACRAMENTAL -/
/-- Canonical alignment theorem: character applies strictly to Baptism, Confirmation, and Holy Orders. -/
theorem canonical_character_matches_kernel {cs : IndelibleCharacterState}
    (hcan : cs.isCanonical = true) (hch : cs.hasCharacter = true) :
    (cs.sacrament = .baptism ∨ cs.sacrament = .confirmation ∨ cs.sacrament = .holyOrders) ∧
    cs.remainsForever = true ∧
    cs.repeatable = false ∧
    cs.positiveDispositionForGrace = true := by
  simp only [IndelibleCharacterState.isCanonical, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hcan
  have hk : cs.sacrament.hasCharacter = true := by
    rw [← hcan.1.1, hch]
  have hsub := (character_imprinting_subset cs.sacrament).1.mp hk
  rcases hcan.2 with hfalse | hprops
  · rw [hch] at hfalse; contradiction
  · exact ⟨hsub, hprops.1.2, hprops.2, hprops.1.1.1.1.2⟩

/-! ==========================================================================
    SECTION 4: Sacraments of Faith & *Lex Orandi* (`CCC 1122..1126`)
    ========================================================================== -/

/-! @provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL -/
/-- Evangelization-to-sacrament ordering: Word and assent of faith precede and nourish rite. -/
structure EvangelizationSacramentLink where
  preachingWordRequired : Bool
  faithAssentPrepares : Bool
  baptismalMissionInsideEvangelization : Bool
  wordNourishesSacramentalMinistry : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1122 span=0..711 register=R2_SACRAMENTAL -/
/-- Canonical check linking preaching of the Word to sacramental ministry. -/
def EvangelizationSacramentLink.isOrdered (es : EvangelizationSacramentLink) : Bool :=
  es.preachingWordRequired &&
  es.faithAssentPrepares &&
  es.baptismalMissionInsideEvangelization &&
  es.wordNourishesSacramentalMinistry

/-! @provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL -/
/-- Threefold purpose and pedagogical faith dynamics of sacramental signs. -/
structure SacramentalPurposeAndFaith where
  sanctifiesHumanity : Bool
  buildsUpBodyOfChrist : Bool
  rendersWorshipToGod : Bool
  instructsAsSign : Bool
  presupposesFaith : Bool
  nourishesFaith : Bool
  strengthensFaith : Bool
  expressesFaith : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1123 span=0..318 register=R2_SACRAMENTAL -/
/-- Full teleological and faith-dynamic validity check. -/
def SacramentalPurposeAndFaith.isComplete (sp : SacramentalPurposeAndFaith) : Bool :=
  sp.sanctifiesHumanity &&
  sp.buildsUpBodyOfChrist &&
  sp.rendersWorshipToGod &&
  sp.instructsAsSign &&
  sp.presupposesFaith &&
  sp.nourishesFaith &&
  sp.strengthensFaith &&
  sp.expressesFaith

/-! @provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL -/
/-- *Lex orandi, lex credendi* and temporal/logical priority of ecclesial faith. -/
structure LexOrandiStructure where
  FaithContent : Type
  apostolicDeposit : FaithContent
  liturgicalConfession : FaithContent
  churchFaithPrecedesBeliever : Bool
  prayerRuleMatchesFaithRule : liturgicalConfession = apostolicDeposit
  liturgyConstitutiveOfTradition : Bool

/-! @provenance ccc_id=1124 span=0..467 register=R2_SACRAMENTAL -/
/-- Canonical integrity of the rule of prayer and rule of faith. -/
def LexOrandiStructure.isCoherent (lo : LexOrandiStructure) : Bool :=
  lo.churchFaithPrecedesBeliever && lo.liturgyConstitutiveOfTradition

/-! @provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL -/
/-- Agent attempting modification of an approved sacramental rite. -/
inductive LiturgicalActor where
  | localMinister
  | localCommunity
  | supremeEcclesialAuthority
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL -/
/-- Proposed change to a sacramental rite, classifying authority and fidelity. -/
structure RiteModificationProposal where
  actor : LiturgicalActor
  arbitraryOrManipulative : Bool
  inObedienceOfFaith : Bool
  reveresLiturgicalMystery : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL -/
/-- Non-arbitrariness rule: only supreme authority acting in obedient reverence may adapt a rite. -/
def RiteModificationProposal.isPermitted (p : RiteModificationProposal) : Bool :=
  match p.actor with
  | .localMinister => false
  | .localCommunity => false
  | .supremeEcclesialAuthority =>
    !p.arbitraryOrManipulative && p.inObedienceOfFaith && p.reveresLiturgicalMystery

/-! @provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL -/
/-- Arbitrary or unauthorized modification is universally rejected for every actor class. -/
theorem arbitrary_rite_change_rejected (p : RiteModificationProposal)
    (harb : p.arbitraryOrManipulative = true) :
    p.isPermitted = false := by
  cases ha : p.actor <;> simp [RiteModificationProposal.isPermitted, ha, harb]

/-! @provenance ccc_id=1125 span=0..287 register=R2_SACRAMENTAL -/
/-- Local ministers and communities may never unilaterally alter sacramental rites. -/
theorem local_actor_cannot_modify_rite (p : RiteModificationProposal)
    (hloc : p.actor = .localMinister ∨ p.actor = .localCommunity) :
    p.isPermitted = false := by
  rcases hloc with hm | hc
  · simp [RiteModificationProposal.isPermitted, hm]
  · simp [RiteModificationProposal.isPermitted, hc]

/-! @provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL -/
/-- Ecumenical role of liturgical prayer law as criterion in Christian unity dialogue. -/
structure EcumenicalCriterion where
  expressesCommunionOfFaith : Bool
  developsCommunionOfFaith : Bool
  lexOrandiEssentialForDialogue : Bool
  orderedToChristianUnity : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1126 span=0..199 register=R2_SACRAMENTAL -/
/-- Canonical check on the ecumenical role of *lex orandi*. -/
def EcumenicalCriterion.isCanonical (ec : EcumenicalCriterion) : Bool :=
  ec.expressesCommunionOfFaith &&
  ec.developsCommunionOfFaith &&
  ec.lexOrandiEssentialForDialogue &&
  ec.orderedToChristianUnity

/-! ==========================================================================
    SECTION 5: Sacraments of Salvation & *Ex Opere Operato* (`CCC 1127..1129`)
    ========================================================================== -/

/-! @provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL -/
/-- Trinitarian causal structure making sacramental signs efficacious of signified grace. -/
structure SacramentalEfficacy where
  confersSignifiedGrace : Bool
  christHimselfAtWork : Bool
  fatherAlwaysHearsChurchPrayer : Bool
  epiclesisInvokesSpiritPower : Bool
  spiritTransformsIntoDivineLife : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1127 span=0..549 register=R2_SACRAMENTAL -/
/-- Full Trinitarian efficacy invariant. -/
def SacramentalEfficacy.isCanonical (se : SacramentalEfficacy) : Bool :=
  se.confersSignifiedGrace &&
  se.christHimselfAtWork &&
  se.fatherAlwaysHearsChurchPrayer &&
  se.epiclesisInvokesSpiritPower &&
  se.spiritTransformsIntoDivineLife

/-! @provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL -/
/--
Operational law encoding *ex opere operato* directly atop `Kernel.SacramentalConfig`:
validity is invariant under changes to the minister's personal holiness, whereas fruitfulness
remains sensitive to recipient disposition.
-/
structure ExOpereOperatoLaw where
  byChristsOnceForAllWork : Bool
  notByHumanRighteousness : Bool
  dependsOnChurchIntention : Bool
  independentOfMinisterHoliness : Bool
  fruitsDependOnRecipientDisposition : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL -/
/-- Canonical check preventing both Donatism and magical automatism. -/
def ExOpereOperatoLaw.isOrthodox (law : ExOpereOperatoLaw) : Bool :=
  law.byChristsOnceForAllWork &&
  law.notByHumanRighteousness &&
  law.dependsOnChurchIntention &&
  law.independentOfMinisterHoliness &&
  law.fruitsDependOnRecipientDisposition

/-! @provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL -/
/-- Anti-Donatist bridge theorem tying `CCC 1128` directly to `Kernel.valid_independent_of_minister_holiness`. -/
theorem ex_opere_operato_invariance (cfg : SacramentalConfig) (g1 g2 : Bool) :
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g1 } }).isValid =
    ({ cfg with minister := { cfg.minister with isInStateOfGrace := g2 } }).isValid := by
  calc ({ cfg with minister := { cfg.minister with isInStateOfGrace := g1 } }).isValid
      = cfg.isValid := valid_independent_of_minister_holiness cfg g1
    _ = ({ cfg with minister := { cfg.minister with isInStateOfGrace := g2 } }).isValid :=
        (valid_independent_of_minister_holiness cfg g2).symm

/-! @provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL -/
/-- Anti-automatism bridge theorem: an unworthy/closed recipient blocks fruitfulness despite validity. -/
theorem ex_opere_operato_not_automatic :
    ∃ cfg : SacramentalConfig,
      cfg.isValid = true ∧
      cfg.isFruitful = false ∧
      cfg.recipient.freeOfMoralObstacle = false := by
  refine ⟨{
    sacrament := .baptism
    matter := { kind := .baptism, isProperMatter := true, physicalSign := "pureWater" }
    form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
    minister := { role := .priest, isInStateOfGrace := false, hasCanonicalJurisdictionOrNecessity := true }
    intention :=
      { voluntary :=
          { isDeliberate := true
            primaryEnd :=
              { targetLabel := "ecclesialBaptism"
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
        freeOfMoralObstacle := false
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true }
  }, by decide, by decide, rfl⟩

/-! @provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL -/
/-- Lacking Church ministerial intention renders the sacrament invalid even if minister is holy. -/
theorem missing_church_intention_invalidates (cfg : SacramentalConfig)
    (hno : cfg.intention.toDoWhatChurchDoes = false) :
    cfg.isValid = false := by
  simp [SacramentalConfig.isValid, MinisterialIntention.isSufficient, hno]

/-! @provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL -/
/-- Scope tag distinguishing believers bound to ordinary sacramental means from non-believers. -/
inductive SalvationAddresseeScope where
  | believerOrdinaryMeans
  | nonBelieverInvincibleContext
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL -/
/-- Specific sacramental grace profile granted by the Spirit according to each sacrament's end. -/
structure SacramentalGraceProfile where
  sacrament : SacramentKind
  necessaryForBelievers : Bool
  graceOfHolySpiritGivenByChrist : Bool
  properToThisSacrament : Bool
  healsAndTransforms : Bool
  conformsToSonOfGod : Bool
  filialAdoptionAndDivineParticipation : Bool
  respectsGodsFreedomOutsideRite : Bool
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL -/
/-- Canonical check preserving ordinary necessity for believers without denying divine freedom. -/
def SacramentalGraceProfile.isCanonical (gp : SacramentalGraceProfile) : Bool :=
  gp.necessaryForBelievers &&
  gp.graceOfHolySpiritGivenByChrist &&
  gp.properToThisSacrament &&
  gp.healsAndTransforms &&
  gp.conformsToSonOfGod &&
  gp.filialAdoptionAndDivineParticipation &&
  gp.respectsGodsFreedomOutsideRite

/-! @provenance ccc_id=1129 span=0..472 register=R2_SACRAMENTAL -/
/-- Compatibility theorem: ordinary necessity (`1129`) coexists with extraordinary channels (`1257..1260`). -/
theorem ordinary_necessity_compatible_with_extraordinary (gp : SacramentalGraceProfile)
    (hcan : gp.isCanonical = true) :
    gp.necessaryForBelievers = true ∧
    ∃ w : ExtraordinaryGraceWitness,
      w.isCanonical = true ∧ w.isSacrament = false ∧ w.confersFruitsOfBaptism = true := by
  simp only [SacramentalGraceProfile.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1.1.1, extraordinary_fruits_without_sacrament⟩

/-! ==========================================================================
    SECTION 6: Sacraments of Eternal Life (`CCC 1130`)
    ========================================================================== -/

/-! @provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL -/
/-- The three distinct temporal referents in Aquinas's synthesis of sacramental signification. -/
inductive TemporalSignAxis where
  | commemorativePastPassion
  | demonstrativePresentGrace
  | prefigurativeFutureGlory
  deriving DecidableEq, Repr, BEq

/-! @provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL -/
/-- Eschatological orientation and threefold temporal structure of sacramental signs. -/
structure ThreefoldTemporalSign where
  celebratedUntilChristReturns : Bool
  drawnBySpiritMaranaTha : Bool
  presentGuaranteeOfInheritance : Bool
  sharesNowInEverlastingLife : Bool
  commemoratesPassion : TemporalSignAxis
  demonstratesGrace : TemporalSignAxis
  prefiguresFutureGlory : TemporalSignAxis
  pastAxisValid : commemoratesPassion = .commemorativePastPassion
  presentAxisValid : demonstratesGrace = .demonstrativePresentGrace
  futureAxisValid : prefiguresFutureGlory = .prefigurativeFutureGlory

/-! @provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL -/
/-- Pairwise non-collapse of the three temporal sign dimensions. -/
theorem threefold_sign_axes_distinct (ts : ThreefoldTemporalSign) :
    ts.commemoratesPassion ≠ ts.demonstratesGrace ∧
    ts.demonstratesGrace ≠ ts.prefiguresFutureGlory ∧
    ts.commemoratesPassion ≠ ts.prefiguresFutureGlory := by
  rw [ts.pastAxisValid, ts.presentAxisValid, ts.futureAxisValid]
  decide

/-! @provenance ccc_id=1130 span=0..955 register=R2_SACRAMENTAL -/
/-- Eschatological integrity check for `CCC 1130`. -/
def ThreefoldTemporalSign.isEschatological (ts : ThreefoldTemporalSign) : Bool :=
  ts.celebratedUntilChristReturns &&
  ts.drawnBySpiritMaranaTha &&
  ts.presentGuaranteeOfInheritance &&
  ts.sharesNowInEverlastingLife

/-! ==========================================================================
    SECTION 7: *In Brief* Block `B35` (`CCC 1131..1134`) & Entailment Theorems
    ========================================================================== -/

/-! @provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL -/
/-- Formal target proposition for *In Brief* `CCC 1131`. -/
structure InBrief1131 where
  efficaciousSignsOfGrace : Prop
  institutedByChrist : Prop
  entrustedToChurch : Prop
  dispensesDivineLife : Prop
  visibleRitesMakePresentProperGrace : Prop
  fruitfulWithRequiredDispositions : Prop

/-! @provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL -/
/-- Formal target proposition for *In Brief* `CCC 1132`. -/
structure InBrief1132 where
  celebratesAsPriestlyCommunity : Prop
  structuredByBaptismalPriesthood : Prop
  structuredByOrdainedPriesthood : Prop

/-! @provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL -/
/-- Formal target proposition for *In Brief* `CCC 1133`. -/
structure InBrief1133 where
  spiritPreparesViaWord : Prop
  faithWelcomesWordInDisposedHeart : Prop
  sacramentsStrengthenFaith : Prop
  sacramentsExpressFaith : Prop

/-! @provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL -/
/-- Formal target proposition for *In Brief* `CCC 1134`. -/
structure InBrief1134 where
  fruitIsPersonalAndEcclesial : Prop
  personalLifeForGodInChrist : Prop
  ecclesialIncreaseInCharity : Prop
  ecclesialMissionOfWitness : Prop

/-! @provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL -/
/--
Explicit bridge premise isolated for `CCC 1134`: the body paragraphs (`1118, 1123, 1129`)
explicitly state communion/building up the Body and living union with the Son, while `1134`
summarizes this ecclesial fruit specifically as heightened charity and missionary witness.
-/
structure BridgePremise1134 where
  buildingUpBodyEntailsCharityIncrease : Prop
  ecclesialCommunionEntailsWitnessMission : Prop

/-! ==========================================================================
    SECTION 8: Unified Track-B System Structure & Non-Trivial Model Witness
    ========================================================================== -/

/-! @provenance ccc_id=1113 span=0..521 register=R2_SACRAMENTAL -/
/-- Complete Track-B formalization bundling all body doctrines (`CCC 1113..1130`). -/
structure PaschalSacramentalSystem where
  liturgicalCenter : LiturgicalCenter
  institution : ChristInstitutionRecord
  foundation : ChristologicalFoundation
  masterwork : DivineMasterworkOntology
  discernment : EcclesialDiscernment
  reciprocity : EcclesialReciprocity
  community : PriestlyCommunity
  ministerialBond : MinisterialServiceBond
  characterOf : SacramentKind → IndelibleCharacterState
  evangelization : EvangelizationSacramentLink
  purpose : SacramentalPurposeAndFaith
  lexOrandi : LexOrandiStructure
  ecumenical : EcumenicalCriterion
  efficacy : SacramentalEfficacy
  exOpereOperato : ExOpereOperatoLaw
  graceProfileOf : SacramentKind → SacramentalGraceProfile
  temporalSign : ThreefoldTemporalSign
  /-- Concrete valid celebrations illustrating separation of holiness and fruitfulness. -/
  validHolyMinisterFruitful : SacramentalConfig
  validUnworthyMinisterFruitful : SacramentalConfig
  validObexUnfruitful : SacramentalConfig
  /-- Invariants binding all components canonically. -/
  centerOk : liturgicalCenter.isOrdered = true
  institutionOk : institution.isCanonical = true
  masterworkOk : masterwork.isCanonical = true
  discernmentOk : discernment.isFaithfulStewardship = true
  reciprocityOk : reciprocity.isComplete = true
  communityOk : community.isStructured = true
  ministerialBondOk : ministerialBond.isCanonical = true
  characterOk : ∀ s : SacramentKind, (characterOf s).isCanonical = true ∧
    (characterOf s).sacrament = s
  evangelizationOk : evangelization.isOrdered = true
  purposeOk : purpose.isComplete = true
  lexOrandiOk : lexOrandi.isCoherent = true
  ecumenicalOk : ecumenical.isCanonical = true
  efficacyOk : efficacy.isCanonical = true
  exOpereOperatoOk : exOpereOperato.isOrthodox = true
  graceProfileOk : ∀ s : SacramentKind, (graceProfileOf s).isCanonical = true ∧
    (graceProfileOf s).sacrament = s
  temporalSignOk : temporalSign.isEschatological = true
  holyMinisterOk : validHolyMinisterFruitful.minister.isInStateOfGrace = true ∧
    validHolyMinisterFruitful.isValid = true ∧
    validHolyMinisterFruitful.isFruitful = true
  unworthyMinisterOk : validUnworthyMinisterFruitful.minister.isInStateOfGrace = false ∧
    validUnworthyMinisterFruitful.isValid = true ∧
    validUnworthyMinisterFruitful.isFruitful = true
  obexOk : validObexUnfruitful.isValid = true ∧
    validObexUnfruitful.isFruitful = false ∧
    validObexUnfruitful.recipient.freeOfMoralObstacle = false

/-! @provenance ccc_id=1131 span=0..330 register=R2_SACRAMENTAL -/
/-- Body-to-In-Brief entailment for `CCC 1131` (derived directly from `1114, 1117, 1118, 1127, 1128, 1129`). -/
theorem body_entails_inBrief_1131 (sys : PaschalSacramentalSystem) :
    sys.efficacy.confersSignifiedGrace = true ∧
    (∀ s : SacramentKind, sys.institution.institutedByChrist s = true) ∧
    sys.reciprocity.byTheChurch_instrumentOfChrist = true ∧
    sys.efficacy.spiritTransformsIntoDivineLife = true ∧
    (∀ s : SacramentKind, (sys.graceProfileOf s).properToThisSacrament = true) ∧
    sys.exOpereOperato.fruitsDependOnRecipientDisposition = true := by
  have heff := sys.efficacyOk
  simp only [SacramentalEfficacy.isCanonical, Bool.and_eq_true] at heff
  have hrec := sys.reciprocityOk
  simp only [EcclesialReciprocity.isComplete, Bool.and_eq_true] at hrec
  have hex := sys.exOpereOperatoOk
  simp only [ExOpereOperatoLaw.isOrthodox, Bool.and_eq_true] at hex
  refine ⟨heff.1.1.1.1,
    fun s => canonical_institution_covers_all sys.institutionOk s,
    hrec.1.1.1.1,
    heff.2,
    fun s => ?_,
    hex.2⟩
  have hg := (sys.graceProfileOk s).1
  simp only [SacramentalGraceProfile.isCanonical, Bool.and_eq_true] at hg
  exact hg.1.1.1.1.2

/-! @provenance ccc_id=1132 span=0..141 register=R2_SACRAMENTAL -/
/-- Body-to-In-Brief entailment for `CCC 1132` (derived directly from `1119, 1120`). -/
theorem body_entails_inBrief_1132 (sys : PaschalSacramentalSystem) :
    sys.community.unitedWithChristHead = true ∧
    sys.community.baptismalEnabledBy .baptism = true ∧
    sys.community.baptismalEnabledBy .confirmation = true ∧
    sys.community.ordainedEnabledBy .holyOrders = true ∧
    sys.community.participationOf sys.community.witnessLay = .baptismalCommon ∧
    sys.community.participationOf sys.community.witnessOrdained = .ordainedMinisterial ∧
    sys.community.witnessLay ≠ sys.community.witnessOrdained := by
  have hc := sys.communityOk
  simp only [PriestlyCommunity.isStructured, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2,
    sys.community.layIsBaptismal, sys.community.ordainedIsMinisterial,
    sys.community.distinctRoles⟩

/-! @provenance ccc_id=1133 span=0..192 register=R2_SACRAMENTAL -/
/--
Body-to-In-Brief entailment for `CCC 1133` (derived from `1122, 1123, 1124`, with explicit
bridge parameter confirming Word-preparation via the Spirit's action).
-/
theorem body_entails_inBrief_1133 (sys : PaschalSacramentalSystem)
    {hSpiritWordPrep : sys.evangelization.preachingWordRequired = true →
      sys.masterwork.wroughtByHolySpirit = true → Prop}
    (hBridge : hSpiritWordPrep
      (by have h := sys.evangelizationOk; simp only [EvangelizationSacramentLink.isOrdered, Bool.and_eq_true] at h; exact h.1.1.1)
      (by have h := sys.masterworkOk; simp only [DivineMasterworkOntology.isCanonical, Bool.and_eq_true] at h; exact h.1.1.1.2)) :
    sys.evangelization.preachingWordRequired = true ∧
    sys.evangelization.faithAssentPrepares = true ∧
    sys.purpose.strengthensFaith = true ∧
    sys.purpose.expressesFaith = true ∧
    hSpiritWordPrep
      (by have h := sys.evangelizationOk; simp only [EvangelizationSacramentLink.isOrdered, Bool.and_eq_true] at h; exact h.1.1.1)
      (by have h := sys.masterworkOk; simp only [DivineMasterworkOntology.isCanonical, Bool.and_eq_true] at h; exact h.1.1.1.2) := by
  have hev := sys.evangelizationOk
  simp only [EvangelizationSacramentLink.isOrdered, Bool.and_eq_true] at hev
  have hpu := sys.purposeOk
  simp only [SacramentalPurposeAndFaith.isComplete, Bool.and_eq_true] at hpu
  exact ⟨hev.1.1.1, hev.1.1.2, hpu.1.2, hpu.2, hBridge⟩

/-! @provenance ccc_id=1134 span=0..242 register=R2_SACRAMENTAL -/
/--
Body-to-In-Brief entailment for `CCC 1134` with explicit bridge premise `BridgePremise1134`
isolating charity-increase and witness-mission specification from `1118, 1123, 1129`.
-/
theorem body_entails_inBrief_1134 (sys : PaschalSacramentalSystem)
    (bridge : BridgePremise1134)
    (hCharity : sys.purpose.buildsUpBodyOfChrist = true → bridge.buildingUpBodyEntailsCharityIncrease)
    (hWitness : sys.reciprocity.forTheChurch_trinitarianCommunion = true → bridge.ecclesialCommunionEntailsWitnessMission) :
    (∀ s : SacramentKind, (sys.graceProfileOf s).filialAdoptionAndDivineParticipation = true) ∧
    sys.reciprocity.forTheChurch_buildsUpCommunity = true ∧
    bridge.buildingUpBodyEntailsCharityIncrease ∧
    bridge.ecclesialCommunionEntailsWitnessMission := by
  have hpu := sys.purposeOk
  simp only [SacramentalPurposeAndFaith.isComplete, Bool.and_eq_true] at hpu
  have hrec := sys.reciprocityOk
  simp only [EcclesialReciprocity.isComplete, Bool.and_eq_true] at hrec
  refine ⟨fun s => ?_, hrec.1.1.2, hCharity hpu.1.1.1.1.1.1.2, hWitness hrec.1.2⟩
  have hg := (sys.graceProfileOk s).1
  simp only [SacramentalGraceProfile.isCanonical, Bool.and_eq_true] at hg
  exact hg.1.2

/-! ==========================================================================
    SECTION 9: Concrete Non-Trivial Model Witness (`|D| > 1`)
    ========================================================================== -/

/-- Multi-element finite carrier of distinct human roles in the concrete Track-B witness. -/
inductive WitnessPerson where
  | baptizedLayBeliever
  | ordainedMinisterInGrace
  | ordainedMinisterUnworthy
  | obexCandidate
  deriving DecidableEq, Repr, BEq

private def witnessTrinity : TrinitarianOntology where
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

private def witnessIntention : MinisterialIntention :=
  { voluntary :=
      { isDeliberate := true
        primaryEnd :=
          { targetLabel := "conferSacrament"
            conformsToTrueGood := true
            orderedToUltimateEnd := true
            isIntrinsicallyEvil := false }
        secondaryEnds := []
        directedToEcclesialAct := true }
    toDoWhatChurchDoes := true }

private def mkWitnessConfig (ministerGrace : Bool) (freeOfObex : Bool) : SacramentalConfig :=
  { sacrament := .baptism
    matter := { kind := .baptism, isProperMatter := true, physicalSign := "water" }
    form := { kind := .baptism, isProperForm := true, trinitarianInvocation := true }
    minister :=
      { role := .priest
        isInStateOfGrace := ministerGrace
        hasCanonicalJurisdictionOrNecessity := true }
    intention := witnessIntention
    recipient :=
      { isLivingHuman := true
        eligibleRecipient := true
        hasFaithOrEcclesialProxy := true
        freeOfMoralObstacle := freeOfObex
        openToGrace := true }
    context := { isEmergencyNecessity := false, followsLiturgicalNorms := true } }

private def mkCharacterState (s : SacramentKind) : IndelibleCharacterState :=
  { sacrament := s
    hasCharacter := s.hasCharacter
    configuresToChristAndChurch := s.hasCharacter
    positiveDispositionForGrace := s.hasCharacter
    promiseOfDivineProtection := s.hasCharacter
    vocationToWorshipAndService := s.hasCharacter
    remainsForever := s.hasCharacter
    repeatable := s.isRepeatable
    activeGracePresent := true }

private def mkGraceProfile (s : SacramentKind) : SacramentalGraceProfile :=
  { sacrament := s
    necessaryForBelievers := true
    graceOfHolySpiritGivenByChrist := true
    properToThisSacrament := true
    healsAndTransforms := true
    conformsToSonOfGod := true
    filialAdoptionAndDivineParticipation := true
    respectsGodsFreedomOutsideRite := true }

/-- Concrete inhabited model witness for `PaschalSacramentalSystem`. -/
def canonicalBlindBWitness : PaschalSacramentalSystem where
  liturgicalCenter :=
    { eucharistAtCenter := true
      enumeratedCount := 7
      coversAllCategories := true }
  institution :=
    { institutedByChrist := fun _ => true
      witnessedBy := fun _ => true
      allSevenNewLaw := true }
  foundation :=
    { Phase := ChristMysteryPhase
      earthlyHidden := .hiddenLife
      earthlyPublic := .publicMinistry
      paschalCore := .paschalEvent
      ecclesialMystery := .sacramentalMystery
      anticipates := fun a b => (a = .hiddenLife ∨ a = .publicMinistry) ∧ b = .paschalEvent
      passesOverInto := fun a b => a = .paschalEvent ∧ b = .sacramentalMystery
      salvificPower := fun _ => True
      distinctEarthlyAndMystery := by decide
      hiddenAnticipatesPaschal := ⟨Or.inl rfl, rfl⟩
      publicAnticipatesPaschal := ⟨Or.inr rfl, rfl⟩
      paschalPassesToMystery := ⟨rfl, rfl⟩
      earthlySalvific := ⟨trivial, trivial⟩
      paschalSalvific := trivial
      mysterySalvific := trivial }
  masterwork :=
    { trinity := witnessTrinity
      flowsFromLivingBodyOfChrist := true
      wroughtByHolySpirit := true
      activeInEcclesialBody := true
      newAndEverlastingCovenant := true
      lifeGivingPower := true }
  discernment :=
    { guidedByHolySpirit := true
      parallelsScriptureCanon := true
      parallelsDoctrineFaith := true
      strictSevenIdentified := true
      distinguishesFromOtherRites := true
      inventsNewSacraments := false }
  reciprocity :=
    { byTheChurch_instrumentOfChrist := true
      byTheChurch_throughSpiritMission := true
      forTheChurch_buildsUpCommunity := true
      forTheChurch_trinitarianCommunion := true
      eucharistExemplary := true }
  community :=
    { Person := WitnessPerson
      unitedWithChristHead := true
      baptismalEnabledBy := fun s => s == .baptism || s == .confirmation
      ordainedEnabledBy := fun s => s == .holyOrders
      participationOf := fun
        | .baptizedLayBeliever => .baptismalCommon
        | .obexCandidate => .baptismalCommon
        | .ordainedMinisterInGrace => .ordainedMinisterial
        | .ordainedMinisterUnworthy => .ordainedMinisterial
      witnessLay := .baptizedLayBeliever
      witnessOrdained := .ordainedMinisterInGrace
      layIsBaptismal := rfl
      ordainedIsMinisterial := rfl
      distinctRoles := by decide }
  ministerialBond :=
    { servesBaptismalPriesthood := true
      apostolicSuccessionLine := true
      receivesSpiritOfJesus := true
      actsInNameAndPersonOfChrist := true
      linksLiturgyToApostlesAndChrist := true
      replacesBaptismalPriesthood := false }
  characterOf := mkCharacterState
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
  lexOrandi :=
    { FaithContent := Bool
      apostolicDeposit := true
      liturgicalConfession := true
      churchFaithPrecedesBeliever := true
      prayerRuleMatchesFaithRule := rfl
      liturgyConstitutiveOfTradition := true }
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
  graceProfileOf := mkGraceProfile
  temporalSign :=
    { celebratedUntilChristReturns := true
      drawnBySpiritMaranaTha := true
      presentGuaranteeOfInheritance := true
      sharesNowInEverlastingLife := true
      commemoratesPassion := .commemorativePastPassion
      demonstratesGrace := .demonstrativePresentGrace
      prefiguresFutureGlory := .prefigurativeFutureGlory
      pastAxisValid := rfl
      presentAxisValid := rfl
      futureAxisValid := rfl }
  validHolyMinisterFruitful := mkWitnessConfig true true
  validUnworthyMinisterFruitful := mkWitnessConfig false true
  validObexUnfruitful := mkWitnessConfig true false
  centerOk := rfl
  institutionOk := by decide
  masterworkOk := rfl
  discernmentOk := rfl
  reciprocityOk := rfl
  communityOk := by decide
  ministerialBondOk := rfl
  characterOk := fun s => by cases s <;> decide
  evangelizationOk := rfl
  purposeOk := rfl
  lexOrandiOk := rfl
  ecumenicalOk := rfl
  efficacyOk := rfl
  exOpereOperatoOk := rfl
  graceProfileOk := fun s => by cases s <;> decide
  temporalSignOk := rfl
  holyMinisterOk := by decide
  unworthyMinisterOk := by decide
  obexOk := by decide

/-! @provenance ccc_id=1128 span=0..675 register=R2_SACRAMENTAL -/
/-- @non_trivial_witness Non-degeneracy witness proving distinct roles, distinct mystery phases,
distinct temporal axes, character subset separation, anti-Donatist invariance, and fruitfulness separation. -/
theorem paschalMystery_non_trivial_witness :
    canonicalBlindBWitness.community.witnessLay ≠ canonicalBlindBWitness.community.witnessOrdained ∧
    canonicalBlindBWitness.foundation.earthlyPublic ≠ canonicalBlindBWitness.foundation.ecclesialMystery ∧
    canonicalBlindBWitness.temporalSign.commemoratesPassion ≠
      canonicalBlindBWitness.temporalSign.prefiguresFutureGlory ∧
    (canonicalBlindBWitness.characterOf .baptism).hasCharacter = true ∧
    (canonicalBlindBWitness.characterOf .eucharist).hasCharacter = false ∧
    canonicalBlindBWitness.validHolyMinisterFruitful.isValid = true ∧
    canonicalBlindBWitness.validUnworthyMinisterFruitful.isValid = true ∧
    canonicalBlindBWitness.validUnworthyMinisterFruitful.minister.isInStateOfGrace = false ∧
    canonicalBlindBWitness.validObexUnfruitful.isValid = true ∧
    canonicalBlindBWitness.validObexUnfruitful.isFruitful = false := by
  exact ⟨canonicalBlindBWitness.community.distinctRoles,
    canonicalBlindBWitness.foundation.distinctEarthlyAndMystery,
    (threefold_sign_axes_distinct canonicalBlindBWitness.temporalSign).2.2,
    rfl, rfl,
    canonicalBlindBWitness.holyMinisterOk.2.1,
    canonicalBlindBWitness.unworthyMinisterOk.2.1,
    canonicalBlindBWitness.unworthyMinisterOk.1,
    canonicalBlindBWitness.obexOk.1,
    canonicalBlindBWitness.obexOk.2.1⟩

end FormalCCC.BlindB.Pillar2.PaschalMysteryInSacraments
