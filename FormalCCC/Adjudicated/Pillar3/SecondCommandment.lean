import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar3.SecondCommandment
import FormalCCC.ImplicitPremises.Pillar3.SecondCommandment

/-!
Adjudicated canonical formalization of Cluster `P3_18_SecondCommandment`
(`CCC 2142..2167`, Tier 2 single-track independent audit,
`inBriefBlock_62` / `B62`):
- Independently audits `FormalCCC.BlindA.Pillar3.SecondCommandment` against
  `data/normalized/paragraphs.jsonl`, `data/graph/structural_index.json`,
  `FormalCCC.Kernel.CreedExt`, `FormalCCC.Kernel.Sacramental`,
  `FormalCCC.Kernel.MoralLawExt`, and `FormalCCC.Kernel.Pastoral`.
- Covers all `26 / 26` paragraphs (`2142..2159` body + `2160..2167` *In Brief*;
  `R1_ONTOLOGY=3, R2_SACRAMENTAL=2, R3_DEONTIC=15, R4_PASTORAL=6`).
- Hardens Track A (`DIV-P3-1801 .. DIV-P3-1806`):
  1. Separates unconstrained `CanonicalSecondCommandmentModel : Type 1` from
     frozen `CanonicalSecondCommandmentBody : Prop` for upfront
     counterfeit-satisfiability (`M_heretic` without `Body`).
  2. Promotes all six `B62` bridge premises into cataloged `implicit-premise`
     structures (`IP-2300 .. IP-2305`) with non-redundancy countermodels.
  3. Anchors all six `R4_PASTORAL` paragraphs (`2143, 2144, 2145, 2157, 2160, 2166`)
     without vacuous `True` theorems.
  4. Verifies all `26` `secondaryRegisters` entries and all `11` non-empty
     `marginCrossRefs` lists alongside `inBriefBlock_62`.
  5. Exposes `Ω₀`-alignable singletons, `Person`, `Act`, `toKernelAct`,
     `SacramentEvent`, `toSacramentalConfig`, and decoupled `personLedger`
     predicates for direct `= rfl` instantiation over `Ω₀` in Stage 3.
  6. Proves lossless projection into `BlindA.Pillar3.SecondCommandment`.
-/

namespace FormalCCC.Adjudicated.Pillar3.SecondCommandment

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar3.SecondCommandment

/-! ## Section 0: Re-Exported Domain Taxonomies -/

abbrev SacredSpeechTarget := FormalCCC.BlindA.Pillar3.SecondCommandment.SacredSpeechTarget
abbrev SacredSpeechUseKind := FormalCCC.BlindA.Pillar3.SecondCommandment.SacredSpeechUseKind
abbrev DivineNamePromise := FormalCCC.BlindA.Pillar3.SecondCommandment.DivineNamePromise
abbrev BlasphemyForm := FormalCCC.BlindA.Pillar3.SecondCommandment.BlasphemyForm
abbrev ImproperNonBlasphemousUse :=
  FormalCCC.BlindA.Pillar3.SecondCommandment.ImproperNonBlasphemousUse
abbrev OathKind := FormalCCC.BlindA.Pillar3.SecondCommandment.OathKind
abbrev OathContext := FormalCCC.BlindA.Pillar3.SecondCommandment.OathContext
abbrev ChristianNameKind := FormalCCC.BlindA.Pillar3.SecondCommandment.ChristianNameKind
abbrev NameDurationKind := FormalCCC.BlindA.Pillar3.SecondCommandment.NameDurationKind
abbrev SecondCommandmentPastoralAnchors :=
  FormalCCC.BlindA.Pillar3.SecondCommandment.SecondCommandmentPastoralAnchors

abbrev isProtectedSacredTarget :=
  FormalCCC.BlindA.Pillar3.SecondCommandment.isProtectedSacredTarget
abbrev isReverentSpeechUse :=
  FormalCCC.BlindA.Pillar3.SecondCommandment.isReverentSpeechUse
abbrev isLicitOath := FormalCCC.BlindA.Pillar3.SecondCommandment.isLicitOath
abbrev isFalseOath := FormalCCC.BlindA.Pillar3.SecondCommandment.isFalseOath
abbrev isPerjury := FormalCCC.BlindA.Pillar3.SecondCommandment.isPerjury
abbrev mustRefuseOath := FormalCCC.BlindA.Pillar3.SecondCommandment.mustRefuseOath
abbrev mayRefuseOath := FormalCCC.BlindA.Pillar3.SecondCommandment.mayRefuseOath

/-! ## Section 1: Cluster `B62` Alignment & Full Metadata Verification -/

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Verified cluster descriptor for `P3_18_SecondCommandment` (`CCC 2142..2167`).
-/
def adjClusterRef_P3_18 : ClusterRef :=
  { clusterId := "P3_18_SecondCommandment"
    pillar := 3
    startId := 2142
    endId := 2167
    dominantRegister := .R3_DEONTIC }

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Ordered slice of all `26` structural nodes (`CCC 2142..2167`) from `p3Chunk09`.
-/
def adjSecondCommandmentNodes : List ParagraphNode :=
  (p3Chunk09.drop 1).take 26

/--
@provenance ccc_id=2143 span=0..461 register=R4_PASTORAL
@provenance ccc_id=2144 span=0..680 register=R4_PASTORAL
@provenance ccc_id=2145 span=0..215 register=R4_PASTORAL
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Canonical bundle of all six verified `R4_PASTORAL` structural anchors in `P3_18`
(with `LiturgicalPrayerAnchor` wrappers strictly on the four with `.SCRIPTURE`
footnotes: `2143, 2145, 2160, 2166`).
-/
def adjPastoralAnchors_P3_18 : SecondCommandmentPastoralAnchors :=
  FormalCCC.BlindA.Pillar3.SecondCommandment.canonicalPastoralAnchors

/--
@provenance ccc_id=2143 span=0..461 register=R4_PASTORAL
@provenance ccc_id=2144 span=0..680 register=R4_PASTORAL
@provenance ccc_id=2145 span=0..215 register=R4_PASTORAL
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
All six `R4_PASTORAL` anchors in `P3_18` satisfy node-ID matching, span bounds,
and primary register typing without vacuous `True` theorems.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjPastoralAnchors_P3_18.anchor2143.anchor.span.cccId = 2143 ∧
    adjPastoralAnchors_P3_18.anchor2144.span.cccId = 2144 ∧
    adjPastoralAnchors_P3_18.anchor2145.anchor.span.cccId = 2145 ∧
    adjPastoralAnchors_P3_18.anchor2157.span.cccId = 2157 ∧
    adjPastoralAnchors_P3_18.anchor2160.anchor.span.cccId = 2160 ∧
    adjPastoralAnchors_P3_18.anchor2166.anchor.span.cccId = 2166 ∧
    adjPastoralAnchors_P3_18.anchor2143.anchor.span.spanEnd = 461 ∧
    adjPastoralAnchors_P3_18.anchor2144.span.spanEnd = 680 ∧
    adjPastoralAnchors_P3_18.anchor2145.anchor.span.spanEnd = 215 ∧
    adjPastoralAnchors_P3_18.anchor2157.span.spanEnd = 381 ∧
    adjPastoralAnchors_P3_18.anchor2160.anchor.span.spanEnd = 72 ∧
    adjPastoralAnchors_P3_18.anchor2166.anchor.span.spanEnd = 148 ∧
    adjPastoralAnchors_P3_18.anchor2143.anchor.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchors_P3_18.anchor2144.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchors_P3_18.anchor2145.anchor.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchors_P3_18.anchor2157.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchors_P3_18.anchor2160.anchor.node.primaryRegister = .R4_PASTORAL ∧
    adjPastoralAnchors_P3_18.anchor2166.anchor.node.primaryRegister = .R4_PASTORAL := by
  decide

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2143 span=0..461 register=R4_PASTORAL
@provenance ccc_id=2144 span=0..680 register=R4_PASTORAL
@provenance ccc_id=2145 span=0..215 register=R4_PASTORAL
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2153 span=0..601 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Full structural verification of `inBriefBlock_62` (`B62`), exact `26`-node IDs
(`2142..2167`), primary register counts (`3 R1, 2 R2, 15 R3, 6 R4`), all `26`
`secondaryRegisters`, and all `11` non-empty `marginCrossRefs` lists.
-/
theorem adjudicated_inBriefBlock_B62_aligned :
    adjClusterRef_P3_18.isValid = true ∧
    inBriefBlock_62.blockId = "B62" ∧
    inBriefBlock_62.pillar = 3 ∧
    blockValid inBriefBlock_62 = true ∧
    inBriefBlock_62.isCrossArticle = false ∧
    inBriefBlock_62.bodyIds = List.range' 2142 18 ∧
    inBriefBlock_62.inBriefIds = List.range' 2160 8 ∧
    adjSecondCommandmentNodes.length = 26 ∧
    adjSecondCommandmentNodes.map (·.cccId) = List.range' 2142 26 ∧
    adjSecondCommandmentNodes.all nodeValid = true ∧
    adjSecondCommandmentNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 3 ∧
    adjSecondCommandmentNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 2 ∧
    adjSecondCommandmentNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 15 ∧
    adjSecondCommandmentNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 6 ∧
    (p3Chunk09[1]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[2]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[3]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[4]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[5]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[6]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[7]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[8]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[9]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[10]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[11]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[12]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[13]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[14]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[15]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[16]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[17]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[18]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk09[19]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[20]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[21]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[22]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[23]'(by decide)).secondaryRegisters = [] ∧
    (p3Chunk09[24]'(by decide)).secondaryRegisters = [.R3_DEONTIC] ∧
    (p3Chunk09[25]'(by decide)).secondaryRegisters = [.R2_SACRAMENTAL] ∧
    (p3Chunk09[26]'(by decide)).secondaryRegisters = [.R4_PASTORAL] ∧
    (p3Chunk09[1]'(by decide)).marginCrossRefs = [2807, 2808, 2809, 2810, 2811, 2812, 2813, 2814, 2815] ∧
    (p3Chunk09[2]'(by decide)).marginCrossRefs = [203, 435] ∧
    (p3Chunk09[4]'(by decide)).marginCrossRefs = [2472, 427] ∧
    (p3Chunk09[6]'(by decide)).marginCrossRefs = [2101] ∧
    (p3Chunk09[7]'(by decide)).marginCrossRefs = [1756] ∧
    (p3Chunk09[10]'(by decide)).marginCrossRefs = [215] ∧
    (p3Chunk09[11]'(by decide)).marginCrossRefs = [1756, 2476] ∧
    (p3Chunk09[12]'(by decide)).marginCrossRefs = [2466] ∧
    (p3Chunk09[14]'(by decide)).marginCrossRefs = [1903] ∧
    (p3Chunk09[15]'(by decide)).marginCrossRefs = [1267, 232] ∧
    (p3Chunk09[16]'(by decide)).marginCrossRefs = [1235, 1668] := by
  decide

/-! ## Section 2: Unconstrained Canonical Model (`Ω₀`-Compatible) -/

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2153 span=0..601 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Unconstrained carrier model for `P3_18_SecondCommandment`. Contains NO doctrinal
`Prop` proof fields locking body claims so Stage 3 mutant refutations can build
explicit counterfeit `M_heretic` instances without `CanonicalSecondCommandmentBody`.
Every singleton and carrier type aligns directly with `Ω₀` by `= rfl`.
-/
structure CanonicalSecondCommandmentModel : Type 1 where
  -- Shared `Ω₀` ontological & moral-law singletons
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  life : SupernaturalLife
  virtueHabit : VirtueHabit
  sinGravity : SinGravity
  lawHierarchy : LawHierarchy
  moralPreceptPolarity : MoralPreceptPolarity
  -- Shared `Ω₀` carriers & decoupled `personLedger` predicates
  Person : Type
  firstPerson : Person
  secondPerson : Person
  personIsChild : Person → Bool
  personIsLiving : Person → Bool
  personIsBaptized : Person → Bool
  personHasSanctifyingGrace : Person → Bool
  personHasIndelibleBaptismalCharacter : Person → Bool
  Act : Type
  toKernelAct : Act → MoralAct
  blasphemyAct : Act
  SacramentEvent : Type
  toSacramentalConfig : SacramentEvent → SacramentalConfig
  baptismEvent : SacramentEvent
  -- 2142, 2146: Sacred speech duty & protected targets
  belongsToVirtueOfReligion : Bool
  governsSacredSpeech : Bool
  enjoinsRespectForDivineName : Bool
  forbidsImproperUseOfHolyNames : Bool
  protectedTargets : List SacredSpeechTarget
  -- 2147: Promise in God's name
  samplePromise : DivineNamePromise
  -- 2148: Blasphemy evaluation (unconstrained)
  blasphemyForm : BlasphemyForm
  blasphemyTarget : SacredSpeechTarget
  blasphemyInwardOrOutward : Bool
  blasphemyIsGraveMatter : Bool
  blasphemyProvokesRepudiation : Bool
  -- 2149: Improper non-blasphemous misuse (unconstrained)
  nonBlasphemousUse : ImproperNonBlasphemousUse
  -- 2150..2155: Oath doctrine (unconstrained)
  forbidsFalseOaths : Bool
  godIsNormOfAllTruth : Bool
  falseOathCallsGodToWitnessLie : Bool
  perjuryIsGraveOffense : Bool
  lordIsAlwaysFaithfulToPromises : Bool
  evilDeedOathContraryToHoliness : Bool
  sermonOnMountTeachesDiscretion : Bool
  everySpeechWitnessesOrMocksPresence : Bool
  traditionPermitsGraveCourtOath : Bool
  requiresTruthJudgmentJustice : Bool
  forbidsTrivialUse : Bool
  allowsRefusalOfIllegitimateAuthority : Bool
  mandatesRefusalAgainstDignityOrCommunion : Bool
  -- 2156: Baptismal naming (unconstrained)
  baptismalNameKind : ChristianNameKind
  sanctifiesRecipientByLordsName : Bool
  receivedInChurch : Bool
  patronModelOfCharity : Bool
  patronIntercessionAssured : Bool
  parentsSponsorsPastorPreventForeignName : Bool
  -- 2158..2159: Personal name ontology (unconstrained)
  nameOf : Person → String
  calledByGod : Person → Prop
  nameIsSacred : Bool
  nameIsIconOfPerson : Bool
  demandsRespectAsDignitySign : Bool
  nameDuration : NameDurationKind
  markedWithGodsNameInKingdom : Bool
  uniqueNewNameKnownToRecipient : Bool
  -- Unconstrained `B62` bridge targets (NOT locked in Body)
  lordNameIsHolySummary : Bool
  blasphemyUnifiedFourNamesSummary : Bool
  perjuryGraveAgainstFaithfulLordSummary : Bool
  creatorOrCreatureOathUniformSummary : Bool
  ensuresPositiveChristianNameSummary : Bool
  signOfCrossSummaryFraming : Bool

/-! ## Section 3: Frozen Canonical Body Constraints (`CCC 2142..2159`) -/

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2153 span=0..601 register=R3_DEONTIC
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Frozen doctrinal body constraints covering every literal assertion of `CCC 2142..2159`
plus Kernel canonicity and `Ω₀`-compatible carrier non-degeneracy. The six `B62`
summary extension flags (`lordNameIsHolySummary`,
`blasphemyUnifiedFourNamesSummary`, `perjuryGraveAgainstFaithfulLordSummary`,
`creatorOrCreatureOathUniformSummary`, `ensuresPositiveChristianNameSummary`,
`signOfCrossSummaryFraming`) remain deliberately unconstrained here.
-/
structure CanonicalSecondCommandmentBody (M : CanonicalSecondCommandmentModel) : Prop where
  -- Kernel & singleton coherence
  virtueHabitCanonical : M.virtueHabit.isCanonical = true
  virtueHabitMatchesLife : M.virtueHabit.rootedInSupernaturalLife = M.life
  sinGravityCanonical : M.sinGravity.isCanonical = true
  lawHierarchyCanonical : M.lawHierarchy.isCanonical = true
  preceptPolarityCanonical : M.moralPreceptPolarity.isCanonical = true
  -- Non-degenerate human person & name domain
  distinctPersons : M.firstPerson ≠ M.secondPerson
  distinctNames : M.nameOf M.firstPerson ≠ M.nameOf M.secondPerson
  -- 2142, 2146: Virtue of religion & protected sacred speech targets
  h2142_duty :
    M.belongsToVirtueOfReligion = true ∧
    M.governsSacredSpeech = true ∧
    M.enjoinsRespectForDivineName = true
  h2146_protectedTargets :
    M.forbidsImproperUseOfHolyNames = true ∧
    M.protectedTargets.contains .divineName = true ∧
    M.protectedTargets.contains .jesusChristName = true ∧
    M.protectedTargets.contains .virginMaryName = true ∧
    M.protectedTargets.contains .saintName = true ∧
    M.protectedTargets.contains .churchAndSacredThings = true
  -- 2147: Promise invoking divine honor & fidelity
  h2147_promise :
    M.samplePromise.engagesDivineHonorAndFidelity = true ∧
    M.samplePromise.engagesDivineTruthAndAuthority = true
  -- 2148: Blasphemy is grave by nature and objectively evil
  h2148_blasphemy :
    isProtectedSacredTarget M.blasphemyTarget = true ∧
    M.blasphemyInwardOrOutward = true ∧
    M.blasphemyIsGraveMatter = true ∧
    (M.toKernelAct M.blasphemyAct).isDeliberate = true ∧
    (M.toKernelAct M.blasphemyAct).object.isIntrinsicallyDisordered = true
  -- 2149: Improper non-blasphemous misuse & prohibition of magic
  h2149_nonBlasphemous :
    M.nonBlasphemousUse.isCanonical = true
  -- 2150..2155: Oaths, truthfulness, perjury, civil limits
  h2150_h2151_oathTruth :
    M.forbidsFalseOaths = true ∧
    M.godIsNormOfAllTruth = true ∧
    M.falseOathCallsGodToWitnessLie = true
  h2152_perjury :
    M.perjuryIsGraveOffense = true ∧
    M.lordIsAlwaysFaithfulToPromises = true ∧
    M.evilDeedOathContraryToHoliness = true
  h2153_h2154_discretionAndTradition :
    M.sermonOnMountTeachesDiscretion = true ∧
    M.everySpeechWitnessesOrMocksPresence = true ∧
    M.traditionPermitsGraveCourtOath = true ∧
    M.requiresTruthJudgmentJustice = true
  h2155_trivialAndRefusal :
    M.forbidsTrivialUse = true ∧
    M.allowsRefusalOfIllegitimateAuthority = true ∧
    M.mandatesRefusalAgainstDignityOrCommunion = true
  -- 2156: Valid Trinitarian baptism & Christian naming
  h2156_baptismalNaming :
    (M.toSacramentalConfig M.baptismEvent).sacrament = .baptism ∧
    (M.toSacramentalConfig M.baptismEvent).isValid = true ∧
    (M.toSacramentalConfig M.baptismEvent).form.trinitarianInvocation = true ∧
    M.baptismalNameKind.isChristianFitting = true ∧
    M.sanctifiesRecipientByLordsName = true ∧
    M.receivedInChurch = true ∧
    M.patronModelOfCharity = true ∧
    M.patronIntercessionAssured = true ∧
    M.parentsSponsorsPastorPreventForeignName = true
  -- 2158..2159: Personal name dignity & eschatological permanence
  h2158_personalName :
    (∀ p : M.Person, M.calledByGod p) ∧
    M.nameIsSacred = true ∧
    M.nameIsIconOfPerson = true ∧
    M.demandsRespectAsDignitySign = true
  h2159_eternalName :
    M.nameDuration = .eternalInKingdom ∧
    M.markedWithGodsNameInKingdom = true ∧
    M.uniqueNewNameKnownToRecipient = true
  -- Decoupled `personLedger` invariant: baptismal character never implies grace
  baptismalCharacterImpliesBaptized :
    ∀ p : M.Person, M.personHasIndelibleBaptismalCharacter p = true →
      M.personIsBaptized p = true

/-! ## Section 4: Frozen *In Brief* `B62` Predicates (`CCC 2160..2167`) -/

/-- @provenance ccc_id=2160 span=0..72 register=R4_PASTORAL -/
structure InBrief2160 (M : CanonicalSecondCommandmentModel) : Prop where
  doxologyNodeId : adjPastoralAnchors_P3_18.anchor2160.anchor.node.cccId = 2160
  doxologyRegister : adjPastoralAnchors_P3_18.anchor2160.anchor.node.primaryRegister = .R4_PASTORAL

/-- @provenance ccc_id=2161 span=0..89 register=R3_DEONTIC -/
structure InBrief2161_Core (M : CanonicalSecondCommandmentModel) : Prop where
  enjoinsRespect : M.enjoinsRespectForDivineName = true

/-- @provenance ccc_id=2161 span=0..89 register=R3_DEONTIC -/
structure InBrief2161_Full (M : CanonicalSecondCommandmentModel) : Prop
    extends InBrief2161_Core M where
  lordNameIsHoly : M.lordNameIsHolySummary = true

/-- @provenance ccc_id=2162 span=0..181 register=R3_DEONTIC -/
structure InBrief2162_Core (M : CanonicalSecondCommandmentModel) : Prop where
  forbidsImproperUse : M.forbidsImproperUseOfHolyNames = true
  protectsFourNames :
    M.protectedTargets.contains .divineName = true ∧
    M.protectedTargets.contains .jesusChristName = true ∧
    M.protectedTargets.contains .virginMaryName = true ∧
    M.protectedTargets.contains .saintName = true

/-- @provenance ccc_id=2162 span=0..181 register=R3_DEONTIC -/
structure InBrief2162_Full (M : CanonicalSecondCommandmentModel) : Prop
    extends InBrief2162_Core M where
  blasphemyUnifiedFourNames : M.blasphemyUnifiedFourNamesSummary = true

/-- @provenance ccc_id=2163 span=0..131 register=R3_DEONTIC -/
structure InBrief2163_Core (M : CanonicalSecondCommandmentModel) : Prop where
  falseOathCallsGodToWitnessLie : M.falseOathCallsGodToWitnessLie = true
  perjuryIsGraveOffense : M.perjuryIsGraveOffense = true
  lordAlwaysFaithful : M.lordIsAlwaysFaithfulToPromises = true

/-- @provenance ccc_id=2163 span=0..131 register=R3_DEONTIC -/
structure InBrief2163_Full (M : CanonicalSecondCommandmentModel) : Prop
    extends InBrief2163_Core M where
  perjuryGraveAgainstFaithfulLord : M.perjuryGraveAgainstFaithfulLordSummary = true

/-- @provenance ccc_id=2164 span=0..158 register=R3_DEONTIC -/
structure InBrief2164_Core (M : CanonicalSecondCommandmentModel) : Prop where
  requiresTruthJudgmentJustice : M.requiresTruthJudgmentJustice = true
  forbidsTrivialUse : M.forbidsTrivialUse = true

/-- @provenance ccc_id=2164 span=0..158 register=R3_DEONTIC -/
structure InBrief2164_Full (M : CanonicalSecondCommandmentModel) : Prop
    extends InBrief2164_Core M where
  creatorOrCreatureUniform : M.creatorOrCreatureOathUniformSummary = true

/-- @provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL -/
structure InBrief2165_Core (M : CanonicalSecondCommandmentModel) : Prop where
  receivedInChurch : M.receivedInChurch = true
  preventsForeignName : M.parentsSponsorsPastorPreventForeignName = true
  patronModelOfCharity : M.patronModelOfCharity = true
  patronIntercessionAssured : M.patronIntercessionAssured = true

/-- @provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL -/
structure InBrief2165_Full (M : CanonicalSecondCommandmentModel) : Prop
    extends InBrief2165_Core M where
  ensuresPositiveChristianName : M.ensuresPositiveChristianNameSummary = true

/-- @provenance ccc_id=2166 span=0..148 register=R4_PASTORAL -/
structure InBrief2166_Core (M : CanonicalSecondCommandmentModel) : Prop where
  signOfCrossNodeId : adjPastoralAnchors_P3_18.anchor2166.anchor.node.cccId = 2166
  trinitarianBaptismForm :
    (M.toSacramentalConfig M.baptismEvent).form.trinitarianInvocation = true

/-- @provenance ccc_id=2166 span=0..148 register=R4_PASTORAL -/
structure InBrief2166_Full (M : CanonicalSecondCommandmentModel) : Prop
    extends InBrief2166_Core M where
  signOfCrossSummaryFraming : M.signOfCrossSummaryFraming = true

/-- @provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY -/
structure InBrief2167 (M : CanonicalSecondCommandmentModel) : Prop where
  allCalledByName : ∀ p : M.Person, M.calledByGod p

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Joint *In Brief* `B62` summary predicate bundle (`CCC 2160..2167`).
-/
structure SecondCommandmentInBriefPredicates (M : CanonicalSecondCommandmentModel) : Prop where
  ib2160 : InBrief2160 M
  ib2161 : InBrief2161_Full M
  ib2162 : InBrief2162_Full M
  ib2163 : InBrief2163_Full M
  ib2164 : InBrief2164_Full M
  ib2165 : InBrief2165_Full M
  ib2166 : InBrief2166_Full M
  ib2167 : InBrief2167 M

/-! ## Section 5: Direct & `IP`-Bridged `B62` Entailment Theorems -/

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
Direct pastoral anchor verification for `CCC 2160`.
-/
theorem body_directly_entails_inBrief2160
    (M : CanonicalSecondCommandmentModel) (_hB : CanonicalSecondCommandmentBody M) :
    InBrief2160 M :=
  { doxologyNodeId := adjPastoralAnchors_P3_18.id2160
    doxologyRegister := rfl }

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
Direct core of `CCC 2161` from `CCC 2142`.
-/
theorem body_directly_entails_inBrief2161_core
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    InBrief2161_Core M :=
  { enjoinsRespect := hB.h2142_duty.2.2 }

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2149 span=0..329 register=R3_DEONTIC
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
Full `CCC 2161` derived explicitly via `IP-2300`.
-/
theorem body_entails_inBrief2161
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hip2300 : IP2300_RespectImpliesHolinessBridge
      (M.enjoinsRespectForDivineName = true)
      (M.nonBlasphemousUse.holinessRequiresVenerationAndFear = true)
      (M.lordNameIsHolySummary = true)) :
    InBrief2161_Full M :=
  have hnb := FormalCCC.BlindA.Pillar3.SecondCommandment.non_blasphemous_misuse_remains_improper
    M.nonBlasphemousUse hB.h2149_nonBlasphemous
  { toInBrief2161_Core := body_directly_entails_inBrief2161_core M hB
    lordNameIsHoly := hip2300.respectAndVenerationAffirmHoliness hB.h2142_duty.2.2 hnb.2.2.2.2 }

/--
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
Direct core of `CCC 2162` from `CCC 2146`.
-/
theorem body_directly_entails_inBrief2162_core
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    InBrief2162_Core M :=
  { forbidsImproperUse := hB.h2146_protectedTargets.1
    protectsFourNames :=
      ⟨hB.h2146_protectedTargets.2.1,
       hB.h2146_protectedTargets.2.2.1,
       hB.h2146_protectedTargets.2.2.2.1,
       hB.h2146_protectedTargets.2.2.2.2.1⟩ }

/--
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
Full `CCC 2162` derived explicitly via `IP-2301`.
-/
theorem body_entails_inBrief2162
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hip2301 : IP2301_BlasphemyUnifiedOffensiveUseBridge
      (M.protectedTargets.contains .divineName = true ∧
       M.protectedTargets.contains .jesusChristName = true ∧
       M.protectedTargets.contains .virginMaryName = true ∧
       M.protectedTargets.contains .saintName = true)
      (M.blasphemyIsGraveMatter = true)
      (M.blasphemyUnifiedFourNamesSummary = true)) :
    InBrief2162_Full M :=
  let hcore := body_directly_entails_inBrief2162_core M hB
  { toInBrief2162_Core := hcore
    blasphemyUnifiedFourNames :=
      hip2301.unifyImproperUseAndBlasphemyTargets hcore.protectsFourNames hB.h2148_blasphemy.2.2.1 }

/--
@provenance ccc_id=2150 span=0..309 register=R3_DEONTIC
@provenance ccc_id=2151 span=0..336 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
Direct core of `CCC 2163` from `CCC 2150..2152`.
-/
theorem body_directly_entails_inBrief2163_core
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    InBrief2163_Core M :=
  { falseOathCallsGodToWitnessLie := hB.h2150_h2151_oathTruth.2.2
    perjuryIsGraveOffense := hB.h2152_perjury.1
    lordAlwaysFaithful := hB.h2152_perjury.2.1 }

/--
@provenance ccc_id=2147 span=0..231 register=R3_DEONTIC
@provenance ccc_id=2152 span=0..304 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
Full `CCC 2163` derived explicitly via `IP-2302`.
-/
theorem body_entails_inBrief2163
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hip2302 : IP2302_PerjuryAgainstFaithfulLordBridge
      (M.samplePromise.engagesDivineHonorAndFidelity = true)
      (M.perjuryIsGraveOffense = true)
      (M.perjuryGraveAgainstFaithfulLordSummary = true)) :
    InBrief2163_Full M :=
  { toInBrief2163_Core := body_directly_entails_inBrief2163_core M hB
    perjuryGraveAgainstFaithfulLord :=
      hip2302.perjuryOffendsDivineFidelity hB.h2147_promise.1 hB.h2152_perjury.1 }

/--
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
Direct core of `CCC 2164` from `CCC 2154..2155`.
-/
theorem body_directly_entails_inBrief2164_core
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    InBrief2164_Core M :=
  { requiresTruthJudgmentJustice := hB.h2153_h2154_discretionAndTradition.2.2.2
    forbidsTrivialUse := hB.h2155_trivialAndRefusal.1 }

/--
@provenance ccc_id=2154 span=0..294 register=R3_DEONTIC
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
Full `CCC 2164` derived explicitly via `IP-2303`.
-/
theorem body_entails_inBrief2164
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hip2303 : IP2303_CreatorOrCreatureOathUniformityBridge
      (M.requiresTruthJudgmentJustice = true ∧ M.forbidsTrivialUse = true)
      (M.creatorOrCreatureOathUniformSummary = true)) :
    InBrief2164_Full M :=
  { toInBrief2164_Core := body_directly_entails_inBrief2164_core M hB
    creatorOrCreatureUniform :=
      hip2303.extendOathConditionsToCreatures
        ⟨hB.h2153_h2154_discretionAndTradition.2.2.2, hB.h2155_trivialAndRefusal.1⟩ }

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
Direct core of `CCC 2165` from `CCC 2156`.
-/
theorem body_directly_entails_inBrief2165_core
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    InBrief2165_Core M :=
  { receivedInChurch := hB.h2156_baptismalNaming.2.2.2.2.2.1
    preventsForeignName := hB.h2156_baptismalNaming.2.2.2.2.2.2.2.2
    patronModelOfCharity := hB.h2156_baptismalNaming.2.2.2.2.2.2.1
    patronIntercessionAssured := hB.h2156_baptismalNaming.2.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
Full `CCC 2165` derived explicitly via `IP-2304`.
-/
theorem body_entails_inBrief2165
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hip2304 : IP2304_NonForeignNameIsChristianNameBridge
      (M.parentsSponsorsPastorPreventForeignName = true)
      (M.ensuresPositiveChristianNameSummary = true)) :
    InBrief2165_Full M :=
  { toInBrief2165_Core := body_directly_entails_inBrief2165_core M hB
    ensuresPositiveChristianName :=
      hip2304.negativeExclusionYieldsPositiveChristianName
        hB.h2156_baptismalNaming.2.2.2.2.2.2.2.2 }

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Direct core of `CCC 2166` anchoring Sign of the Cross and Trinitarian form.
-/
theorem body_directly_entails_inBrief2166_core
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    InBrief2166_Core M :=
  { signOfCrossNodeId := adjPastoralAnchors_P3_18.id2166
    trinitarianBaptismForm := hB.h2156_baptismalNaming.2.2.1 }

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
@provenance ccc_id=2157 span=0..381 register=R4_PASTORAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
Full `CCC 2166` derived explicitly via `IP-2305`.
-/
theorem body_entails_inBrief2166
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hip2305 : IP2305_SignOfCrossFormulaCrossRegisterBridge
      ((M.toSacramentalConfig M.baptismEvent).form.trinitarianInvocation = true)
      (adjPastoralAnchors_P3_18.anchor2157.node.cccId = 2157)
      (M.signOfCrossSummaryFraming = true)) :
    InBrief2166_Full M :=
  { toInBrief2166_Core := body_directly_entails_inBrief2166_core M hB
    signOfCrossSummaryFraming :=
      hip2305.promoteSignOfCrossToSummary
        hB.h2156_baptismalNaming.2.2.1
        adjPastoralAnchors_P3_18.id2157 }

/--
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Direct zero-bridge entailment of `CCC 2167` from `CCC 2158`.
-/
theorem body_directly_entails_inBrief2167
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    InBrief2167 M :=
  { allCalledByName := hB.h2158_personalName.1 }

/--
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2162 span=0..181 register=R3_DEONTIC
@provenance ccc_id=2163 span=0..131 register=R3_DEONTIC
@provenance ccc_id=2164 span=0..158 register=R3_DEONTIC
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
@provenance ccc_id=2166 span=0..148 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Joint entailment of all *In Brief* `B62` propositions (`2160..2167`) under
explicit cataloged premises `IP-2300 .. IP-2305`.
-/
theorem body_entails_secondCommandment_inBrief
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hip2300 : IP2300_RespectImpliesHolinessBridge
      (M.enjoinsRespectForDivineName = true)
      (M.nonBlasphemousUse.holinessRequiresVenerationAndFear = true)
      (M.lordNameIsHolySummary = true))
    (hip2301 : IP2301_BlasphemyUnifiedOffensiveUseBridge
      (M.protectedTargets.contains .divineName = true ∧
       M.protectedTargets.contains .jesusChristName = true ∧
       M.protectedTargets.contains .virginMaryName = true ∧
       M.protectedTargets.contains .saintName = true)
      (M.blasphemyIsGraveMatter = true)
      (M.blasphemyUnifiedFourNamesSummary = true))
    (hip2302 : IP2302_PerjuryAgainstFaithfulLordBridge
      (M.samplePromise.engagesDivineHonorAndFidelity = true)
      (M.perjuryIsGraveOffense = true)
      (M.perjuryGraveAgainstFaithfulLordSummary = true))
    (hip2303 : IP2303_CreatorOrCreatureOathUniformityBridge
      (M.requiresTruthJudgmentJustice = true ∧ M.forbidsTrivialUse = true)
      (M.creatorOrCreatureOathUniformSummary = true))
    (hip2304 : IP2304_NonForeignNameIsChristianNameBridge
      (M.parentsSponsorsPastorPreventForeignName = true)
      (M.ensuresPositiveChristianNameSummary = true))
    (hip2305 : IP2305_SignOfCrossFormulaCrossRegisterBridge
      ((M.toSacramentalConfig M.baptismEvent).form.trinitarianInvocation = true)
      (adjPastoralAnchors_P3_18.anchor2157.node.cccId = 2157)
      (M.signOfCrossSummaryFraming = true)) :
    SecondCommandmentInBriefPredicates M :=
  { ib2160 := body_directly_entails_inBrief2160 M hB
    ib2161 := body_entails_inBrief2161 M hB hip2300
    ib2162 := body_entails_inBrief2162 M hB hip2301
    ib2163 := body_entails_inBrief2163 M hB hip2302
    ib2164 := body_entails_inBrief2164 M hB hip2303
    ib2165 := body_entails_inBrief2165 M hB hip2304
    ib2166 := body_entails_inBrief2166 M hB hip2305
    ib2167 := body_directly_entails_inBrief2167 M hB }

/-! ## Section 6: Adjudicated Doctrinal Theorems (`CCC 2142..2159`) -/

/--
@provenance ccc_id=2148 span=0..791 register=R3_DEONTIC
Blasphemy evaluated through `M.toKernelAct M.blasphemyAct` is objectively
morally evil and grave matter classifying as mortal sin with full knowledge
and deliberate consent.
-/
theorem adjudicated_blasphemy_evil_and_mortal
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (destroysCharity : Bool) :
    (M.toKernelAct M.blasphemyAct).evaluateObjective = .morallyEvil ∧
    classifySinGravity
      { graveMatter := M.blasphemyIsGraveMatter
        fullKnowledge := true
        deliberateConsent := true
        isMoralDefect := true
        destroysCharity := destroysCharity } = .mortal := by
  refine ⟨intrinsic_evil_object_never_good _ hB.h2148_blasphemy.2.2.2.1
      hB.h2148_blasphemy.2.2.2.2, ?_⟩
  simp [classifySinGravity, hB.h2148_blasphemy.2.2.1]

/--
@provenance ccc_id=2155 span=0..405 register=R3_DEONTIC
Unjust human demands compelling an oath contrary to natural law lack binding
moral authority under `Kernel.MoralLawExt.unjust_human_law_not_morally_binding`.
-/
theorem adjudicated_unjust_oath_demand_not_binding
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (consistentWithNatural morallyBinding : Bool)
    (hlink : morallyBinding = true →
      M.lawHierarchy.humanLawBindingIffConsistentWithNatural = true →
      consistentWithNatural = true)
    (hunjust : consistentWithNatural = false) :
    M.allowsRefusalOfIllegitimateAuthority = true ∧
    M.mandatesRefusalAgainstDignityOrCommunion = true ∧
    morallyBinding = false :=
  ⟨hB.h2155_trivialAndRefusal.2.1,
   hB.h2155_trivialAndRefusal.2.2,
   unjust_human_law_not_morally_binding M.lawHierarchy hB.lawHierarchyCanonical
     consistentWithNatural morallyBinding hlink hunjust⟩

/--
@provenance ccc_id=2156 span=0..585 register=R2_SACRAMENTAL
Valid Trinitarian baptism bestowing a Christian name imprints an indelible,
non-repeatable character independently of the minister's state of grace.
-/
theorem adjudicated_baptismal_naming_character_and_ex_opere_operato
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (g : Bool) :
    (evaluateSacrament (M.toSacramentalConfig M.baptismEvent)).character.imprintsCharacter = true ∧
    (evaluateSacrament (M.toSacramentalConfig M.baptismEvent)).character.indelible = true ∧
    (evaluateSacrament (M.toSacramentalConfig M.baptismEvent)).character.nonRepeatable = true ∧
    ({ M.toSacramentalConfig M.baptismEvent with
         minister := { (M.toSacramentalConfig M.baptismEvent).minister with
           isInStateOfGrace := g } }).isValid = true ∧
    M.baptismalNameKind ≠ .foreignToChristianSentiment := by
  have hchar := valid_baptism_imprints_indelible_nonrepeatable_character
    hB.h2156_baptismalNaming.1 hB.h2156_baptismalNaming.2.1
  refine ⟨hchar.1, hchar.2.1, hchar.2.2, ?_, ?_⟩
  · rw [valid_independent_of_minister_holiness]
    exact hB.h2156_baptismalNaming.2.1
  · intro hfor
    have hfit := hB.h2156_baptismalNaming.2.2.2.1
    simp [hfor, FormalCCC.BlindA.Pillar3.SecondCommandment.ChristianNameKind.isChristianFitting] at hfit

/--
@provenance ccc_id=2158 span=0..159 register=R1_ONTOLOGY
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
Distinct human persons carry distinct sacred names enduring eternally rather
than merely temporally, and all persons in `M.Person` are called by God.
-/
theorem adjudicated_personal_names_distinct_and_eternal
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    M.firstPerson ≠ M.secondPerson ∧
    M.nameOf M.firstPerson ≠ M.nameOf M.secondPerson ∧
    (∀ p : M.Person, M.calledByGod p) ∧
    M.nameDuration = .eternalInKingdom ∧
    M.nameDuration ≠ .temporalOnly := by
  refine ⟨hB.distinctPersons, hB.distinctNames, hB.h2158_personalName.1,
    hB.h2159_eternalName.1, ?_⟩
  rw [hB.h2159_eternalName.1]
  intro h; cases h

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2146 span=0..163 register=R3_DEONTIC
Distinct cardinal vs. theological virtue orders and distinct negative vs.
positive precept polarities anchor the second commandment's dual duty.
-/
theorem adjudicated_virtue_and_polarity_separation
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    M.virtueHabit.cardinalExemplar ≠ M.virtueHabit.theologicalExemplar ∧
    M.moralPreceptPolarity.negativeSample.polarity ≠
      M.moralPreceptPolarity.positiveSample.polarity ∧
    M.enjoinsRespectForDivineName = true ∧
    M.forbidsImproperUseOfHolyNames = true ∧
    M.sinGravity.mortalSample ≠ M.sinGravity.venialSample ∧
    M.lawHierarchy.eternalLaw ≠ M.lawHierarchy.naturalLaw :=
  ⟨M.virtueHabit.distinctVirtueOrders,
   M.moralPreceptPolarity.distinctPolarities,
   hB.h2142_duty.2.2,
   hB.h2146_protectedTargets.1,
   M.sinGravity.distinctGravities,
   M.lawHierarchy.eternalNeNatural⟩

/-! ## Section 7: Lossless Projection to `BlindA.Pillar3.SecondCommandment` -/

/--
@provenance ccc_id=2142 span=0..197 register=R3_DEONTIC
@provenance ccc_id=2159 span=0..471 register=R1_ONTOLOGY
@provenance ccc_id=2160 span=0..72 register=R4_PASTORAL
@provenance ccc_id=2167 span=0..42 register=R1_ONTOLOGY
Lossless projection from the adjudicated `CanonicalSecondCommandmentModel` +
`CanonicalSecondCommandmentBody` into `BlindA`'s `SecondCommandmentArticle`.
All `B62` summary fields are transferred transparently from `M` without
smuggling unstated assumptions.
-/
def canonical_to_blindA_article
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M) :
    FormalCCC.BlindA.Pillar3.SecondCommandment.SecondCommandmentArticle :=
  { duty :=
      { virtueHabit := M.virtueHabit
        preceptPolarity := M.moralPreceptPolarity
        belongsToVirtueOfReligion := M.belongsToVirtueOfReligion
        governsSacredSpeech := M.governsSacredSpeech
        enjoinsRespectForDivineName := M.enjoinsRespectForDivineName
        lordNameIsHoly := M.lordNameIsHolySummary
        forbidsImproperUseOfHolyNames := M.forbidsImproperUseOfHolyNames
        protectedTargets := M.protectedTargets
        coversDivineName := hB.h2146_protectedTargets.2.1
        coversJesusChrist := hB.h2146_protectedTargets.2.2.1
        coversVirginMary := hB.h2146_protectedTargets.2.2.2.1
        coversSaints := hB.h2146_protectedTargets.2.2.2.2.1
        coversChurchAndSacred := hB.h2146_protectedTargets.2.2.2.2.2 }
    samplePromise := M.samplePromise
    blasphemyEval :=
      { sinGravity := M.sinGravity
        form := M.blasphemyForm
        target := M.blasphemyTarget
        targetProtected := hB.h2148_blasphemy.1
        inwardOrOutward := M.blasphemyInwardOrOutward
        isGraveMatter := M.blasphemyIsGraveMatter
        graveByNature := hB.h2148_blasphemy.2.2.1
        provokesRepudiationOfReligion := M.blasphemyProvokesRepudiation
        moralAct := M.toKernelAct M.blasphemyAct
        actIsDeliberate := hB.h2148_blasphemy.2.2.2.1
        actObjectDisordered := hB.h2148_blasphemy.2.2.2.2 }
    nonBlasphemousUse := M.nonBlasphemousUse
    oathDoctrine :=
      { creatorTruthNorm := M.creator
        sinGravity := M.sinGravity
        lawHierarchy := M.lawHierarchy
        forbidsFalseOaths := M.forbidsFalseOaths
        godIsNormOfAllTruth := M.godIsNormOfAllTruth
        falseOathCallsGodToWitnessLie := M.falseOathCallsGodToWitnessLie
        perjuryIsGraveOffense := M.perjuryIsGraveOffense
        lordIsAlwaysFaithfulToPromises := M.lordIsAlwaysFaithfulToPromises
        evilDeedOathContraryToHoliness := M.evilDeedOathContraryToHoliness
        sermonOnMountTeachesDiscretion := M.sermonOnMountTeachesDiscretion
        everySpeechWitnessesOrMocksPresence := M.everySpeechWitnessesOrMocksPresence
        traditionPermitsGraveCourtOath := M.traditionPermitsGraveCourtOath
        requiresTruthJudgmentJustice := M.requiresTruthJudgmentJustice
        forbidsTrivialUse := M.forbidsTrivialUse
        allowsRefusalOfIllegitimateAuthority := M.allowsRefusalOfIllegitimateAuthority
        mandatesRefusalAgainstDignityOrCommunion := M.mandatesRefusalAgainstDignityOrCommunion }
    baptismalNaming :=
      { cfg := M.toSacramentalConfig M.baptismEvent
        isBaptism := hB.h2156_baptismalNaming.1
        isValidSacrament := hB.h2156_baptismalNaming.2.1
        trinitarianFormula := hB.h2156_baptismalNaming.2.2.1
        nameKind := M.baptismalNameKind
        fittingName := hB.h2156_baptismalNaming.2.2.2.1
        sanctifiesRecipientByLordsName := M.sanctifiesRecipientByLordsName
        receivedInChurch := M.receivedInChurch
        patronModelOfCharity := M.patronModelOfCharity
        patronIntercessionAssured := M.patronIntercessionAssured
        parentsSponsorsPastorEnsureFittingName := M.ensuresPositiveChristianNameSummary }
    personalNameOntology :=
      { Person := M.Person
        personA := M.firstPerson
        personB := M.secondPerson
        distinctPersons := hB.distinctPersons
        nameOf := M.nameOf
        distinctNames := hB.distinctNames
        calledByGod := M.calledByGod
        allCalledByGod := hB.h2158_personalName.1
        nameIsSacred := M.nameIsSacred
        nameIsIconOfPerson := M.nameIsIconOfPerson
        demandsRespectAsDignitySign := M.demandsRespectAsDignitySign
        duration := M.nameDuration
        enduresEternally := hB.h2159_eternalName.1
        markedWithGodsNameInKingdom := M.markedWithGodsNameInKingdom
        uniqueNewNameKnownToRecipient := M.uniqueNewNameKnownToRecipient }
    pastoralAnchors := adjPastoralAnchors_P3_18
    inBrief62 :=
      { ib2160Doxology := adjPastoralAnchors_P3_18.anchor2160
        ib2160MatchesId := adjPastoralAnchors_P3_18.id2160
        ib2161EnjoinsRespect := M.enjoinsRespectForDivineName
        ib2161NameIsHoly := M.lordNameIsHolySummary
        ib2162ForbidsImproperUse := M.forbidsImproperUseOfHolyNames
        ib2162BlasphemyProtectsFourCoreTargets := M.blasphemyUnifiedFourNamesSummary
        ib2163FalseOathCallsGodToLie := M.falseOathCallsGodToWitnessLie
        ib2163PerjuryGraveAgainstFaithfulLord := M.perjuryGraveAgainstFaithfulLordSummary
        ib2164OathRequiresTruthNecessityReverence := M.creatorOrCreatureOathUniformSummary
        ib2165BaptismalNameAndPatron := M.ensuresPositiveChristianNameSummary
        ib2166SignOfCross := adjPastoralAnchors_P3_18.anchor2166
        ib2166MatchesId := adjPastoralAnchors_P3_18.id2166
        ib2167GodCallsEachByName := M.nameIsSacred }
    ib2160MatchesAnchor := rfl
    ib2166MatchesAnchor := rfl }

/--
@provenance ccc_id=2161 span=0..89 register=R3_DEONTIC
@provenance ccc_id=2165 span=0..218 register=R2_SACRAMENTAL
When the six `B62` bridge predicates hold via `SecondCommandmentInBriefPredicates`,
the projected `BlindA` article satisfies `SecondCommandmentArticle.isCanonical`.
-/
theorem canonical_to_blindA_isCanonical
    (M : CanonicalSecondCommandmentModel) (hB : CanonicalSecondCommandmentBody M)
    (hib : SecondCommandmentInBriefPredicates M) :
    (canonical_to_blindA_article M hB).isCanonical = true := by
  simp [canonical_to_blindA_article,
    FormalCCC.BlindA.Pillar3.SecondCommandment.SecondCommandmentArticle.isCanonical,
    FormalCCC.BlindA.Pillar3.SecondCommandment.SecondCommandmentDuty.isCanonical,
    FormalCCC.BlindA.Pillar3.SecondCommandment.BlasphemyEvaluation.isCanonical,
    FormalCCC.BlindA.Pillar3.SecondCommandment.OathDoctrine.isCanonical,
    FormalCCC.BlindA.Pillar3.SecondCommandment.BaptismalNaming.isCanonical,
    FormalCCC.BlindA.Pillar3.SecondCommandment.PersonalNameOntology.isCanonical,
    FormalCCC.BlindA.Pillar3.SecondCommandment.InBrief62Bundle.isCanonical,
    hB.virtueHabitCanonical, hB.preceptPolarityCanonical,
    hB.sinGravityCanonical, hB.lawHierarchyCanonical,
    hB.h2142_duty, hB.h2146_protectedTargets,
    hB.h2148_blasphemy, hB.h2149_nonBlasphemous,
    hB.h2150_h2151_oathTruth, hB.h2152_perjury,
    hB.h2153_h2154_discretionAndTradition, hB.h2155_trivialAndRefusal,
    hB.h2156_baptismalNaming, hB.h2158_personalName, hB.h2159_eternalName,
    hib.ib2161.lordNameIsHoly, hib.ib2162.blasphemyUnifiedFourNames,
    hib.ib2163.perjuryGraveAgainstFaithfulLord, hib.ib2164.creatorOrCreatureUniform,
    hib.ib2165.ensuresPositiveChristianName]
  rfl

end FormalCCC.Adjudicated.Pillar3.SecondCommandment
