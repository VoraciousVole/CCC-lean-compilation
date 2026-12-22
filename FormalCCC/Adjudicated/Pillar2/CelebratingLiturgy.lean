import FormalCCC.Kernel
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap
import FormalCCC.BlindA.Pillar2.CelebratingLiturgy
import FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy

/-!
Adjudicated canonical formalization of Cluster `P2_04_CelebratingLiturgy`
(`CCC 1135..1199`, `65` paragraphs, Tier 2 R4-dominant, `inBriefBlock_36` / `B36`).

Independent audit against `data/normalized/paragraphs.jsonl`, `structural_index.json`,
`FormalCCC/Kernel/SacramentsExt.lean`, and `FormalCCC/BlindA/Pillar2/CelebratingLiturgy.lean`:
1. Verifies all `65` structural nodes (`1135..1199`), exact primary register counts
   (`3 R1_ONTOLOGY`, `14 R2_SACRAMENTAL`, `0 R3_DEONTIC`, `48 R4_PASTORAL`), exact
   secondary register counts (`19 R1_ONTOLOGY`, `14 R2_SACRAMENTAL`, `4 R3_DEONTIC`,
   `9 R4_PASTORAL`), and all `12` `LiturgicalPrayerAnchor`s backed by `SCRIPTURE` or
   `LITURGICAL` footnotes (`1137, 1138, 1147, 1161, 1165, 1166, 1167, 1168, 1179, 1182, 1184, 1186`).
2. Corrects `BlindA` on two textual findings:
   - `CCC 1138` explicitly names the Mother of God, so Mary in `1187` requires NO bridge
     premise (only naming the apostles requires `IP-1720`).
   - `CCC 1159..1161` describe venerable icons without explicitly stating Nicaea II's
     `latria` (adoration of Christ alone) vs. `dulia`/`hyperdulia` (veneration of creatures)
     split; `IP-1721` isolates that conciliar bridge instead of locking it inside the body.
   - `CCC 1193..1196, 1198..1199` add explicit conciliar/liturgical bridges captured in
     `IP-1722..IP-1728`.
3. Tightened Option B & Counterfeit-Satisfiability design:
   - Freezes `CanonicalCelebratingLiturgyModel`, `CanonicalCelebratingLiturgyBody`, and
     `CelebratingLiturgyInBriefPredicates`.
   - `CanonicalCelebratingLiturgyModel` projects all shared `Ω₀` ontological singletons
     (`trinity`, `creator`, `creature`, `analogical`, `primaryCausality`, `creationGoodness`,
     `privatio`, `humanNature`, `hypostaticUnion`, `ecclesial`, `eschatology`), exposes
     `Person` with `personHasSanctifyingGrace` (distinct from `personIsBaptized`), and keeps
     every doctrinal carrier and toggleable flag unconstrained outside `Body` so downstream
     mutants admit explicit `M_heretic` witnesses without `Body`.
4. Zero vacuous `True` theorems; zero forbidden tokens; zero verbatim CCC prose overlaps.
-/

namespace FormalCCC.Adjudicated.Pillar2.CelebratingLiturgy

open FormalCCC.Kernel
open FormalCCC.Structure
open FormalCCC.ImplicitPremises.Pillar2.CelebratingLiturgy
open FormalCCC.BlindA.Pillar2.CelebratingLiturgy
  (AssemblyOffice NonOrdainedOfficeKind CovenantSignKind WordProclamationElement
   SacredMusicCriterion SacredImageSubject ImageHonorMode AltarSymbolismAspect
   ChristusTotusHeavenlyLiturgy WholeCommunityLeitourgos BaptismalAssemblyPriesthood
   OrdainedMinisterialService NonOrdainedLiturgicalMinistries OrderedAssemblyOffices
   SacramentalSignPedagogy InseparableWordAndAction WhoCelebratesSpec WordAndActionAxis
   SacredMusicAxis SacredImagesAxis HowCelebratedSpec LiturgicalTimeAxis SacredSpaceAxis
   CelebratingLiturgySystem)

/-! ## Section 1: Cluster Reference, Block `B36` Alignment, & Register Verification -/

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Verified cluster descriptor for `P2_04_CelebratingLiturgy` (`CCC 1135..1199`).
-/
def adjClusterRef_P2_04 : ClusterRef :=
  { clusterId := "P2_04_CelebratingLiturgy"
    pillar := 2
    startId := 1135
    endId := 1199
    dominantRegister := .R4_PASTORAL }

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1166 span=0..962 register=R4_PASTORAL
@provenance ccc_id=1186 span=0..475 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Ordered slice of all `65` structural nodes (`CCC 1135..1199`) from `p2Chunk01` and `p2Chunk02`.
-/
def adjCelebratingLiturgyNodes : List ParagraphNode :=
  p2Chunk01.drop 19 ++ p2Chunk02.take 34

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL
@provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Structural alignment theorem verifying `inBriefBlock_36` (`B36`), exact `65`-node span
(`1135..1199`), exact primary register counts (`3 R1`, `14 R2`, `0 R3`, `48 R4`), exact
secondary register counts (`19 R1`, `14 R2`, `4 R3`, `9 R4`), and universal node validity.
-/
theorem adjudicated_inBriefBlock_B36_aligned :
    adjClusterRef_P2_04.isValid = true ∧
    inBriefBlock_36.blockId = "B36" ∧
    inBriefBlock_36.pillar = 2 ∧
    blockValid inBriefBlock_36 = true ∧
    inBriefBlock_36.isCrossArticle = false ∧
    inBriefBlock_36.bodyIds = List.range' 1136 51 ∧
    inBriefBlock_36.inBriefIds = List.range' 1187 13 ∧
    adjCelebratingLiturgyNodes.length = 65 ∧
    adjCelebratingLiturgyNodes.map (·.cccId) = List.range' 1135 65 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.primaryRegister == .R1_ONTOLOGY) = 3 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.primaryRegister == .R2_SACRAMENTAL) = 14 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.primaryRegister == .R3_DEONTIC) = 0 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.primaryRegister == .R4_PASTORAL) = 48 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.secondaryRegisters.contains .R1_ONTOLOGY) = 19 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.secondaryRegisters.contains .R2_SACRAMENTAL) = 14 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.secondaryRegisters.contains .R3_DEONTIC) = 4 ∧
    adjCelebratingLiturgyNodes.countP (fun n => n.secondaryRegisters.contains .R4_PASTORAL) = 9 ∧
    adjCelebratingLiturgyNodes.all nodeValid = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: All 48 `R4_PASTORAL` Structural Anchors & 12 `LiturgicalPrayerAnchor`s -/

/-- @provenance ccc_id=1135 span=0..707 register=R4_PASTORAL -/
def adjPastoralAnchor_1135 : PastoralAnchor :=
  { node := p2Chunk01[19]'(by decide), span := ⟨1135, 0, 707, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1137 span=0..518 register=R4_PASTORAL -/
def adjPastoralAnchor_1137 : PastoralAnchor :=
  { node := p2Chunk01[21]'(by decide), span := ⟨1137, 0, 518, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1138 span=0..560 register=R4_PASTORAL -/
def adjPastoralAnchor_1138 : PastoralAnchor :=
  { node := p2Chunk01[22]'(by decide), span := ⟨1138, 0, 560, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1147 span=0..290 register=R4_PASTORAL -/
def adjPastoralAnchor_1147 : PastoralAnchor :=
  { node := p2Chunk01[31]'(by decide), span := ⟨1147, 0, 290, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1149 span=0..309 register=R4_PASTORAL -/
def adjPastoralAnchor_1149 : PastoralAnchor :=
  { node := p2Chunk01[33]'(by decide), span := ⟨1149, 0, 309, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1153 span=0..509 register=R4_PASTORAL -/
def adjPastoralAnchor_1153 : PastoralAnchor :=
  { node := p2Chunk01[37]'(by decide), span := ⟨1153, 0, 509, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1154 span=0..525 register=R4_PASTORAL -/
def adjPastoralAnchor_1154 : PastoralAnchor :=
  { node := p2Chunk01[38]'(by decide), span := ⟨1154, 0, 525, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1156 span=0..646 register=R4_PASTORAL -/
def adjPastoralAnchor_1156 : PastoralAnchor :=
  { node := p2Chunk01[40]'(by decide), span := ⟨1156, 0, 646, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1157 span=0..772 register=R4_PASTORAL -/
def adjPastoralAnchor_1157 : PastoralAnchor :=
  { node := p2Chunk01[41]'(by decide), span := ⟨1157, 0, 772, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1158 span=0..583 register=R4_PASTORAL -/
def adjPastoralAnchor_1158 : PastoralAnchor :=
  { node := p2Chunk01[42]'(by decide), span := ⟨1158, 0, 583, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1159 span=0..496 register=R4_PASTORAL -/
def adjPastoralAnchor_1159 : PastoralAnchor :=
  { node := p2Chunk01[43]'(by decide), span := ⟨1159, 0, 496, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1160 span=0..602 register=R4_PASTORAL -/
def adjPastoralAnchor_1160 : PastoralAnchor :=
  { node := p2Chunk01[44]'(by decide), span := ⟨1160, 0, 602, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL -/
def adjPastoralAnchor_1161 : PastoralAnchor :=
  { node := p2Chunk01[45]'(by decide), span := ⟨1161, 0, 1206, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1162 span=0..432 register=R4_PASTORAL -/
def adjPastoralAnchor_1162 : PastoralAnchor :=
  { node := p2Chunk01[46]'(by decide), span := ⟨1162, 0, 432, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1163 span=0..724 register=R4_PASTORAL -/
def adjPastoralAnchor_1163 : PastoralAnchor :=
  { node := p2Chunk01[47]'(by decide), span := ⟨1163, 0, 724, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1164 span=0..518 register=R4_PASTORAL -/
def adjPastoralAnchor_1164 : PastoralAnchor :=
  { node := p2Chunk01[48]'(by decide), span := ⟨1164, 0, 518, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1165 span=0..724 register=R4_PASTORAL -/
def adjPastoralAnchor_1165 : PastoralAnchor :=
  { node := p2Chunk01[49]'(by decide), span := ⟨1165, 0, 724, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1166 span=0..962 register=R4_PASTORAL -/
def adjPastoralAnchor_1166 : PastoralAnchor :=
  { node := p2Chunk02[0]'(by decide), span := ⟨1166, 0, 962, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1167 span=0..775 register=R4_PASTORAL -/
def adjPastoralAnchor_1167 : PastoralAnchor :=
  { node := p2Chunk02[1]'(by decide), span := ⟨1167, 0, 775, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1168 span=0..529 register=R4_PASTORAL -/
def adjPastoralAnchor_1168 : PastoralAnchor :=
  { node := p2Chunk02[2]'(by decide), span := ⟨1168, 0, 529, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1169 span=0..440 register=R4_PASTORAL -/
def adjPastoralAnchor_1169 : PastoralAnchor :=
  { node := p2Chunk02[3]'(by decide), span := ⟨1169, 0, 440, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1170 span=0..505 register=R4_PASTORAL -/
def adjPastoralAnchor_1170 : PastoralAnchor :=
  { node := p2Chunk02[4]'(by decide), span := ⟨1170, 0, 505, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1171 span=0..315 register=R4_PASTORAL -/
def adjPastoralAnchor_1171 : PastoralAnchor :=
  { node := p2Chunk02[5]'(by decide), span := ⟨1171, 0, 315, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1172 span=0..377 register=R4_PASTORAL -/
def adjPastoralAnchor_1172 : PastoralAnchor :=
  { node := p2Chunk02[6]'(by decide), span := ⟨1172, 0, 377, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1173 span=0..333 register=R4_PASTORAL -/
def adjPastoralAnchor_1173 : PastoralAnchor :=
  { node := p2Chunk02[7]'(by decide), span := ⟨1173, 0, 333, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1174 span=0..789 register=R4_PASTORAL -/
def adjPastoralAnchor_1174 : PastoralAnchor :=
  { node := p2Chunk02[8]'(by decide), span := ⟨1174, 0, 789, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1175 span=0..764 register=R4_PASTORAL -/
def adjPastoralAnchor_1175 : PastoralAnchor :=
  { node := p2Chunk02[9]'(by decide), span := ⟨1175, 0, 764, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1176 span=0..199 register=R4_PASTORAL -/
def adjPastoralAnchor_1176 : PastoralAnchor :=
  { node := p2Chunk02[10]'(by decide), span := ⟨1176, 0, 199, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1177 span=0..649 register=R4_PASTORAL -/
def adjPastoralAnchor_1177 : PastoralAnchor :=
  { node := p2Chunk02[11]'(by decide), span := ⟨1177, 0, 649, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1178 span=0..250 register=R4_PASTORAL -/
def adjPastoralAnchor_1178 : PastoralAnchor :=
  { node := p2Chunk02[12]'(by decide), span := ⟨1178, 0, 250, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1179 span=0..511 register=R4_PASTORAL -/
def adjPastoralAnchor_1179 : PastoralAnchor :=
  { node := p2Chunk02[13]'(by decide), span := ⟨1179, 0, 511, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1180 span=0..285 register=R4_PASTORAL -/
def adjPastoralAnchor_1180 : PastoralAnchor :=
  { node := p2Chunk02[14]'(by decide), span := ⟨1180, 0, 285, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1181 span=0..490 register=R4_PASTORAL -/
def adjPastoralAnchor_1181 : PastoralAnchor :=
  { node := p2Chunk02[15]'(by decide), span := ⟨1181, 0, 490, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1182 span=0..414 register=R4_PASTORAL -/
def adjPastoralAnchor_1182 : PastoralAnchor :=
  { node := p2Chunk02[16]'(by decide), span := ⟨1182, 0, 414, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1183 span=0..517 register=R4_PASTORAL -/
def adjPastoralAnchor_1183 : PastoralAnchor :=
  { node := p2Chunk02[17]'(by decide), span := ⟨1183, 0, 517, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1184 span=0..371 register=R4_PASTORAL -/
def adjPastoralAnchor_1184 : PastoralAnchor :=
  { node := p2Chunk02[18]'(by decide), span := ⟨1184, 0, 371, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1185 span=0..558 register=R4_PASTORAL -/
def adjPastoralAnchor_1185 : PastoralAnchor :=
  { node := p2Chunk02[19]'(by decide), span := ⟨1185, 0, 558, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1186 span=0..475 register=R4_PASTORAL -/
def adjPastoralAnchor_1186 : PastoralAnchor :=
  { node := p2Chunk02[20]'(by decide), span := ⟨1186, 0, 475, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1190 span=0..182 register=R4_PASTORAL -/
def adjPastoralAnchor_1190 : PastoralAnchor :=
  { node := p2Chunk02[24]'(by decide), span := ⟨1190, 0, 182, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1191 span=0..225 register=R4_PASTORAL -/
def adjPastoralAnchor_1191 : PastoralAnchor :=
  { node := p2Chunk02[25]'(by decide), span := ⟨1191, 0, 225, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1192 span=0..308 register=R4_PASTORAL -/
def adjPastoralAnchor_1192 : PastoralAnchor :=
  { node := p2Chunk02[26]'(by decide), span := ⟨1192, 0, 308, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1193 span=0..329 register=R4_PASTORAL -/
def adjPastoralAnchor_1193 : PastoralAnchor :=
  { node := p2Chunk02[27]'(by decide), span := ⟨1193, 0, 329, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1194 span=0..230 register=R4_PASTORAL -/
def adjPastoralAnchor_1194 : PastoralAnchor :=
  { node := p2Chunk02[28]'(by decide), span := ⟨1194, 0, 230, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1195 span=0..384 register=R4_PASTORAL -/
def adjPastoralAnchor_1195 : PastoralAnchor :=
  { node := p2Chunk02[29]'(by decide), span := ⟨1195, 0, 384, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1196 span=0..332 register=R4_PASTORAL -/
def adjPastoralAnchor_1196 : PastoralAnchor :=
  { node := p2Chunk02[30]'(by decide), span := ⟨1196, 0, 332, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1197 span=0..193 register=R4_PASTORAL -/
def adjPastoralAnchor_1197 : PastoralAnchor :=
  { node := p2Chunk02[31]'(by decide), span := ⟨1197, 0, 193, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1198 span=0..223 register=R4_PASTORAL -/
def adjPastoralAnchor_1198 : PastoralAnchor :=
  { node := p2Chunk02[32]'(by decide), span := ⟨1198, 0, 223, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1199 span=0..319 register=R4_PASTORAL -/
def adjPastoralAnchor_1199 : PastoralAnchor :=
  { node := p2Chunk02[33]'(by decide), span := ⟨1199, 0, 319, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- Complete roster of all `48` adjudicated `R4_PASTORAL` structural anchors (`1135..1199`). -/
def adjudicatedPastoralAnchors : List PastoralAnchor :=
  [ adjPastoralAnchor_1135, adjPastoralAnchor_1137, adjPastoralAnchor_1138, adjPastoralAnchor_1147
  , adjPastoralAnchor_1149, adjPastoralAnchor_1153, adjPastoralAnchor_1154, adjPastoralAnchor_1156
  , adjPastoralAnchor_1157, adjPastoralAnchor_1158, adjPastoralAnchor_1159, adjPastoralAnchor_1160
  , adjPastoralAnchor_1161, adjPastoralAnchor_1162, adjPastoralAnchor_1163, adjPastoralAnchor_1164
  , adjPastoralAnchor_1165, adjPastoralAnchor_1166, adjPastoralAnchor_1167, adjPastoralAnchor_1168
  , adjPastoralAnchor_1169, adjPastoralAnchor_1170, adjPastoralAnchor_1171, adjPastoralAnchor_1172
  , adjPastoralAnchor_1173, adjPastoralAnchor_1174, adjPastoralAnchor_1175, adjPastoralAnchor_1176
  , adjPastoralAnchor_1177, adjPastoralAnchor_1178, adjPastoralAnchor_1179, adjPastoralAnchor_1180
  , adjPastoralAnchor_1181, adjPastoralAnchor_1182, adjPastoralAnchor_1183, adjPastoralAnchor_1184
  , adjPastoralAnchor_1185, adjPastoralAnchor_1186, adjPastoralAnchor_1190, adjPastoralAnchor_1191
  , adjPastoralAnchor_1192, adjPastoralAnchor_1193, adjPastoralAnchor_1194, adjPastoralAnchor_1195
  , adjPastoralAnchor_1196, adjPastoralAnchor_1197, adjPastoralAnchor_1198, adjPastoralAnchor_1199 ]

/-- @provenance ccc_id=1137 span=0..518 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1137 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1137, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1138 span=0..560 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1138 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1138, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1147 span=0..290 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1147 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1147, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1161 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1161, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1165 span=0..724 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1165 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1165, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1166 span=0..962 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1166 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1166, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1167 span=0..775 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1167 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1167, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1168 span=0..529 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1168 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1168, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1179 span=0..511 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1179 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1179, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1182 span=0..414 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1182 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1182, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1184 span=0..371 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1184 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1184, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1186 span=0..475 register=R4_PASTORAL -/
def adjLiturgicalAnchor_1186 : LiturgicalPrayerAnchor :=
  { anchor := adjPastoralAnchor_1186, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/--
@provenance ccc_id=1147 span=0..290 register=R4_PASTORAL
@provenance ccc_id=1164 span=0..518 register=R4_PASTORAL
Typological prefigurations verified against Pillar 2 fulfillment paragraphs.
-/
def adjTypology_1147 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1147
    figureKind := .creationWaters
    fulfillmentCccIds := [1152, 1189]
    fulfillmentIdsValid := rfl }

def adjTypology_1164 : TypologicalPrefiguration :=
  { anchor := adjPastoralAnchor_1164
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [1168, 1169]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Verifies exact count (`48`), strict Pillar 2 range (`1135..1199`), node alignment, and
span bounds for every adjudicated pastoral anchor.
-/
theorem adjudicated_pastoral_anchors_verified :
    adjudicatedPastoralAnchors.length = 48 ∧
    (∀ pa ∈ adjudicatedPastoralAnchors,
      1135 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 1199 ∧
      pa.span.cccId = pa.node.cccId ∧
      pa.span.spanStart ≤ pa.span.spanEnd ∧
      pa.span.spanEnd ≤ pa.node.charLength) ∧
    (∀ tp ∈ [adjTypology_1147, adjTypology_1164],
      tp.fulfillmentCccIds.all validParagraphId = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro pa hmem
    have ⟨h1, h2⟩ := pa.span_bounded
    have hm := pa.matches_node_id
    simp only [adjudicatedPastoralAnchors, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, hm, h1, h2⟩
  · intro tp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> rfl

/-! ## Section 3: Frozen Canonical Structures (Tightened Option B & Counterfeit-Satisfiable) -/

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1141 span=0..723 register=R2_SACRAMENTAL
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1146 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1148 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL
@provenance ccc_id=1151 span=0..399 register=R2_SACRAMENTAL
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Canonical adjudicated model for `P2_04_CelebratingLiturgy` (`CCC 1135..1199`).

Tightened Option B & Counterfeit-Satisfiability invariants:
- Projects all shared ontological singletons for exact `= rfl` binding to `Ω₀`.
- Keeps `Person` abstract with `personHasSanctifyingGrace` (downstream `Ω₀` models bind
  `fun p => (Ω₀.personLedger p).hasSanctifyingGrace`, never `isBaptized`).
- Contains zero embedded `Body` proof locks: carriers and toggleable flags remain
  freely alterable so counterfeit `M_heretic` mutants compile cleanly without `Body`.
-/
structure CanonicalCelebratingLiturgyModel where
  -- Shared `Ω₀`-alignable ontological singletons
  trinity : TrinitarianOntology
  creator : CreatorDomain
  creature : CreatureDomain
  analogical : AnalogicalPredicationSystem
  primaryCausality : PrimaryCausality
  creationGoodness : CreationGoodness
  privatio : PrivatioBoni
  humanNature : CompositeHumanNature
  hypostaticUnion : HypostaticUnion
  ecclesial : EcclesialCommunion
  eschatology : EschatologicalJudgment
  -- Shared `Ω₀`-alignable person carrier (read `hasSanctifyingGrace`, NOT `isBaptized`)
  Person : Type
  sampleFaithfulPerson : Person
  personHasSanctifyingGrace : Person → Bool
  personIsBaptized : Person → Bool
  -- Kernel liturgical integration
  liturgyAxes : LiturgicalCelebrationAxes
  trinitarianLiturgy : TrinitarianLiturgy
  -- Unconstrained assembly carriers (counterfeit-satisfiable without `Body`)
  AssemblyParticipant : Type
  ordainedParticipant : AssemblyParticipant
  nonOrdainedParticipant : AssemblyParticipant
  layParticipant : AssemblyParticipant
  officeOf : AssemblyParticipant → AssemblyOffice
  permittedPart : AssemblyOffice → Nat → Bool
  performsPart : AssemblyParticipant → Nat → Bool
  -- Unconstrained icon honor map (`IP-1721` stays outside `Body`)
  iconHonorOf : SacredImageSubject → ImageHonorMode
  -- `R1_ONTOLOGY`: Christus totus & heavenly liturgy (`1136, 1139, 1138`)
  /-- @provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY -/
  actionOfWholeChrist : Bool
  headAndBodyUnited : Bool
  heavenlyCelebrationWithoutSigns : Bool
  heavenlyCommunionAndFeast : Bool
  /-- @provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY -/
  spiritAndChurchEnableParticipation : Bool
  earthlySacramentsShareEternalLiturgy : Bool
  /-- @provenance ccc_id=1138 span=0..560 register=R4_PASTORAL -/
  maryInHeavenlyAssembly : Bool
  eldersOfBothCovenantsInHeaven : Bool
  heavenlyMultitudeIncluded : Bool
  -- `R2_SACRAMENTAL`: Whole community & ordered offices (`1140..1144`)
  /-- @provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL -/
  isPrivateFunction : Bool
  isCelebrationOfWholeChurch : Bool
  unitedUnderEpiscopalAuthority : Bool
  manifestsAndAffectsWholeBody : Bool
  affectsMembersByOrderAndRole : Bool
  prefersCommunalCelebration : Bool
  /-- @provenance ccc_id=1141 span=0..723 register=R2_SACRAMENTAL -/
  assemblyIsBaptizedCommunity : Bool
  consecratedByRegenerationAndSpirit : Bool
  sharesChristsOnePriesthood : Bool
  desiresFullConsciousActiveParticipation : Bool
  participationIsRightAndObligation : Bool
  /-- @provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL -/
  distinctFunctionsAmongMembers : Bool
  ordainedConsecratedByHolyOrders : Bool
  actsInPersonaChristiCapitis : Bool
  ministerIsIconOfChristPriest : Bool
  bishopPresidesInEucharistMostVisibly : Bool
  priestsAndDeaconsInCommunionWithBishop : Bool
  /-- @provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL -/
  nonOrdainedAssistsCommonPriesthood : Bool
  nonOrdainedConferredByHolyOrders : Bool
  nonOrdainedDeterminedByBishops : Bool
  nonOrdainedCoversOffice : NonOrdainedOfficeKind → Bool
  nonOrdainedGenuineLiturgicalFunction : Bool
  /-- @provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL -/
  wholeAssemblyIsLeitourgos : Bool
  actsInUnityOfSpirit : Bool
  -- `R2_SACRAMENTAL`: Sign pedagogy & word-action inseparability (`1145..1152, 1155`)
  /-- @provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL -/
  wovenFromSignsAndSymbols : Bool
  rootedInCreationAndCulture : Bool
  specifiedByOldCovenant : Bool
  fullyRevealedInChrist : Bool
  /-- @provenance ccc_id=1146 span=0..372 register=R2_SACRAMENTAL -/
  humanBodySpiritNeedsSensibleSigns : Bool
  socialCommunicationAppliesToGod : Bool
  /-- @provenance ccc_id=1148 span=0..391 register=R2_SACRAMENTAL -/
  creaturelyRealitiesSignifySanctification : Bool
  socialSignsWashingAnointingBreadCup : Bool
  /-- @provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL -/
  includesCovenantSign : CovenantSignKind → Bool
  oldCovenantPrefiguresNewSacraments : Bool
  /-- @provenance ccc_id=1151 span=0..399 register=R2_SACRAMENTAL -/
  christTakesUpCreationAndHealingSigns : Bool
  christIsMeaningOfCovenantSigns : Bool
  /-- @provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL -/
  spiritActsViaChurchSacramentalSigns : Bool
  abolishesCosmicAndSocialSigns : Bool
  purifiesAndIntegratesCosmicAndSocialSigns : Bool
  fulfillsOldCovenantTypes : Bool
  makesChristSalvationPresent : Bool
  anticipatesHeavenlyGlory : Bool
  /-- @provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL -/
  inseparableAsSignsAndInstruction : Bool
  inseparableAsAccomplishingSignified : Bool
  spiritAwakensFaithAndUnderstanding : Bool
  sacramentsMakeProclaimedWondersPresent : Bool
  spiritCommunicatesFathersWorkViaSon : Bool
  -- Axis body invariants (`1153..1186`)
  dialogueOfFatherAndChildren : Bool
  wordAccompaniesSymbolicAction : Bool
  liturgyOfWordIntegral : Bool
  coversWordElement : WordProclamationElement → Bool
  musicIntegralToSolemnLiturgy : Bool
  musicLinkedToLiturgicalAction : Bool
  musicSatisfiesCriterion : SacredMusicCriterion → Bool
  musicTextsConformToDoctrine : Bool
  musicFromScriptureAndLiturgy : Bool
  cannotDepictInvisibleGodhead : Bool
  incarnationGroundsImageEconomy : Bool
  iconsConfirmRealIncarnation : Bool
  imageAndWordIlluminateEachOther : Bool
  iconsDisplayedInChurchesAndHomes : Bool
  iconsMoveToContemplation : Bool
  iconsOfChristAndSaintsVenerable : Bool
  sundayIsFirstAndEighthDay : Bool
  sundayPreeminentEucharistAssembly : Bool
  easterIsFeastOfFeasts : Bool
  nicaeaEquinoxFullMoonRule : Bool
  eastWestSeekingCommonDate : Bool
  yearUnfoldsWholeMystery : Bool
  incarnationCycleSharesPaschalFruits : Bool
  maryHonoredSpecially : Bool
  saintsMemorialsProclaimPasch : Bool
  hoursSanctifyDayAndNight : Bool
  hoursUnitePsalmsWordAndHymns : Bool
  hoursPublicPrayerOfWholePeople : Bool
  hoursExtendEucharist : Bool
  todayOfPaschalMystery : Bool
  tiedExclusivelyToOnePlace : Bool
  christIsTrueSpiritualTemple : Bool
  faithfulAreLivingStones : Bool
  visibleBuildingsSignifyLivingChurch : Bool
  altarSignifiesAspect : AltarSymbolismAspect → Bool
  tabernacleWorthyAndSecure : Bool
  tabernacleFostersRealPresenceAdoration : Bool
  chrismAndOilsReservedInSanctuary : Bool
  cathedraSignifiesPresidency : Bool
  amboHonorsWordDignity : Bool
  hasBaptistryAndFont : Bool
  hasPenanceSpace : Bool
  invitesRecollectionAndSilentPrayer : Bool
  eschatologicalFathersHouse : Bool
  houseOfGodSonPresenceWorshipped : Bool
  -- Unassumed `B36` bridge target fields (isolated for `IP-1720..IP-1728`, unconstrained in `Body`)
  /-- @provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY -/
  apostlesInHeavenlyLiturgy : Prop
  /-- @provenance ccc_id=1192 span=0..308 register=R4_PASTORAL -/
  christReceivesAdorationOnly : Prop
  creaturesReceiveVenerationOnly : Prop
  /-- @provenance ccc_id=1193 span=0..329 register=R4_PASTORAL -/
  sundayChristianFamilyDay : Prop
  sundayJoyAndRestFromWork : Prop
  sundayFoundationAndKernel : Prop
  /-- @provenance ccc_id=1194 span=0..230 register=R4_PASTORAL -/
  liturgicalYearAscensionPentecostHope : Prop
  /-- @provenance ccc_id=1195 span=0..384 register=R4_PASTORAL -/
  sanctoralIncludesApostles : Prop
  sanctoralUnitedWithHeaven : Prop
  /-- @provenance ccc_id=1196 span=0..332 register=R4_PASTORAL -/
  hoursCanticlesAndBlessings : Prop
  hoursImploresSpiritOnWorld : Prop
  /-- @provenance ccc_id=1198 span=0..223 register=R4_PASTORAL -/
  visibleChurchImageOfHeavenlyJerusalem : Prop
  /-- @provenance ccc_id=1199 span=0..319 register=R4_PASTORAL -/
  publicWorshipToGloryOfTrinity : Prop

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1141 span=0..723 register=R2_SACRAMENTAL
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1146 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1148 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL
@provenance ccc_id=1151 span=0..399 register=R2_SACRAMENTAL
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Canonical body doctrine scoped strictly to `CCC 1135..1186` (`inBriefBlock_36.bodyIds`),
leaving all `9` unstated `B36` bridge targets (`IP-1720..IP-1728`) external.
-/
structure CanonicalCelebratingLiturgyBody (M : CanonicalCelebratingLiturgyModel) : Prop where
  kernelLiturgySync :
    M.trinitarianLiturgy.trinity = M.trinity ∧
    M.trinitarianLiturgy.isCanonical = true ∧
    M.liturgyAxes.isCanonical = true ∧
    M.liturgyAxes.celebratedByWholeChrist = M.actionOfWholeChrist ∧
    M.liturgyAxes.usesSensibleSignsAndSymbols = M.wovenFromSignsAndSymbols ∧
    M.liturgyAxes.integratesWordAndSacrament = M.liturgyOfWordIntegral ∧
    M.liturgyAxes.orderedToSundayAndLiturgicalYear = M.sundayPreeminentEucharistAssembly ∧
    M.liturgyAxes.anchoredInSacredPlaceOfAssembly = M.visibleBuildingsSignifyLivingChurch ∧
    M.trinity.father ≠ M.trinity.son ∧
    M.trinity.son ≠ M.trinity.holySpirit ∧
    M.ecclesial.isCanonical = true
  personGraceDisposition :
    M.personHasSanctifyingGrace M.sampleFaithfulPerson = true ∧
    M.personIsBaptized M.sampleFaithfulPerson = true
  whoAndHeavenlyLiturgy :
    M.actionOfWholeChrist = true ∧
    M.headAndBodyUnited = true ∧
    M.heavenlyCelebrationWithoutSigns = true ∧
    M.heavenlyCommunionAndFeast = true ∧
    M.spiritAndChurchEnableParticipation = true ∧
    M.earthlySacramentsShareEternalLiturgy = true ∧
    M.maryInHeavenlyAssembly = true ∧
    M.eldersOfBothCovenantsInHeaven = true ∧
    M.heavenlyMultitudeIncluded = true
  communityAndOrders :
    M.isPrivateFunction = false ∧
    M.isCelebrationOfWholeChurch = true ∧
    M.unitedUnderEpiscopalAuthority = true ∧
    M.manifestsAndAffectsWholeBody = true ∧
    M.affectsMembersByOrderAndRole = true ∧
    M.prefersCommunalCelebration = true ∧
    M.assemblyIsBaptizedCommunity = true ∧
    M.consecratedByRegenerationAndSpirit = true ∧
    M.sharesChristsOnePriesthood = true ∧
    M.desiresFullConsciousActiveParticipation = true ∧
    M.participationIsRightAndObligation = true ∧
    M.distinctFunctionsAmongMembers = true ∧
    M.ordainedConsecratedByHolyOrders = true ∧
    M.actsInPersonaChristiCapitis = true ∧
    M.ministerIsIconOfChristPriest = true ∧
    M.bishopPresidesInEucharistMostVisibly = true ∧
    M.priestsAndDeaconsInCommunionWithBishop = true ∧
    M.nonOrdainedAssistsCommonPriesthood = true ∧
    M.nonOrdainedConferredByHolyOrders = false ∧
    M.nonOrdainedDeterminedByBishops = true ∧
    (∀ k : NonOrdainedOfficeKind, M.nonOrdainedCoversOffice k = true) ∧
    M.nonOrdainedGenuineLiturgicalFunction = true ∧
    M.wholeAssemblyIsLeitourgos = true ∧
    M.actsInUnityOfSpirit = true
  orderedParticipantsAndExclusiveOffices :
    M.ordainedParticipant ≠ M.nonOrdainedParticipant ∧
    M.ordainedParticipant ≠ M.layParticipant ∧
    M.nonOrdainedParticipant ≠ M.layParticipant ∧
    (∃ r, M.officeOf M.ordainedParticipant = .ordainedRole r) ∧
    M.officeOf M.nonOrdainedParticipant = .nonOrdainedRole ∧
    M.officeOf M.layParticipant = .baptizedFaithful ∧
    (∀ p part, M.performsPart p part = M.permittedPart (M.officeOf p) part) ∧
    (∀ p, (∃ r, M.officeOf p = .ordainedRole r) → M.officeOf p ≠ .nonOrdainedRole)
  signsAndWordAction :
    M.wovenFromSignsAndSymbols = true ∧
    M.rootedInCreationAndCulture = true ∧
    M.specifiedByOldCovenant = true ∧
    M.fullyRevealedInChrist = true ∧
    M.humanBodySpiritNeedsSensibleSigns = true ∧
    M.socialCommunicationAppliesToGod = true ∧
    M.creaturelyRealitiesSignifySanctification = true ∧
    M.socialSignsWashingAnointingBreadCup = true ∧
    (∀ k : CovenantSignKind, M.includesCovenantSign k = true) ∧
    M.oldCovenantPrefiguresNewSacraments = true ∧
    M.christTakesUpCreationAndHealingSigns = true ∧
    M.christIsMeaningOfCovenantSigns = true ∧
    M.spiritActsViaChurchSacramentalSigns = true ∧
    M.abolishesCosmicAndSocialSigns = false ∧
    M.purifiesAndIntegratesCosmicAndSocialSigns = true ∧
    M.fulfillsOldCovenantTypes = true ∧
    M.makesChristSalvationPresent = true ∧
    M.anticipatesHeavenlyGlory = true ∧
    M.inseparableAsSignsAndInstruction = true ∧
    M.inseparableAsAccomplishingSignified = true ∧
    M.spiritAwakensFaithAndUnderstanding = true ∧
    M.sacramentsMakeProclaimedWondersPresent = true ∧
    M.spiritCommunicatesFathersWorkViaSon = true
  wordMusicImagesTimeAndSpace :
    M.dialogueOfFatherAndChildren = true ∧
    M.wordAccompaniesSymbolicAction = true ∧
    M.liturgyOfWordIntegral = true ∧
    (∀ el : WordProclamationElement, M.coversWordElement el = true) ∧
    M.musicIntegralToSolemnLiturgy = true ∧
    M.musicLinkedToLiturgicalAction = true ∧
    (∀ cr : SacredMusicCriterion, M.musicSatisfiesCriterion cr = true) ∧
    M.musicTextsConformToDoctrine = true ∧
    M.musicFromScriptureAndLiturgy = true ∧
    M.cannotDepictInvisibleGodhead = true ∧
    M.incarnationGroundsImageEconomy = true ∧
    M.iconsConfirmRealIncarnation = true ∧
    M.imageAndWordIlluminateEachOther = true ∧
    M.iconsDisplayedInChurchesAndHomes = true ∧
    M.iconsMoveToContemplation = true ∧
    M.iconsOfChristAndSaintsVenerable = true ∧
    M.sundayIsFirstAndEighthDay = true ∧
    M.sundayPreeminentEucharistAssembly = true ∧
    M.easterIsFeastOfFeasts = true ∧
    M.nicaeaEquinoxFullMoonRule = true ∧
    M.eastWestSeekingCommonDate = true ∧
    M.yearUnfoldsWholeMystery = true ∧
    M.incarnationCycleSharesPaschalFruits = true ∧
    M.maryHonoredSpecially = true ∧
    M.saintsMemorialsProclaimPasch = true ∧
    M.hoursSanctifyDayAndNight = true ∧
    M.hoursUnitePsalmsWordAndHymns = true ∧
    M.hoursPublicPrayerOfWholePeople = true ∧
    M.hoursExtendEucharist = true ∧
    M.todayOfPaschalMystery = true ∧
    M.tiedExclusivelyToOnePlace = false ∧
    M.christIsTrueSpiritualTemple = true ∧
    M.faithfulAreLivingStones = true ∧
    M.visibleBuildingsSignifyLivingChurch = true ∧
    (∀ asp : AltarSymbolismAspect, M.altarSignifiesAspect asp = true) ∧
    M.tabernacleWorthyAndSecure = true ∧
    M.tabernacleFostersRealPresenceAdoration = true ∧
    M.chrismAndOilsReservedInSanctuary = true ∧
    M.cathedraSignifiesPresidency = true ∧
    M.amboHonorsWordDignity = true ∧
    M.hasBaptistryAndFont = true ∧
    M.hasPenanceSpace = true ∧
    M.invitesRecollectionAndSilentPrayer = true ∧
    M.eschatologicalFathersHouse = true ∧
    M.houseOfGodSonPresenceWorshipped = true

/--
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL
@provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1190 span=0..182 register=R4_PASTORAL
@provenance ccc_id=1191 span=0..225 register=R4_PASTORAL
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
@provenance ccc_id=1193 span=0..329 register=R4_PASTORAL
@provenance ccc_id=1194 span=0..230 register=R4_PASTORAL
@provenance ccc_id=1195 span=0..384 register=R4_PASTORAL
@provenance ccc_id=1196 span=0..332 register=R4_PASTORAL
@provenance ccc_id=1197 span=0..193 register=R4_PASTORAL
@provenance ccc_id=1198 span=0..223 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Frozen target predicates for all `13` *In Brief* `B36` paragraphs (`CCC 1187..1199`).
-/
structure CelebratingLiturgyInBriefPredicates (M : CanonicalCelebratingLiturgyModel) : Prop where
  ib1187 :
    M.actionOfWholeChrist = true ∧
    M.headAndBodyUnited = true ∧
    M.heavenlyCommunionAndFeast = true ∧
    M.maryInHeavenlyAssembly = true ∧
    M.apostlesInHeavenlyLiturgy ∧
    M.heavenlyMultitudeIncluded = true
  ib1188 :
    M.wholeAssemblyIsLeitourgos = true ∧
    M.sharesChristsOnePriesthood = true ∧
    M.ordainedConsecratedByHolyOrders = true ∧
    M.actsInPersonaChristiCapitis = true
  ib1189 :
    M.rootedInCreationAndCulture = true ∧
    M.socialSignsWashingAnointingBreadCup = true ∧
    M.oldCovenantPrefiguresNewSacraments = true ∧
    M.spiritActsViaChurchSacramentalSigns = true ∧
    M.makesChristSalvationPresent = true
  ib1190 :
    adjPastoralAnchor_1190.node.cccId = 1190 ∧
    M.liturgyOfWordIntegral = true ∧
    M.wordAccompaniesSymbolicAction = true ∧
    M.coversWordElement .assemblyResponse = true
  ib1191 :
    adjPastoralAnchor_1191.node.cccId = 1191 ∧
    M.musicLinkedToLiturgicalAction = true ∧
    M.musicSatisfiesCriterion .prayerfulBeauty = true ∧
    M.musicSatisfiesCriterion .unanimousParticipation = true ∧
    M.musicSatisfiesCriterion .solemnSacredCharacter = true
  ib1192 :
    adjPastoralAnchor_1192.node.cccId = 1192 ∧
    M.iconsMoveToContemplation = true ∧
    M.iconsDisplayedInChurchesAndHomes = true ∧
    M.christReceivesAdorationOnly ∧
    M.creaturesReceiveVenerationOnly
  ib1193 :
    adjPastoralAnchor_1193.node.cccId = 1193 ∧
    M.sundayPreeminentEucharistAssembly = true ∧
    M.sundayIsFirstAndEighthDay = true ∧
    M.sundayChristianFamilyDay ∧
    M.sundayJoyAndRestFromWork ∧
    M.sundayFoundationAndKernel
  ib1194 :
    adjPastoralAnchor_1194.node.cccId = 1194 ∧
    M.yearUnfoldsWholeMystery = true ∧
    M.liturgicalYearAscensionPentecostHope
  ib1195 :
    adjPastoralAnchor_1195.node.cccId = 1195 ∧
    M.maryHonoredSpecially = true ∧
    M.sanctoralIncludesApostles ∧
    M.saintsMemorialsProclaimPasch = true ∧
    M.sanctoralUnitedWithHeaven
  ib1196 :
    adjPastoralAnchor_1196.node.cccId = 1196 ∧
    M.hoursPublicPrayerOfWholePeople = true ∧
    M.hoursUnitePsalmsWordAndHymns = true ∧
    M.hoursSanctifyDayAndNight = true ∧
    M.hoursCanticlesAndBlessings ∧
    M.hoursImploresSpiritOnWorld
  ib1197 :
    adjPastoralAnchor_1197.node.cccId = 1197 ∧
    M.christIsTrueSpiritualTemple = true ∧
    M.faithfulAreLivingStones = true
  ib1198 :
    adjPastoralAnchor_1198.node.cccId = 1198 ∧
    M.visibleBuildingsSignifyLivingChurch = true ∧
    M.visibleChurchImageOfHeavenlyJerusalem
  ib1199 :
    adjPastoralAnchor_1199.node.cccId = 1199 ∧
    M.publicWorshipToGloryOfTrinity ∧
    M.amboHonorsWordDignity = true ∧
    M.altarSignifiesAspect .sacrificialCross = true ∧
    M.invitesRecollectionAndSilentPrayer = true

/-! ## Section 4: Key Non-Collapse Doctrinal Theorems & `BlindA` Equivalence -/

/--
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
Canonical liturgy is never a private function and prefers communal celebration.
-/
theorem liturgy_never_private_under_body {M : CanonicalCelebratingLiturgyModel}
    (hb : CanonicalCelebratingLiturgyBody M) :
    M.isPrivateFunction = false ∧
    M.isCelebrationOfWholeChurch = true ∧
    M.prefersCommunalCelebration = true :=
  ⟨hb.communityAndOrders.1, hb.communityAndOrders.2.1, hb.communityAndOrders.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Holy Orders strictly separates ordained ministers from non-ordained liturgical offices.
-/
theorem ordained_distinct_from_nonordained_under_body {M : CanonicalCelebratingLiturgyModel}
    (hb : CanonicalCelebratingLiturgyBody M) :
    M.ordainedConsecratedByHolyOrders = true ∧
    M.nonOrdainedConferredByHolyOrders = false ∧
    M.ordainedParticipant ≠ M.nonOrdainedParticipant ∧
    M.officeOf M.ordainedParticipant ≠ M.officeOf M.nonOrdainedParticipant := by
  refine ⟨hb.communityAndOrders.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.communityAndOrders.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.orderedParticipantsAndExclusiveOffices.1, ?_⟩
  have h1 := hb.orderedParticipantsAndExclusiveOffices.2.2.2.1
  have h2 := hb.orderedParticipantsAndExclusiveOffices.2.2.2.2.1
  intro heq
  rcases h1 with ⟨r, hr⟩
  rw [hr, h2] at heq
  cases heq

/--
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Sacramental signs purify rather than abolish cosmic signs, and word and action are inseparable.
-/
theorem signs_and_word_action_under_body {M : CanonicalCelebratingLiturgyModel}
    (hb : CanonicalCelebratingLiturgyBody M) :
    M.abolishesCosmicAndSocialSigns = false ∧
    M.purifiesAndIntegratesCosmicAndSocialSigns = true ∧
    M.inseparableAsSignsAndInstruction = true ∧
    M.inseparableAsAccomplishingSignified = true :=
  ⟨hb.signsAndWordAction.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.signsAndWordAction.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.signsAndWordAction.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.signsAndWordAction.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY
@provenance ccc_id=1179 span=0..511 register=R4_PASTORAL
Non-local New Covenant worship coexists coherently with visible churches and sanctifying grace.
-/
theorem grace_and_nonlocal_worship_under_body {M : CanonicalCelebratingLiturgyModel}
    (hb : CanonicalCelebratingLiturgyBody M) :
    M.personHasSanctifyingGrace M.sampleFaithfulPerson = true ∧
    M.tiedExclusivelyToOnePlace = false ∧
    M.visibleBuildingsSignifyLivingChurch = true :=
  ⟨hb.personGraceDisposition.1,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Bidirectional correspondence between `CanonicalCelebratingLiturgyModel` (with `Body`)
and `BlindA.Pillar2.CelebratingLiturgy.CelebratingLiturgySystem`, noting that `BlindA`
additionally locks `respectsCanonicalHonor` inside `SacredImagesAxis` (which Adjudicated
isolates externally under `IP-1721`).
-/
def toBlindASystem (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (hCanonHonor : ∀ s : SacredImageSubject, M.iconHonorOf s = s.canonicalHonor) :
    CelebratingLiturgySystem M.AssemblyParticipant :=
  { axes := M.liturgyAxes
    who :=
      { heavenly :=
          { actionOfWholeChrist := M.actionOfWholeChrist
            headAndBodyUnited := M.headAndBodyUnited
            heavenlyCelebrationWithoutSigns := M.heavenlyCelebrationWithoutSigns
            heavenlyCommunionAndFeast := M.heavenlyCommunionAndFeast
            spiritAndChurchEnableParticipation := M.spiritAndChurchEnableParticipation
            earthlySacramentsShareEternalLiturgy := M.earthlySacramentsShareEternalLiturgy }
        community :=
          { isPrivateFunction := M.isPrivateFunction
            isCelebrationOfWholeChurch := M.isCelebrationOfWholeChurch
            unitedUnderEpiscopalAuthority := M.unitedUnderEpiscopalAuthority
            manifestsAndAffectsWholeBody := M.manifestsAndAffectsWholeBody
            affectsMembersDifferentlyByOrderAndRole := M.affectsMembersByOrderAndRole
            prefersCommunalCelebration := M.prefersCommunalCelebration }
        baptismal :=
          { assemblyIsBaptizedCommunity := M.assemblyIsBaptizedCommunity
            consecratedByRegenerationAndSpirit := M.consecratedByRegenerationAndSpirit
            sharesChristsOnePriesthood := M.sharesChristsOnePriesthood
            desiresFullConsciousActiveParticipation := M.desiresFullConsciousActiveParticipation
            participationIsRightAndObligation := M.participationIsRightAndObligation }
        ordained :=
          { distinctFunctionsAmongMembers := M.distinctFunctionsAmongMembers
            consecratedByHolyOrders := M.ordainedConsecratedByHolyOrders
            actsInPersonaChristiCapitis := M.actsInPersonaChristiCapitis
            ministerIsIconOfChristPriest := M.ministerIsIconOfChristPriest
            bishopPresidesInEucharistMostVisibly := M.bishopPresidesInEucharistMostVisibly
            priestsAndDeaconsInCommunionWithBishop := M.priestsAndDeaconsInCommunionWithBishop }
        nonOrdained :=
          { assistsCommonPriesthood := M.nonOrdainedAssistsCommonPriesthood
            conferredByHolyOrders := M.nonOrdainedConferredByHolyOrders
            determinedByBishopsPerNeeds := M.nonOrdainedDeterminedByBishops
            coversOffice := M.nonOrdainedCoversOffice
            genuineLiturgicalFunction := M.nonOrdainedGenuineLiturgicalFunction }
        offices :=
          { officeOf := M.officeOf
            permittedPart := M.permittedPart
            performsPart := M.performsPart
            wholeAssemblyIsLeitourgos := M.wholeAssemblyIsLeitourgos
            actsInUnityOfSpirit := M.actsInUnityOfSpirit
            performsAllAndOnlyOwnOffice := hb.orderedParticipantsAndExclusiveOffices.2.2.2.2.2.2.1
            ordainedDistinctFromNonOrdained := hb.orderedParticipantsAndExclusiveOffices.2.2.2.2.2.2.2 }
        heavenlyThroneLambRiver := M.eldersOfBothCovenantsInHeaven
        heavenlyMultitudeIncluded := M.heavenlyMultitudeIncluded }
    how :=
      { signs :=
          { wovenFromSignsAndSymbols := M.wovenFromSignsAndSymbols
            rootedInCreationAndCulture := M.rootedInCreationAndCulture
            specifiedByOldCovenant := M.specifiedByOldCovenant
            fullyRevealedInChrist := M.fullyRevealedInChrist
            humanBodySpiritNeedsSensibleSigns := M.humanBodySpiritNeedsSensibleSigns
            socialCommunicationAppliesToGod := M.socialCommunicationAppliesToGod
            creaturelyRealitiesSignifySanctificationAndWorship := M.creaturelyRealitiesSignifySanctification
            socialSignsWashingAnointingBreadCup := M.socialSignsWashingAnointingBreadCup
            includesCovenantSign := M.includesCovenantSign
            oldCovenantPrefiguresNewSacraments := M.oldCovenantPrefiguresNewSacraments
            christTakesUpCreationAndHealingSigns := M.christTakesUpCreationAndHealingSigns
            christHimselfIsMeaningOfCovenantSigns := M.christIsMeaningOfCovenantSigns
            spiritActsViaChurchSacramentalSigns := M.spiritActsViaChurchSacramentalSigns
            abolishesCosmicAndSocialSigns := M.abolishesCosmicAndSocialSigns
            purifiesAndIntegratesCosmicAndSocialSigns := M.purifiesAndIntegratesCosmicAndSocialSigns
            fulfillsOldCovenantTypes := M.fulfillsOldCovenantTypes
            makesChristSalvationPresent := M.makesChristSalvationPresent
            anticipatesHeavenlyGlory := M.anticipatesHeavenlyGlory }
        creationTracesGod := M.rootedInCreationAndCulture
        integratesCreationAndCulture := M.purifiesAndIntegratesCosmicAndSocialSigns
        wordAction :=
          { dialogueOfFatherAndChildren := M.dialogueOfFatherAndChildren
            wordAccompaniesSymbolicAction := M.wordAccompaniesSymbolicAction
            liturgyOfWordIntegral := M.liturgyOfWordIntegral
            coversElement := M.coversWordElement
            inseparable :=
              { inseparableAsSignsAndInstruction := M.inseparableAsSignsAndInstruction
                inseparableAsAccomplishingSignified := M.inseparableAsAccomplishingSignified
                spiritAwakensFaithAndUnderstanding := M.spiritAwakensFaithAndUnderstanding
                sacramentsMakeProclaimedWondersPresent := M.sacramentsMakeProclaimedWondersPresent
                spiritCommunicatesFathersWorkViaSon := M.spiritCommunicatesFathersWorkViaSon } }
        music :=
          { integralToSolemnLiturgy := M.musicIntegralToSolemnLiturgy
            linkedToLiturgicalAction := M.musicLinkedToLiturgicalAction
            satisfiesCriterion := M.musicSatisfiesCriterion
            textsConformToCatholicDoctrine := M.musicTextsConformToDoctrine
            drawnChieflyFromScriptureAndLiturgy := M.musicFromScriptureAndLiturgy }
        images :=
          { cannotDepictInvisibleGodhead := M.cannotDepictInvisibleGodhead
            incarnationGroundsImageEconomy := M.incarnationGroundsImageEconomy
            confirmsRealIncarnation := M.iconsConfirmRealIncarnation
            imageAndWordIlluminateEachOther := M.imageAndWordIlluminateEachOther
            displayedInChurchesAndHomes := M.iconsDisplayedInChurchesAndHomes
            movesToContemplation := M.iconsMoveToContemplation
            honorGiven := M.iconHonorOf
            respectsCanonicalHonor := hCanonHonor } }
    whenAxis :=
      { sundayIsFirstAndEighthDay := M.sundayIsFirstAndEighthDay
        sundayPreeminentEucharistAssembly := M.sundayPreeminentEucharistAssembly
        easterIsFeastOfFeasts := M.easterIsFeastOfFeasts
        nicaeaEquinoxFullMoonRule := M.nicaeaEquinoxFullMoonRule
        eastWestSeekingCommonDate := M.eastWestSeekingCommonDate
        unfoldsWholeMysteryOfChrist := M.yearUnfoldsWholeMystery
        incarnationCycleSharesPaschalFruits := M.incarnationCycleSharesPaschalFruits
        maryHonoredSpecially := M.maryHonoredSpecially
        saintsMemorialsProclaimPasch := M.saintsMemorialsProclaimPasch
        hoursSanctifyDayAndNight := M.hoursSanctifyDayAndNight
        hoursUnitePsalmsWordAndDevotions := M.hoursUnitePsalmsWordAndHymns
        hoursPublicPrayerOfWholePeople := M.hoursPublicPrayerOfWholePeople
        hoursExtendEucharist := M.hoursExtendEucharist
        todayOfPaschalMystery := M.todayOfPaschalMystery }
    whereAxis :=
      { tiedExclusivelyToOnePlace := M.tiedExclusivelyToOnePlace
        christIsTrueSpiritualTemple := M.christIsTrueSpiritualTemple
        faithfulAreLivingStones := M.faithfulAreLivingStones
        visibleBuildingsSignifyLivingChurch := M.visibleBuildingsSignifyLivingChurch
        altarSignifiesAspect := M.altarSignifiesAspect
        tabernacleWorthyAndSecure := M.tabernacleWorthyAndSecure
        tabernacleFostersRealPresenceAdoration := M.tabernacleFostersRealPresenceAdoration
        chrismAndOilsReservedInSanctuary := M.chrismAndOilsReservedInSanctuary
        cathedraSignifiesPresidency := M.cathedraSignifiesPresidency
        amboHonorsWordDignity := M.amboHonorsWordDignity
        hasBaptistryAndFont := M.hasBaptistryAndFont
        hasPenanceSpace := M.hasPenanceSpace
        invitesRecollectionAndSilentPrayer := M.invitesRecollectionAndSilentPrayer
        eschatologicalImageOfFathersHouse := M.eschatologicalFathersHouse }
    axes_sync_who := hb.kernelLiturgySync.2.2.2.1
    axes_sync_signs := hb.kernelLiturgySync.2.2.2.2.1
    axes_sync_word := hb.kernelLiturgySync.2.2.2.2.2.1
    axes_sync_time := hb.kernelLiturgySync.2.2.2.2.2.2.1
    axes_sync_place := hb.kernelLiturgySync.2.2.2.2.2.2.2.1 }

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Equivalence check confirming `toBlindASystem` agrees identically with `M.liturgyAxes`.
-/
theorem blindA_axes_agree (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (hCanonHonor : ∀ s : SacredImageSubject, M.iconHonorOf s = s.canonicalHonor) :
    (toBlindASystem M hb hCanonHonor).axes = M.liturgyAxes ∧
    (toBlindASystem M hb hCanonHonor).axes.isCanonical = true :=
  ⟨rfl, hb.kernelLiturgySync.2.2.1⟩

/-! ## Section 5: Complete `B36` (`1187..1199`) Entailments Consuming `IP-1720..IP-1728` -/

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1138 span=0..560 register=R4_PASTORAL
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
`B36` entailment for `CCC 1187` using `IP-1720` (Mary is direct from `1138`, no bridge needed).
-/
theorem adjudicated_entails_1187 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1720 : IP1720_ApostlesInHeavenlyAssembly
      (M.eldersOfBothCovenantsInHeaven = true) M.apostlesInHeavenlyLiturgy) :
    M.actionOfWholeChrist = true ∧
    M.headAndBodyUnited = true ∧
    M.heavenlyCommunionAndFeast = true ∧
    M.maryInHeavenlyAssembly = true ∧
    M.apostlesInHeavenlyLiturgy ∧
    M.heavenlyMultitudeIncluded = true :=
  ⟨hb.whoAndHeavenlyLiturgy.1,
   hb.whoAndHeavenlyLiturgy.2.1,
   hb.whoAndHeavenlyLiturgy.2.2.2.1,
   hb.whoAndHeavenlyLiturgy.2.2.2.2.2.2.1,
   ip1720.eldersIncludeNamedApostles hb.whoAndHeavenlyLiturgy.2.2.2.2.2.2.2.1,
   hb.whoAndHeavenlyLiturgy.2.2.2.2.2.2.2.2⟩

/--
@provenance ccc_id=1141 span=0..723 register=R2_SACRAMENTAL
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL
Zero-bridge `B36` entailment for `CCC 1188`.
-/
theorem adjudicated_entails_1188 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M) :
    M.wholeAssemblyIsLeitourgos = true ∧
    M.sharesChristsOnePriesthood = true ∧
    M.ordainedConsecratedByHolyOrders = true ∧
    M.actsInPersonaChristiCapitis = true :=
  ⟨hb.communityAndOrders.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.communityAndOrders.2.2.2.2.2.2.2.2.1,
   hb.communityAndOrders.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.communityAndOrders.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1148 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
@provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL
Zero-bridge `B36` entailment for `CCC 1189`.
-/
theorem adjudicated_entails_1189 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M) :
    M.rootedInCreationAndCulture = true ∧
    M.socialSignsWashingAnointingBreadCup = true ∧
    M.oldCovenantPrefiguresNewSacraments = true ∧
    M.spiritActsViaChurchSacramentalSigns = true ∧
    M.makesChristSalvationPresent = true :=
  ⟨hb.signsAndWordAction.2.1,
   hb.signsAndWordAction.2.2.2.2.2.2.2.1,
   hb.signsAndWordAction.2.2.2.2.2.2.2.2.2.1,
   hb.signsAndWordAction.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.signsAndWordAction.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1153 span=0..509 register=R4_PASTORAL
@provenance ccc_id=1154 span=0..525 register=R4_PASTORAL
@provenance ccc_id=1190 span=0..182 register=R4_PASTORAL
Zero-bridge `B36` entailment for `CCC 1190`.
-/
theorem adjudicated_entails_1190 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M) :
    adjPastoralAnchor_1190.node.cccId = 1190 ∧
    M.liturgyOfWordIntegral = true ∧
    M.wordAccompaniesSymbolicAction = true ∧
    M.coversWordElement .assemblyResponse = true :=
  ⟨rfl,
   hb.wordMusicImagesTimeAndSpace.2.2.1,
   hb.wordMusicImagesTimeAndSpace.2.1,
   hb.wordMusicImagesTimeAndSpace.2.2.2.1 .assemblyResponse⟩

/--
@provenance ccc_id=1157 span=0..772 register=R4_PASTORAL
@provenance ccc_id=1191 span=0..225 register=R4_PASTORAL
Zero-bridge `B36` entailment for `CCC 1191`.
-/
theorem adjudicated_entails_1191 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M) :
    adjPastoralAnchor_1191.node.cccId = 1191 ∧
    M.musicLinkedToLiturgicalAction = true ∧
    M.musicSatisfiesCriterion .prayerfulBeauty = true ∧
    M.musicSatisfiesCriterion .unanimousParticipation = true ∧
    M.musicSatisfiesCriterion .solemnSacredCharacter = true :=
  ⟨rfl,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.1,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.1 .prayerfulBeauty,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.1 .unanimousParticipation,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.1 .solemnSacredCharacter⟩

/--
@provenance ccc_id=1159 span=0..496 register=R4_PASTORAL
@provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
`B36` entailment for `CCC 1192` via `IP-1721` (Nicaea II adoration vs. veneration split).
-/
theorem adjudicated_entails_1192 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1721 : IP1721_IconAdorationVenerationSplit
      (M.iconsOfChristAndSaintsVenerable = true)
      M.christReceivesAdorationOnly
      M.creaturesReceiveVenerationOnly) :
    adjPastoralAnchor_1192.node.cccId = 1192 ∧
    M.iconsMoveToContemplation = true ∧
    M.iconsDisplayedInChurchesAndHomes = true ∧
    M.christReceivesAdorationOnly ∧
    M.creaturesReceiveVenerationOnly := by
  have hv := ip1721.nicaeaIIHonorDistinction
    hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨rfl,
    hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hv.1, hv.2⟩

/--
@provenance ccc_id=1166 span=0..962 register=R4_PASTORAL
@provenance ccc_id=1167 span=0..775 register=R4_PASTORAL
@provenance ccc_id=1193 span=0..329 register=R4_PASTORAL
`B36` entailment for `CCC 1193` via `IP-1722` and `IP-1723`.
-/
theorem adjudicated_entails_1193 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1722 : IP1722_SundayChristianFamilyAndRest
      (M.sundayPreeminentEucharistAssembly = true)
      M.sundayChristianFamilyDay
      M.sundayJoyAndRestFromWork)
    (ip1723 : IP1723_SundayFoundationKernelFormula
      (M.sundayIsFirstAndEighthDay = true)
      M.sundayFoundationAndKernel) :
    adjPastoralAnchor_1193.node.cccId = 1193 ∧
    M.sundayPreeminentEucharistAssembly = true ∧
    M.sundayIsFirstAndEighthDay = true ∧
    M.sundayChristianFamilyDay ∧
    M.sundayJoyAndRestFromWork ∧
    M.sundayFoundationAndKernel := by
  have h1 := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf := ip1722.assemblyEntailsFamilyAndRest h2
  exact ⟨rfl, h2, h1, hf.1, hf.2, ip1723.eighthDayGroundsAnnualKernel h1⟩

/--
@provenance ccc_id=1168 span=0..529 register=R4_PASTORAL
@provenance ccc_id=1171 span=0..315 register=R4_PASTORAL
@provenance ccc_id=1194 span=0..230 register=R4_PASTORAL
`B36` entailment for `CCC 1194` via `IP-1724`.
-/
theorem adjudicated_entails_1194 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1724 : IP1724_LiturgicalYearAscensionPentecostHope
      (M.yearUnfoldsWholeMystery = true)
      M.liturgicalYearAscensionPentecostHope) :
    adjPastoralAnchor_1194.node.cccId = 1194 ∧
    M.yearUnfoldsWholeMystery = true ∧
    M.liturgicalYearAscensionPentecostHope := by
  have hu := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨rfl, hu, ip1724.annualCycleSpansAscensionPentecostReturn hu⟩

/--
@provenance ccc_id=1172 span=0..377 register=R4_PASTORAL
@provenance ccc_id=1173 span=0..333 register=R4_PASTORAL
@provenance ccc_id=1195 span=0..384 register=R4_PASTORAL
`B36` entailment for `CCC 1195` via `IP-1725`.
-/
theorem adjudicated_entails_1195 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1725 : IP1725_SanctoralApostlesAndHeavenlyUnion
      (M.maryHonoredSpecially = true ∧ M.saintsMemorialsProclaimPasch = true)
      (M.earthlySacramentsShareEternalLiturgy = true)
      M.sanctoralIncludesApostles
      M.sanctoralUnitedWithHeaven) :
    adjPastoralAnchor_1195.node.cccId = 1195 ∧
    M.maryHonoredSpecially = true ∧
    M.sanctoralIncludesApostles ∧
    M.saintsMemorialsProclaimPasch = true ∧
    M.sanctoralUnitedWithHeaven := by
  have hm := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he := hb.whoAndHeavenlyLiturgy.2.2.2.2.2.1
  exact ⟨rfl, hm, ip1725.sanctoralExtendsToApostles ⟨hm, hs⟩, hs,
    ip1725.sanctoralManifestsHeavenlyUnion ⟨hm, hs⟩ he⟩

/--
@provenance ccc_id=1174 span=0..789 register=R4_PASTORAL
@provenance ccc_id=1177 span=0..649 register=R4_PASTORAL
@provenance ccc_id=1196 span=0..332 register=R4_PASTORAL
`B36` entailment for `CCC 1196` via `IP-1726`.
-/
theorem adjudicated_entails_1196 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1726 : IP1726_HoursCanticlesBlessingsSpiritGift
      (M.hoursUnitePsalmsWordAndHymns = true)
      M.hoursCanticlesAndBlessings
      M.hoursImploresSpiritOnWorld) :
    adjPastoralAnchor_1196.node.cccId = 1196 ∧
    M.hoursPublicPrayerOfWholePeople = true ∧
    M.hoursUnitePsalmsWordAndHymns = true ∧
    M.hoursSanctifyDayAndNight = true ∧
    M.hoursCanticlesAndBlessings ∧
    M.hoursImploresSpiritOnWorld := by
  have hd := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hps := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpub := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨rfl, hpub, hps, hd,
    ip1726.officeIncludesCanticlesAndBlessings hps,
    ip1726.officeImploresSpiritGift hps⟩

/--
@provenance ccc_id=1179 span=0..511 register=R4_PASTORAL
@provenance ccc_id=1197 span=0..193 register=R4_PASTORAL
Zero-bridge `B36` entailment for `CCC 1197`.
-/
theorem adjudicated_entails_1197 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M) :
    adjPastoralAnchor_1197.node.cccId = 1197 ∧
    M.christIsTrueSpiritualTemple = true ∧
    M.faithfulAreLivingStones = true :=
  ⟨rfl,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
@provenance ccc_id=1180 span=0..285 register=R4_PASTORAL
@provenance ccc_id=1186 span=0..475 register=R4_PASTORAL
@provenance ccc_id=1198 span=0..223 register=R4_PASTORAL
`B36` entailment for `CCC 1198` via `IP-1727`.
-/
theorem adjudicated_entails_1198 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1727 : IP1727_HeavenlyJerusalemSymbolName
      (M.eschatologicalFathersHouse = true)
      M.visibleChurchImageOfHeavenlyJerusalem) :
    adjPastoralAnchor_1198.node.cccId = 1198 ∧
    M.visibleBuildingsSignifyLivingChurch = true ∧
    M.visibleChurchImageOfHeavenlyJerusalem := by
  have hvis := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨rfl, hvis, ip1727.fathersHouseIdentifiedAsJerusalem hf⟩

/--
@provenance ccc_id=1181 span=0..490 register=R4_PASTORAL
@provenance ccc_id=1182 span=0..414 register=R4_PASTORAL
@provenance ccc_id=1184 span=0..371 register=R4_PASTORAL
@provenance ccc_id=1185 span=0..558 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
`B36` entailment for `CCC 1199` via `IP-1728`.
-/
theorem adjudicated_entails_1199 (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ip1728 : IP1728_ChurchPublicWorshipToTrinity
      (M.houseOfGodSonPresenceWorshipped = true)
      M.publicWorshipToGloryOfTrinity) :
    adjPastoralAnchor_1199.node.cccId = 1199 ∧
    M.publicWorshipToGloryOfTrinity ∧
    M.amboHonorsWordDignity = true ∧
    M.altarSignifiesAspect .sacrificialCross = true ∧
    M.invitesRecollectionAndSilentPrayer = true := by
  have hs := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have halt := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .sacrificialCross
  have hamb := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrec := hb.wordMusicImagesTimeAndSpace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨rfl, ip1728.sonWorshipAddressesTriuneGod hs, hamb, halt, hrec⟩

/--
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL
@provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
@provenance ccc_id=1193 span=0..329 register=R4_PASTORAL
@provenance ccc_id=1194 span=0..230 register=R4_PASTORAL
@provenance ccc_id=1195 span=0..384 register=R4_PASTORAL
@provenance ccc_id=1196 span=0..332 register=R4_PASTORAL
@provenance ccc_id=1198 span=0..223 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Complete `B36` (`CCC 1187..1199`) entailment bundle closing all `13` summary predicates
from `CanonicalCelebratingLiturgyBody` plus `CelebratingLiturgyImplicitPremiseBundle`
(`IP-1720..IP-1728`).
-/
theorem adjudicated_entails_B36_complete (M : CanonicalCelebratingLiturgyModel)
    (hb : CanonicalCelebratingLiturgyBody M)
    (ips : CelebratingLiturgyImplicitPremiseBundle
      (M.eldersOfBothCovenantsInHeaven = true) M.apostlesInHeavenlyLiturgy
      (M.iconsOfChristAndSaintsVenerable = true) M.christReceivesAdorationOnly M.creaturesReceiveVenerationOnly
      (M.sundayPreeminentEucharistAssembly = true) M.sundayChristianFamilyDay M.sundayJoyAndRestFromWork
      (M.sundayIsFirstAndEighthDay = true) M.sundayFoundationAndKernel
      (M.yearUnfoldsWholeMystery = true) M.liturgicalYearAscensionPentecostHope
      (M.maryHonoredSpecially = true ∧ M.saintsMemorialsProclaimPasch = true)
      (M.earthlySacramentsShareEternalLiturgy = true)
      M.sanctoralIncludesApostles M.sanctoralUnitedWithHeaven
      (M.hoursUnitePsalmsWordAndHymns = true) M.hoursCanticlesAndBlessings M.hoursImploresSpiritOnWorld
      (M.eschatologicalFathersHouse = true) M.visibleChurchImageOfHeavenlyJerusalem
      (M.houseOfGodSonPresenceWorshipped = true) M.publicWorshipToGloryOfTrinity) :
    CelebratingLiturgyInBriefPredicates M :=
  { ib1187 := adjudicated_entails_1187 M hb ips.ip1720
    ib1188 := adjudicated_entails_1188 M hb
    ib1189 := adjudicated_entails_1189 M hb
    ib1190 := adjudicated_entails_1190 M hb
    ib1191 := adjudicated_entails_1191 M hb
    ib1192 := adjudicated_entails_1192 M hb ips.ip1721
    ib1193 := adjudicated_entails_1193 M hb ips.ip1722 ips.ip1723
    ib1194 := adjudicated_entails_1194 M hb ips.ip1724
    ib1195 := adjudicated_entails_1195 M hb ips.ip1725
    ib1196 := adjudicated_entails_1196 M hb ips.ip1726
    ib1197 := adjudicated_entails_1197 M hb
    ib1198 := adjudicated_entails_1198 M hb ips.ip1727
    ib1199 := adjudicated_entails_1199 M hb ips.ip1728 }

end FormalCCC.Adjudicated.Pillar2.CelebratingLiturgy
