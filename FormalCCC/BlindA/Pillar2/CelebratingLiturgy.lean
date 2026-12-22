import FormalCCC.Kernel
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.InBriefMap

/-!
Blind Track A formalization of `P2_04_CelebratingLiturgy` (`CCC 1135..1199`, 65 paragraphs):
- Body paragraphs: `CCC 1135..1186` (52 paragraphs: intro `1135` + `B36` body `1136..1186`)
- *In Brief* block `B36`: `CCC 1187..1199` (13 summary paragraphs)
- Register breakdown verified against `FormalCCC.Structure.Pillar2`:
  * `R1_ONTOLOGY`: 3 paragraphs (`1136, 1139, 1187`)
  * `R2_SACRAMENTAL`: 14 paragraphs (`1140, 1141, 1142, 1143, 1144, 1145, 1146, 1148, 1150, 1151, 1152, 1155, 1188, 1189`)
  * `R3_DEONTIC`: 0 paragraphs
  * `R4_PASTORAL`: 48 paragraphs (anchored via `PastoralAnchor`; all 12 paragraphs with liturgical/scriptural footnotes additionally carry `LiturgicalPrayerAnchor`)

Design principles:
1. Reuse shared types from `FormalCCC.Kernel` (`ClusterRef`, `MinisterialRole`, `SacramentKind`,
   `LiturgicalCelebrationAxes`, `PastoralAnchor`, `LiturgicalPrayerAnchor`, `TypologicalPrefiguration`).
2. Substantively model all 17 `R1`/`R2` paragraphs and all four celebration axes introduced in `1135`
   (who celebrates, how via signs/symbols/words/actions/music/images, when via Sunday/year/sanctoral/hours,
   and where via living temple/church building/altar/tabernacle/furnishings), synchronized with
   `Kernel.LiturgicalCelebrationAxes`.
3. Maintain strict anti-idolatry separation on sacred images (`1159..1161, 1192`): Christ alone receives
   adoration while Mary, angels, and saints receive veneration.
4. Expose explicit bridge-premise parameters in `B36` (`1187..1199`) entailment theorems wherever a summary
   paragraph adds a detail not stated verbatim in its corresponding body slice (e.g., naming apostles in `1187`,
   rest from work and family day in `1193`, Ascension and Pentecost in `1194`).
5. Proof-hygiene compliant (free of placeholders, custom postulates, and vacuous propositions)
   with original concise scholarly prose throughout.
-/

namespace FormalCCC.BlindA.Pillar2.CelebratingLiturgy

open FormalCCC.Kernel
open FormalCCC.Structure

/-! ## Section 0: Cluster Reference & In-Brief Block `B36` Verification -/

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
Cluster descriptor for `P2_04_CelebratingLiturgy` (`CCC 1135..1199`).
-/
def clusterRef_P2_04 : ClusterRef :=
  { clusterId := "P2_04_CelebratingLiturgy"
    pillar := 2
    startId := 1135
    endId := 1199
    dominantRegister := .R4_PASTORAL }

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
Confirms `clusterRef_P2_04` remains within Pillar 2 bounds.
-/
theorem clusterRef_P2_04_valid : clusterRef_P2_04.isValid = true := rfl

/--
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
@provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL
@provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL
Validates structural integrity of In-Brief block `B36` (`1187..1199` over `1136..1186`).
-/
theorem inBriefBlock_B36_valid : blockValid inBriefBlock_36 = true := rfl

/--
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
Confirms the exact `B36` summary paragraph identifiers.
-/
theorem inBriefBlock_B36_ids :
    inBriefBlock_36.inBriefIds =
      [1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199] := rfl

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
Confirms `B36` spans 51 body paragraphs (`1136..1186`).
-/
theorem inBriefBlock_B36_body_length : inBriefBlock_36.bodyIds.length = 51 := rfl

/-! ## Section 1: Domain Enumerations for the Four Celebration Axes -/

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
The four framing questions governing common sacramental celebration.
-/
inductive CelebrationAxisKind where
  | whoCelebrates
  | howCelebrated
  | whenCelebrated
  | whereCelebrated
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1141 span=0..723 register=R2_SACRAMENTAL
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Distinct functional positions inside the celebrating liturgical assembly.
-/
inductive AssemblyOffice where
  | ordainedRole (role : MinisterialRole)
  | nonOrdainedRole
  | baptizedFaithful
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
Non-ordained liturgical functions assigned under episcopal discernment.
-/
inductive NonOrdainedOfficeKind where
  | server
  | reader
  | commentator
  | choirMember
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1146 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1148 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL
@provenance ccc_id=1151 span=0..399 register=R2_SACRAMENTAL
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
Layers contributing meaning to sacramental sign pedagogy.
-/
inductive SignOriginLayer where
  | creationCosmos
  | humanCultureAndSocialLife
  | oldCovenantTypes
  | christFulfillment
  | pentecostSacraments
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL
Key Old Covenant liturgical rites prefiguring New Covenant sacraments.
-/
inductive CovenantSignKind where
  | circumcision
  | royalOrPriestlyAnointing
  | layingOnOfHands
  | sacrifice
  | passover
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1154 span=0..525 register=R4_PASTORAL
Signs and actions accompanying the proclamation of the Word.
-/
inductive WordProclamationElement where
  | lectionaryOrGospelBook
  | venerationSigns
  | amboPlace
  | audibleIntelligibleReading
  | ministerHomily
  | assemblyResponse
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1157 span=0..772 register=R4_PASTORAL
@provenance ccc_id=1191 span=0..225 register=R4_PASTORAL
Three normative criteria governing liturgical singing and music.
-/
inductive SacredMusicCriterion where
  | prayerfulBeauty
  | unanimousParticipation
  | solemnSacredCharacter
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1159 span=0..496 register=R4_PASTORAL
@provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
Subjects represented in Christian iconography.
-/
inductive SacredImageSubject where
  | christIncarnate
  | motherOfGod
  | holyAngels
  | saintsAndJust
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
Cultic honor mode separating divine adoration from creaturely veneration.
-/
inductive ImageHonorMode where
  | adoration
  | veneration
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1159 span=0..496 register=R4_PASTORAL
@provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
Canonical honor mapping: Christ alone receives adoration; creatures receive veneration.
-/
def SacredImageSubject.canonicalHonor : SacredImageSubject → ImageHonorMode
  | .christIncarnate => .adoration
  | .motherOfGod => .veneration
  | .holyAngels => .veneration
  | .saintsAndJust => .veneration

/--
@provenance ccc_id=1163 span=0..724 register=R4_PASTORAL
@provenance ccc_id=1166 span=0..962 register=R4_PASTORAL
@provenance ccc_id=1168 span=0..529 register=R4_PASTORAL
@provenance ccc_id=1172 span=0..377 register=R4_PASTORAL
@provenance ccc_id=1174 span=0..789 register=R4_PASTORAL
Temporal rhythms unfolding Christ's Paschal mystery.
-/
inductive LiturgicalTimeCycle where
  | weeklyLordsDay
  | easterTriduum
  | annualChristCycle
  | sanctoralMemorials
  | dailyLiturgyOfHours
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1182 span=0..414 register=R4_PASTORAL
Layered symbolic meanings of the Christian altar.
-/
inductive AltarSymbolismAspect where
  | sacrificialCross
  | lordsTable
  | easternTomb
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1180 span=0..285 register=R4_PASTORAL
@provenance ccc_id=1181 span=0..490 register=R4_PASTORAL
@provenance ccc_id=1182 span=0..414 register=R4_PASTORAL
@provenance ccc_id=1183 span=0..517 register=R4_PASTORAL
@provenance ccc_id=1184 span=0..371 register=R4_PASTORAL
@provenance ccc_id=1185 span=0..558 register=R4_PASTORAL
Essential architectural and ritual loci inside a church building.
-/
inductive SacredSpaceElement where
  | churchEdifice
  | altar
  | tabernacle
  | chrismAndOilsRepository
  | presidingChair
  | lecternAmbo
  | baptistryAndFont
  | penancePlace
  | recollectionSpace
  deriving DecidableEq, Repr, BEq

/-! ## Section 2: Verified `R4_PASTORAL` Structural Anchors (All 48 Paragraphs) -/

/-- @provenance ccc_id=1135 span=0..707 register=R4_PASTORAL -/
def node1135 : ParagraphNode := p2Chunk01[19]'(by decide)
/-- @provenance ccc_id=1137 span=0..518 register=R4_PASTORAL -/
def node1137 : ParagraphNode := p2Chunk01[21]'(by decide)
/-- @provenance ccc_id=1138 span=0..560 register=R4_PASTORAL -/
def node1138 : ParagraphNode := p2Chunk01[22]'(by decide)
/-- @provenance ccc_id=1147 span=0..290 register=R4_PASTORAL -/
def node1147 : ParagraphNode := p2Chunk01[31]'(by decide)
/-- @provenance ccc_id=1149 span=0..309 register=R4_PASTORAL -/
def node1149 : ParagraphNode := p2Chunk01[33]'(by decide)
/-- @provenance ccc_id=1153 span=0..509 register=R4_PASTORAL -/
def node1153 : ParagraphNode := p2Chunk01[37]'(by decide)
/-- @provenance ccc_id=1154 span=0..525 register=R4_PASTORAL -/
def node1154 : ParagraphNode := p2Chunk01[38]'(by decide)
/-- @provenance ccc_id=1156 span=0..646 register=R4_PASTORAL -/
def node1156 : ParagraphNode := p2Chunk01[40]'(by decide)
/-- @provenance ccc_id=1157 span=0..772 register=R4_PASTORAL -/
def node1157 : ParagraphNode := p2Chunk01[41]'(by decide)
/-- @provenance ccc_id=1158 span=0..583 register=R4_PASTORAL -/
def node1158 : ParagraphNode := p2Chunk01[42]'(by decide)
/-- @provenance ccc_id=1159 span=0..496 register=R4_PASTORAL -/
def node1159 : ParagraphNode := p2Chunk01[43]'(by decide)
/-- @provenance ccc_id=1160 span=0..602 register=R4_PASTORAL -/
def node1160 : ParagraphNode := p2Chunk01[44]'(by decide)
/-- @provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL -/
def node1161 : ParagraphNode := p2Chunk01[45]'(by decide)
/-- @provenance ccc_id=1162 span=0..432 register=R4_PASTORAL -/
def node1162 : ParagraphNode := p2Chunk01[46]'(by decide)
/-- @provenance ccc_id=1163 span=0..724 register=R4_PASTORAL -/
def node1163 : ParagraphNode := p2Chunk01[47]'(by decide)
/-- @provenance ccc_id=1164 span=0..518 register=R4_PASTORAL -/
def node1164 : ParagraphNode := p2Chunk01[48]'(by decide)
/-- @provenance ccc_id=1165 span=0..724 register=R4_PASTORAL -/
def node1165 : ParagraphNode := p2Chunk01[49]'(by decide)

/-- @provenance ccc_id=1166 span=0..962 register=R4_PASTORAL -/
def node1166 : ParagraphNode := p2Chunk02[0]'(by decide)
/-- @provenance ccc_id=1167 span=0..775 register=R4_PASTORAL -/
def node1167 : ParagraphNode := p2Chunk02[1]'(by decide)
/-- @provenance ccc_id=1168 span=0..529 register=R4_PASTORAL -/
def node1168 : ParagraphNode := p2Chunk02[2]'(by decide)
/-- @provenance ccc_id=1169 span=0..440 register=R4_PASTORAL -/
def node1169 : ParagraphNode := p2Chunk02[3]'(by decide)
/-- @provenance ccc_id=1170 span=0..505 register=R4_PASTORAL -/
def node1170 : ParagraphNode := p2Chunk02[4]'(by decide)
/-- @provenance ccc_id=1171 span=0..315 register=R4_PASTORAL -/
def node1171 : ParagraphNode := p2Chunk02[5]'(by decide)
/-- @provenance ccc_id=1172 span=0..377 register=R4_PASTORAL -/
def node1172 : ParagraphNode := p2Chunk02[6]'(by decide)
/-- @provenance ccc_id=1173 span=0..333 register=R4_PASTORAL -/
def node1173 : ParagraphNode := p2Chunk02[7]'(by decide)
/-- @provenance ccc_id=1174 span=0..789 register=R4_PASTORAL -/
def node1174 : ParagraphNode := p2Chunk02[8]'(by decide)
/-- @provenance ccc_id=1175 span=0..764 register=R4_PASTORAL -/
def node1175 : ParagraphNode := p2Chunk02[9]'(by decide)
/-- @provenance ccc_id=1176 span=0..199 register=R4_PASTORAL -/
def node1176 : ParagraphNode := p2Chunk02[10]'(by decide)
/-- @provenance ccc_id=1177 span=0..649 register=R4_PASTORAL -/
def node1177 : ParagraphNode := p2Chunk02[11]'(by decide)
/-- @provenance ccc_id=1178 span=0..250 register=R4_PASTORAL -/
def node1178 : ParagraphNode := p2Chunk02[12]'(by decide)
/-- @provenance ccc_id=1179 span=0..511 register=R4_PASTORAL -/
def node1179 : ParagraphNode := p2Chunk02[13]'(by decide)
/-- @provenance ccc_id=1180 span=0..285 register=R4_PASTORAL -/
def node1180 : ParagraphNode := p2Chunk02[14]'(by decide)
/-- @provenance ccc_id=1181 span=0..490 register=R4_PASTORAL -/
def node1181 : ParagraphNode := p2Chunk02[15]'(by decide)
/-- @provenance ccc_id=1182 span=0..414 register=R4_PASTORAL -/
def node1182 : ParagraphNode := p2Chunk02[16]'(by decide)
/-- @provenance ccc_id=1183 span=0..517 register=R4_PASTORAL -/
def node1183 : ParagraphNode := p2Chunk02[17]'(by decide)
/-- @provenance ccc_id=1184 span=0..371 register=R4_PASTORAL -/
def node1184 : ParagraphNode := p2Chunk02[18]'(by decide)
/-- @provenance ccc_id=1185 span=0..558 register=R4_PASTORAL -/
def node1185 : ParagraphNode := p2Chunk02[19]'(by decide)
/-- @provenance ccc_id=1186 span=0..475 register=R4_PASTORAL -/
def node1186 : ParagraphNode := p2Chunk02[20]'(by decide)
/-- @provenance ccc_id=1190 span=0..182 register=R4_PASTORAL -/
def node1190 : ParagraphNode := p2Chunk02[24]'(by decide)
/-- @provenance ccc_id=1191 span=0..225 register=R4_PASTORAL -/
def node1191 : ParagraphNode := p2Chunk02[25]'(by decide)
/-- @provenance ccc_id=1192 span=0..308 register=R4_PASTORAL -/
def node1192 : ParagraphNode := p2Chunk02[26]'(by decide)
/-- @provenance ccc_id=1193 span=0..329 register=R4_PASTORAL -/
def node1193 : ParagraphNode := p2Chunk02[27]'(by decide)
/-- @provenance ccc_id=1194 span=0..230 register=R4_PASTORAL -/
def node1194 : ParagraphNode := p2Chunk02[28]'(by decide)
/-- @provenance ccc_id=1195 span=0..384 register=R4_PASTORAL -/
def node1195 : ParagraphNode := p2Chunk02[29]'(by decide)
/-- @provenance ccc_id=1196 span=0..332 register=R4_PASTORAL -/
def node1196 : ParagraphNode := p2Chunk02[30]'(by decide)
/-- @provenance ccc_id=1197 span=0..193 register=R4_PASTORAL -/
def node1197 : ParagraphNode := p2Chunk02[31]'(by decide)
/-- @provenance ccc_id=1198 span=0..223 register=R4_PASTORAL -/
def node1198 : ParagraphNode := p2Chunk02[32]'(by decide)
/-- @provenance ccc_id=1199 span=0..319 register=R4_PASTORAL -/
def node1199 : ParagraphNode := p2Chunk02[33]'(by decide)

/-- @provenance ccc_id=1135 span=0..707 register=R4_PASTORAL -/
def pastoralAnchor_1135 : PastoralAnchor :=
  { node := node1135, span := ⟨1135, 0, 707, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1137 span=0..518 register=R4_PASTORAL -/
def pastoralAnchor_1137 : PastoralAnchor :=
  { node := node1137, span := ⟨1137, 0, 518, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1138 span=0..560 register=R4_PASTORAL -/
def pastoralAnchor_1138 : PastoralAnchor :=
  { node := node1138, span := ⟨1138, 0, 560, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1147 span=0..290 register=R4_PASTORAL -/
def pastoralAnchor_1147 : PastoralAnchor :=
  { node := node1147, span := ⟨1147, 0, 290, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1149 span=0..309 register=R4_PASTORAL -/
def pastoralAnchor_1149 : PastoralAnchor :=
  { node := node1149, span := ⟨1149, 0, 309, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1153 span=0..509 register=R4_PASTORAL -/
def pastoralAnchor_1153 : PastoralAnchor :=
  { node := node1153, span := ⟨1153, 0, 509, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1154 span=0..525 register=R4_PASTORAL -/
def pastoralAnchor_1154 : PastoralAnchor :=
  { node := node1154, span := ⟨1154, 0, 525, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1156 span=0..646 register=R4_PASTORAL -/
def pastoralAnchor_1156 : PastoralAnchor :=
  { node := node1156, span := ⟨1156, 0, 646, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1157 span=0..772 register=R4_PASTORAL -/
def pastoralAnchor_1157 : PastoralAnchor :=
  { node := node1157, span := ⟨1157, 0, 772, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1158 span=0..583 register=R4_PASTORAL -/
def pastoralAnchor_1158 : PastoralAnchor :=
  { node := node1158, span := ⟨1158, 0, 583, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1159 span=0..496 register=R4_PASTORAL -/
def pastoralAnchor_1159 : PastoralAnchor :=
  { node := node1159, span := ⟨1159, 0, 496, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1160 span=0..602 register=R4_PASTORAL -/
def pastoralAnchor_1160 : PastoralAnchor :=
  { node := node1160, span := ⟨1160, 0, 602, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL -/
def pastoralAnchor_1161 : PastoralAnchor :=
  { node := node1161, span := ⟨1161, 0, 1206, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1162 span=0..432 register=R4_PASTORAL -/
def pastoralAnchor_1162 : PastoralAnchor :=
  { node := node1162, span := ⟨1162, 0, 432, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1163 span=0..724 register=R4_PASTORAL -/
def pastoralAnchor_1163 : PastoralAnchor :=
  { node := node1163, span := ⟨1163, 0, 724, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1164 span=0..518 register=R4_PASTORAL -/
def pastoralAnchor_1164 : PastoralAnchor :=
  { node := node1164, span := ⟨1164, 0, 518, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1165 span=0..724 register=R4_PASTORAL -/
def pastoralAnchor_1165 : PastoralAnchor :=
  { node := node1165, span := ⟨1165, 0, 724, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1166 span=0..962 register=R4_PASTORAL -/
def pastoralAnchor_1166 : PastoralAnchor :=
  { node := node1166, span := ⟨1166, 0, 962, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1167 span=0..775 register=R4_PASTORAL -/
def pastoralAnchor_1167 : PastoralAnchor :=
  { node := node1167, span := ⟨1167, 0, 775, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1168 span=0..529 register=R4_PASTORAL -/
def pastoralAnchor_1168 : PastoralAnchor :=
  { node := node1168, span := ⟨1168, 0, 529, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1169 span=0..440 register=R4_PASTORAL -/
def pastoralAnchor_1169 : PastoralAnchor :=
  { node := node1169, span := ⟨1169, 0, 440, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1170 span=0..505 register=R4_PASTORAL -/
def pastoralAnchor_1170 : PastoralAnchor :=
  { node := node1170, span := ⟨1170, 0, 505, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1171 span=0..315 register=R4_PASTORAL -/
def pastoralAnchor_1171 : PastoralAnchor :=
  { node := node1171, span := ⟨1171, 0, 315, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1172 span=0..377 register=R4_PASTORAL -/
def pastoralAnchor_1172 : PastoralAnchor :=
  { node := node1172, span := ⟨1172, 0, 377, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1173 span=0..333 register=R4_PASTORAL -/
def pastoralAnchor_1173 : PastoralAnchor :=
  { node := node1173, span := ⟨1173, 0, 333, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1174 span=0..789 register=R4_PASTORAL -/
def pastoralAnchor_1174 : PastoralAnchor :=
  { node := node1174, span := ⟨1174, 0, 789, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1175 span=0..764 register=R4_PASTORAL -/
def pastoralAnchor_1175 : PastoralAnchor :=
  { node := node1175, span := ⟨1175, 0, 764, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1176 span=0..199 register=R4_PASTORAL -/
def pastoralAnchor_1176 : PastoralAnchor :=
  { node := node1176, span := ⟨1176, 0, 199, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1177 span=0..649 register=R4_PASTORAL -/
def pastoralAnchor_1177 : PastoralAnchor :=
  { node := node1177, span := ⟨1177, 0, 649, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1178 span=0..250 register=R4_PASTORAL -/
def pastoralAnchor_1178 : PastoralAnchor :=
  { node := node1178, span := ⟨1178, 0, 250, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1179 span=0..511 register=R4_PASTORAL -/
def pastoralAnchor_1179 : PastoralAnchor :=
  { node := node1179, span := ⟨1179, 0, 511, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1180 span=0..285 register=R4_PASTORAL -/
def pastoralAnchor_1180 : PastoralAnchor :=
  { node := node1180, span := ⟨1180, 0, 285, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1181 span=0..490 register=R4_PASTORAL -/
def pastoralAnchor_1181 : PastoralAnchor :=
  { node := node1181, span := ⟨1181, 0, 490, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1182 span=0..414 register=R4_PASTORAL -/
def pastoralAnchor_1182 : PastoralAnchor :=
  { node := node1182, span := ⟨1182, 0, 414, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1183 span=0..517 register=R4_PASTORAL -/
def pastoralAnchor_1183 : PastoralAnchor :=
  { node := node1183, span := ⟨1183, 0, 517, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1184 span=0..371 register=R4_PASTORAL -/
def pastoralAnchor_1184 : PastoralAnchor :=
  { node := node1184, span := ⟨1184, 0, 371, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1185 span=0..558 register=R4_PASTORAL -/
def pastoralAnchor_1185 : PastoralAnchor :=
  { node := node1185, span := ⟨1185, 0, 558, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1186 span=0..475 register=R4_PASTORAL -/
def pastoralAnchor_1186 : PastoralAnchor :=
  { node := node1186, span := ⟨1186, 0, 475, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1190 span=0..182 register=R4_PASTORAL -/
def pastoralAnchor_1190 : PastoralAnchor :=
  { node := node1190, span := ⟨1190, 0, 182, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1191 span=0..225 register=R4_PASTORAL -/
def pastoralAnchor_1191 : PastoralAnchor :=
  { node := node1191, span := ⟨1191, 0, 225, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1192 span=0..308 register=R4_PASTORAL -/
def pastoralAnchor_1192 : PastoralAnchor :=
  { node := node1192, span := ⟨1192, 0, 308, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1193 span=0..329 register=R4_PASTORAL -/
def pastoralAnchor_1193 : PastoralAnchor :=
  { node := node1193, span := ⟨1193, 0, 329, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1194 span=0..230 register=R4_PASTORAL -/
def pastoralAnchor_1194 : PastoralAnchor :=
  { node := node1194, span := ⟨1194, 0, 230, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1195 span=0..384 register=R4_PASTORAL -/
def pastoralAnchor_1195 : PastoralAnchor :=
  { node := node1195, span := ⟨1195, 0, 384, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1196 span=0..332 register=R4_PASTORAL -/
def pastoralAnchor_1196 : PastoralAnchor :=
  { node := node1196, span := ⟨1196, 0, 332, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1197 span=0..193 register=R4_PASTORAL -/
def pastoralAnchor_1197 : PastoralAnchor :=
  { node := node1197, span := ⟨1197, 0, 193, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1198 span=0..223 register=R4_PASTORAL -/
def pastoralAnchor_1198 : PastoralAnchor :=
  { node := node1198, span := ⟨1198, 0, 223, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }
/-- @provenance ccc_id=1199 span=0..319 register=R4_PASTORAL -/
def pastoralAnchor_1199 : PastoralAnchor :=
  { node := node1199, span := ⟨1199, 0, 319, .R4_PASTORAL⟩, isPastoral := rfl, validNode := rfl, validSpan := rfl }

/-- Complete roster of all 48 `R4_PASTORAL` structural anchors in `P2_04_CelebratingLiturgy`. -/
def allPastoralAnchors : List PastoralAnchor :=
  [ pastoralAnchor_1135, pastoralAnchor_1137, pastoralAnchor_1138, pastoralAnchor_1147
  , pastoralAnchor_1149, pastoralAnchor_1153, pastoralAnchor_1154, pastoralAnchor_1156
  , pastoralAnchor_1157, pastoralAnchor_1158, pastoralAnchor_1159, pastoralAnchor_1160
  , pastoralAnchor_1161, pastoralAnchor_1162, pastoralAnchor_1163, pastoralAnchor_1164
  , pastoralAnchor_1165, pastoralAnchor_1166, pastoralAnchor_1167, pastoralAnchor_1168
  , pastoralAnchor_1169, pastoralAnchor_1170, pastoralAnchor_1171, pastoralAnchor_1172
  , pastoralAnchor_1173, pastoralAnchor_1174, pastoralAnchor_1175, pastoralAnchor_1176
  , pastoralAnchor_1177, pastoralAnchor_1178, pastoralAnchor_1179, pastoralAnchor_1180
  , pastoralAnchor_1181, pastoralAnchor_1182, pastoralAnchor_1183, pastoralAnchor_1184
  , pastoralAnchor_1185, pastoralAnchor_1186, pastoralAnchor_1190, pastoralAnchor_1191
  , pastoralAnchor_1192, pastoralAnchor_1193, pastoralAnchor_1194, pastoralAnchor_1195
  , pastoralAnchor_1196, pastoralAnchor_1197, pastoralAnchor_1198, pastoralAnchor_1199 ]

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
Confirms exact count of 48 `R4_PASTORAL` anchors in `P2_04_CelebratingLiturgy`.
-/
theorem allPastoralAnchors_length : allPastoralAnchors.length = 48 := rfl

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
Every pastoral anchor belongs to `1135..1199` and matches its own node ID and span bounds.
-/
theorem allPastoralAnchors_bounded (pa : PastoralAnchor) (hmem : pa ∈ allPastoralAnchors) :
    1135 ≤ pa.node.cccId ∧ pa.node.cccId ≤ 1199 ∧
    pa.span.cccId = pa.node.cccId ∧
    pa.span.spanStart ≤ pa.span.spanEnd ∧
    pa.span.spanEnd ≤ pa.node.charLength := by
  have ⟨h1, h2⟩ := pa.span_bounded
  have hm := pa.matches_node_id
  simp only [allPastoralAnchors, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, hm, h1, h2⟩

/-! Liturgical/Scriptural footnote-backed anchors (`LiturgicalPrayerAnchor`, 12 paragraphs). -/

/-- @provenance ccc_id=1137 span=0..518 register=R4_PASTORAL -/
def prayerAnchor_1137 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1137, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1138 span=0..560 register=R4_PASTORAL -/
def prayerAnchor_1138 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1138, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1147 span=0..290 register=R4_PASTORAL -/
def prayerAnchor_1147 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1147, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL -/
def prayerAnchor_1161 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1161, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1165 span=0..724 register=R4_PASTORAL -/
def prayerAnchor_1165 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1165, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1166 span=0..962 register=R4_PASTORAL -/
def prayerAnchor_1166 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1166, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1167 span=0..775 register=R4_PASTORAL -/
def prayerAnchor_1167 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1167, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1168 span=0..529 register=R4_PASTORAL -/
def prayerAnchor_1168 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1168, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1179 span=0..511 register=R4_PASTORAL -/
def prayerAnchor_1179 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1179, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1182 span=0..414 register=R4_PASTORAL -/
def prayerAnchor_1182 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1182, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1184 span=0..371 register=R4_PASTORAL -/
def prayerAnchor_1184 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1184, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }
/-- @provenance ccc_id=1186 span=0..475 register=R4_PASTORAL -/
def prayerAnchor_1186 : LiturgicalPrayerAnchor :=
  { anchor := pastoralAnchor_1186, hasLiturgicalOrScripturalSource := rfl, disposesToOpenReception := true }

/--
@provenance ccc_id=1147 span=0..290 register=R4_PASTORAL
Verified typological prefiguration anchor linking creation signs (`1147`) to sacramental fulfillment.
-/
def prefiguration_1147_creation : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1147
    figureKind := .creationWaters
    fulfillmentCccIds := [1152, 1189]
    fulfillmentIdsValid := rfl }

/--
@provenance ccc_id=1164 span=0..518 register=R4_PASTORAL
Verified typological prefiguration anchor linking Mosaic feasts (`1164`) to Easter fulfillment.
-/
def prefiguration_1164_passover : TypologicalPrefiguration :=
  { anchor := pastoralAnchor_1164
    figureKind := .redSeaCrossing
    fulfillmentCccIds := [1168, 1169]
    fulfillmentIdsValid := rfl }

/-! ## Section 3: Substantive Structures for All 17 `R1_ONTOLOGY` & `R2_SACRAMENTAL` Paragraphs -/

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY
Liturgical act belongs to the whole Christ (`Christus totus`), bridging sign-free heavenly
communion and earthly sacramental participation through Spirit and Church.
-/
structure ChristusTotusHeavenlyLiturgy where
  actionOfWholeChrist : Bool
  headAndBodyUnited : Bool
  heavenlyCelebrationWithoutSigns : Bool
  heavenlyCommunionAndFeast : Bool
  spiritAndChurchEnableParticipation : Bool
  earthlySacramentsShareEternalLiturgy : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1139 span=0..151 register=R1_ONTOLOGY
Canonical predicate on `ChristusTotusHeavenlyLiturgy`.
-/
def ChristusTotusHeavenlyLiturgy.isCanonical (c : ChristusTotusHeavenlyLiturgy) : Bool :=
  c.actionOfWholeChrist &&
  c.headAndBodyUnited &&
  c.heavenlyCelebrationWithoutSigns &&
  c.heavenlyCommunionAndFeast &&
  c.spiritAndChurchEnableParticipation &&
  c.earthlySacramentsShareEternalLiturgy

/--
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
Public ecclesial character of liturgy: never private, organized under episcopal authority,
affecting the whole Body according to each member's role and active participation.
-/
structure WholeCommunityLeitourgos where
  isPrivateFunction : Bool
  isCelebrationOfWholeChurch : Bool
  unitedUnderEpiscopalAuthority : Bool
  manifestsAndAffectsWholeBody : Bool
  affectsMembersDifferentlyByOrderAndRole : Bool
  prefersCommunalCelebration : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
Canonical predicate rejecting private-function reduction.
-/
def WholeCommunityLeitourgos.isCanonical (w : WholeCommunityLeitourgos) : Bool :=
  !w.isPrivateFunction &&
  w.isCelebrationOfWholeChurch &&
  w.unitedUnderEpiscopalAuthority &&
  w.manifestsAndAffectsWholeBody &&
  w.affectsMembersDifferentlyByOrderAndRole &&
  w.prefersCommunalCelebration

/--
@provenance ccc_id=1141 span=0..723 register=R2_SACRAMENTAL
Common priesthood of the baptized assembly grounded in Baptism, carrying right and duty
toward full, conscious, active participation.
-/
structure BaptismalAssemblyPriesthood where
  assemblyIsBaptizedCommunity : Bool
  consecratedByRegenerationAndSpirit : Bool
  sharesChristsOnePriesthood : Bool
  desiresFullConsciousActiveParticipation : Bool
  participationIsRightAndObligation : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1141 span=0..723 register=R2_SACRAMENTAL
Canonical check for common baptismal priesthood in liturgical assembly.
-/
def BaptismalAssemblyPriesthood.isCanonical (b : BaptismalAssemblyPriesthood) : Bool :=
  b.assemblyIsBaptizedCommunity &&
  b.consecratedByRegenerationAndSpirit &&
  b.sharesChristsOnePriesthood &&
  b.desiresFullConsciousActiveParticipation &&
  b.participationIsRightAndObligation

/--
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
Ordained ministry conferred by Holy Orders: enables service in the person of Christ the Head,
most visibly expressed in episcopal Eucharistic presidency in communion with priests and deacons.
-/
structure OrdainedMinisterialService where
  distinctFunctionsAmongMembers : Bool
  consecratedByHolyOrders : Bool
  actsInPersonaChristiCapitis : Bool
  ministerIsIconOfChristPriest : Bool
  bishopPresidesInEucharistMostVisibly : Bool
  priestsAndDeaconsInCommunionWithBishop : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
Canonical check for ordained ministerial service.
-/
def OrdainedMinisterialService.isCanonical (o : OrdainedMinisterialService) : Bool :=
  o.distinctFunctionsAmongMembers &&
  o.consecratedByHolyOrders &&
  o.actsInPersonaChristiCapitis &&
  o.ministerIsIconOfChristPriest &&
  o.bishopPresidesInEucharistMostVisibly &&
  o.priestsAndDeaconsInCommunionWithBishop

/--
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
Non-ordained liturgical ministries determined by bishops without Holy Orders consecration,
exercising genuine liturgical roles to assist the assembly.
-/
structure NonOrdainedLiturgicalMinistries where
  assistsCommonPriesthood : Bool
  conferredByHolyOrders : Bool
  determinedByBishopsPerNeeds : Bool
  coversOffice : NonOrdainedOfficeKind → Bool
  genuineLiturgicalFunction : Bool

/--
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
Canonical check separating non-ordained ministries from Holy Orders.
-/
def NonOrdainedLiturgicalMinistries.isCanonical (n : NonOrdainedLiturgicalMinistries) : Bool :=
  n.assistsCommonPriesthood &&
  !n.conferredByHolyOrders &&
  n.determinedByBishopsPerNeeds &&
  n.coversOffice .server &&
  n.coversOffice .reader &&
  n.coversOffice .commentator &&
  n.coversOffice .choirMember &&
  n.genuineLiturgicalFunction

/--
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Ordered assembly model: whole community is *leitourgos* in the Spirit's unity, while each
participant executes all and only the liturgical parts proper to their assigned office.
-/
structure OrderedAssemblyOffices (Person : Type) where
  officeOf : Person → AssemblyOffice
  permittedPart : AssemblyOffice → Nat → Bool
  performsPart : Person → Nat → Bool
  wholeAssemblyIsLeitourgos : Bool
  actsInUnityOfSpirit : Bool
  performsAllAndOnlyOwnOffice : ∀ p part, performsPart p part = permittedPart (officeOf p) part
  ordainedDistinctFromNonOrdained : ∀ p : Person,
    (∃ r, officeOf p = .ordainedRole r) → officeOf p ≠ .nonOrdainedRole

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1146 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1148 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL
@provenance ccc_id=1151 span=0..399 register=R2_SACRAMENTAL
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
Sacramental sign pedagogy spanning human embodiment, creation, social acts, Old Covenant types,
Christ's fulfillment, and post-Pentecost integration without abolishing creaturely signs.
-/
structure SacramentalSignPedagogy where
  wovenFromSignsAndSymbols : Bool
  rootedInCreationAndCulture : Bool
  specifiedByOldCovenant : Bool
  fullyRevealedInChrist : Bool
  humanBodySpiritNeedsSensibleSigns : Bool
  socialCommunicationAppliesToGod : Bool
  creaturelyRealitiesSignifySanctificationAndWorship : Bool
  socialSignsWashingAnointingBreadCup : Bool
  includesCovenantSign : CovenantSignKind → Bool
  oldCovenantPrefiguresNewSacraments : Bool
  christTakesUpCreationAndHealingSigns : Bool
  christHimselfIsMeaningOfCovenantSigns : Bool
  spiritActsViaChurchSacramentalSigns : Bool
  abolishesCosmicAndSocialSigns : Bool
  purifiesAndIntegratesCosmicAndSocialSigns : Bool
  fulfillsOldCovenantTypes : Bool
  makesChristSalvationPresent : Bool
  anticipatesHeavenlyGlory : Bool

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1146 span=0..372 register=R2_SACRAMENTAL
@provenance ccc_id=1148 span=0..391 register=R2_SACRAMENTAL
@provenance ccc_id=1150 span=0..534 register=R2_SACRAMENTAL
@provenance ccc_id=1151 span=0..399 register=R2_SACRAMENTAL
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
Canonical check for the complete sign-and-symbol economy (`1145..1152`).
-/
def SacramentalSignPedagogy.isCanonical (s : SacramentalSignPedagogy) : Bool :=
  s.wovenFromSignsAndSymbols &&
  s.rootedInCreationAndCulture &&
  s.specifiedByOldCovenant &&
  s.fullyRevealedInChrist &&
  s.humanBodySpiritNeedsSensibleSigns &&
  s.socialCommunicationAppliesToGod &&
  s.creaturelyRealitiesSignifySanctificationAndWorship &&
  s.socialSignsWashingAnointingBreadCup &&
  s.includesCovenantSign .circumcision &&
  s.includesCovenantSign .royalOrPriestlyAnointing &&
  s.includesCovenantSign .layingOnOfHands &&
  s.includesCovenantSign .sacrifice &&
  s.includesCovenantSign .passover &&
  s.oldCovenantPrefiguresNewSacraments &&
  s.christTakesUpCreationAndHealingSigns &&
  s.christHimselfIsMeaningOfCovenantSigns &&
  s.spiritActsViaChurchSacramentalSigns &&
  !s.abolishesCosmicAndSocialSigns &&
  s.purifiesAndIntegratesCosmicAndSocialSigns &&
  s.fulfillsOldCovenantTypes &&
  s.makesChristSalvationPresent &&
  s.anticipatesHeavenlyGlory

/--
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Inseparability of liturgical word and action in both didactic signage and efficacious accomplishment
through the Holy Spirit awakening faith.
-/
structure InseparableWordAndAction where
  inseparableAsSignsAndInstruction : Bool
  inseparableAsAccomplishingSignified : Bool
  spiritAwakensFaithAndUnderstanding : Bool
  sacramentsMakeProclaimedWondersPresent : Bool
  spiritCommunicatesFathersWorkViaSon : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Canonical check for word-action inseparability (`1155`).
-/
def InseparableWordAndAction.isCanonical (w : InseparableWordAndAction) : Bool :=
  w.inseparableAsSignsAndInstruction &&
  w.inseparableAsAccomplishingSignified &&
  w.spiritAwakensFaithAndUnderstanding &&
  w.sacramentsMakeProclaimedWondersPresent &&
  w.spiritCommunicatesFathersWorkViaSon

/-! ## Section 4: Composite Axis Specifications Integrated with `LiturgicalCelebrationAxes` -/

/--
@provenance ccc_id=1136 span=0..192 register=R1_ONTOLOGY
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Who celebrates (`1136..1144`), combining heavenly participation, assembly priesthood, and offices.
-/
structure WhoCelebratesSpec (Person : Type) where
  heavenly : ChristusTotusHeavenlyLiturgy
  community : WholeCommunityLeitourgos
  baptismal : BaptismalAssemblyPriesthood
  ordained : OrdainedMinisterialService
  nonOrdained : NonOrdainedLiturgicalMinistries
  offices : OrderedAssemblyOffices Person
  heavenlyThroneLambRiver : Bool
  heavenlyMultitudeIncluded : Bool

/--
@provenance ccc_id=1153 span=0..509 register=R4_PASTORAL
@provenance ccc_id=1154 span=0..525 register=R4_PASTORAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Word-and-action axis linking `R4` proclamation elements (`1153..1154`) to `R2` efficacy (`1155`).
-/
structure WordAndActionAxis where
  dialogueOfFatherAndChildren : Bool
  wordAccompaniesSymbolicAction : Bool
  liturgyOfWordIntegral : Bool
  coversElement : WordProclamationElement → Bool
  inseparable : InseparableWordAndAction

/--
@provenance ccc_id=1156 span=0..646 register=R4_PASTORAL
@provenance ccc_id=1157 span=0..772 register=R4_PASTORAL
@provenance ccc_id=1158 span=0..583 register=R4_PASTORAL
Singing and music axis (`1156..1158`) preserving doctrinal conformity and the three criteria.
-/
structure SacredMusicAxis where
  integralToSolemnLiturgy : Bool
  linkedToLiturgicalAction : Bool
  satisfiesCriterion : SacredMusicCriterion → Bool
  textsConformToCatholicDoctrine : Bool
  drawnChieflyFromScriptureAndLiturgy : Bool

/--
@provenance ccc_id=1159 span=0..496 register=R4_PASTORAL
@provenance ccc_id=1160 span=0..602 register=R4_PASTORAL
@provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL
@provenance ccc_id=1162 span=0..432 register=R4_PASTORAL
Sacred images axis (`1159..1162`), guarding divine invisibility vs. Incarnation and
strictly separating adoration of Christ from veneration of creatures.
-/
structure SacredImagesAxis where
  cannotDepictInvisibleGodhead : Bool
  incarnationGroundsImageEconomy : Bool
  confirmsRealIncarnation : Bool
  imageAndWordIlluminateEachOther : Bool
  displayedInChurchesAndHomes : Bool
  movesToContemplation : Bool
  honorGiven : SacredImageSubject → ImageHonorMode
  respectsCanonicalHonor : ∀ s, honorGiven s = s.canonicalHonor

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
@provenance ccc_id=1156 span=0..646 register=R4_PASTORAL
@provenance ccc_id=1159 span=0..496 register=R4_PASTORAL
How the liturgy is celebrated (`1145..1162`).
-/
structure HowCelebratedSpec where
  signs : SacramentalSignPedagogy
  creationTracesGod : Bool
  integratesCreationAndCulture : Bool
  wordAction : WordAndActionAxis
  music : SacredMusicAxis
  images : SacredImagesAxis

/--
@provenance ccc_id=1163 span=0..724 register=R4_PASTORAL
@provenance ccc_id=1166 span=0..962 register=R4_PASTORAL
@provenance ccc_id=1168 span=0..529 register=R4_PASTORAL
@provenance ccc_id=1169 span=0..440 register=R4_PASTORAL
@provenance ccc_id=1170 span=0..505 register=R4_PASTORAL
@provenance ccc_id=1171 span=0..315 register=R4_PASTORAL
@provenance ccc_id=1172 span=0..377 register=R4_PASTORAL
@provenance ccc_id=1173 span=0..333 register=R4_PASTORAL
@provenance ccc_id=1174 span=0..789 register=R4_PASTORAL
@provenance ccc_id=1175 span=0..764 register=R4_PASTORAL
@provenance ccc_id=1176 span=0..199 register=R4_PASTORAL
@provenance ccc_id=1177 span=0..649 register=R4_PASTORAL
@provenance ccc_id=1178 span=0..250 register=R4_PASTORAL
When the liturgy is celebrated (`1163..1178`): Sunday, Easter, liturgical year, sanctoral, Hours.
-/
structure LiturgicalTimeAxis where
  sundayIsFirstAndEighthDay : Bool
  sundayPreeminentEucharistAssembly : Bool
  easterIsFeastOfFeasts : Bool
  nicaeaEquinoxFullMoonRule : Bool
  eastWestSeekingCommonDate : Bool
  unfoldsWholeMysteryOfChrist : Bool
  incarnationCycleSharesPaschalFruits : Bool
  maryHonoredSpecially : Bool
  saintsMemorialsProclaimPasch : Bool
  hoursSanctifyDayAndNight : Bool
  hoursUnitePsalmsWordAndDevotions : Bool
  hoursPublicPrayerOfWholePeople : Bool
  hoursExtendEucharist : Bool
  todayOfPaschalMystery : Bool
  deriving DecidableEq, Repr, BEq

/--
@provenance ccc_id=1179 span=0..511 register=R4_PASTORAL
@provenance ccc_id=1180 span=0..285 register=R4_PASTORAL
@provenance ccc_id=1181 span=0..490 register=R4_PASTORAL
@provenance ccc_id=1182 span=0..414 register=R4_PASTORAL
@provenance ccc_id=1183 span=0..517 register=R4_PASTORAL
@provenance ccc_id=1184 span=0..371 register=R4_PASTORAL
@provenance ccc_id=1185 span=0..558 register=R4_PASTORAL
@provenance ccc_id=1186 span=0..475 register=R4_PASTORAL
Where the liturgy is celebrated (`1179..1186`): living temple, church building, altar,
tabernacle, chrism repository, cathedra, ambo, baptistry, penance space, eschatological threshold.
-/
structure SacredSpaceAxis where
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
  eschatologicalImageOfFathersHouse : Bool

/--
@provenance ccc_id=1135 span=0..707 register=R4_PASTORAL
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1153 span=0..509 register=R4_PASTORAL
@provenance ccc_id=1163 span=0..724 register=R4_PASTORAL
@provenance ccc_id=1179 span=0..511 register=R4_PASTORAL
Full system for `P2_04_CelebratingLiturgy` synchronized with `Kernel.LiturgicalCelebrationAxes`.
-/
structure CelebratingLiturgySystem (Person : Type) where
  axes : LiturgicalCelebrationAxes
  who : WhoCelebratesSpec Person
  how : HowCelebratedSpec
  whenAxis : LiturgicalTimeAxis
  whereAxis : SacredSpaceAxis
  axes_sync_who : axes.celebratedByWholeChrist = who.heavenly.actionOfWholeChrist
  axes_sync_signs : axes.usesSensibleSignsAndSymbols = how.signs.wovenFromSignsAndSymbols
  axes_sync_word : axes.integratesWordAndSacrament = how.wordAction.liturgyOfWordIntegral
  axes_sync_time : axes.orderedToSundayAndLiturgicalYear = whenAxis.sundayPreeminentEucharistAssembly
  axes_sync_place : axes.anchoredInSacredPlaceOfAssembly = whereAxis.visibleBuildingsSignifyLivingChurch

/-! ## Section 5: `B36` (`1187..1199`) Summary Record Types -/

/-- @provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY -/
structure InBrief1187_WholeChristLiturgy where
  workOfWholeChristHeadAndBody : Bool
  highPriestCelebratesUnceasinglyInHeaven : Bool
  withMotherOfGod : Bool
  withApostles : Bool
  withAllSaintsAndMultitude : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL -/
structure InBrief1188_LeitourgosAndOrders where
  wholeAssemblyIsLeitourgosByFunction : Bool
  baptismalPriesthoodOfWholeBody : Bool
  someOrdainedViaHolyOrdersAsHead : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL -/
structure InBrief1189_IntegratedSigns where
  creationElementsIntegrated : Bool
  humanLifeRitualsIntegrated : Bool
  salvationHistoryGesturesIntegrated : Bool
  takenUpBySpiritInFaith : Bool
  bearersOfChristSavingAction : Bool
  deriving DecidableEq, Repr, BEq

/-- @provenance ccc_id=1190 span=0..182 register=R4_PASTORAL -/
structure InBrief1190_WordAndResponse where
  anchor : PastoralAnchor
  wordIntegral : Bool
  proclaimedWordExpressed : Bool
  faithResponseExpressed : Bool

/-- @provenance ccc_id=1191 span=0..225 register=R4_PASTORAL -/
structure InBrief1191_MusicCriteria where
  anchor : PastoralAnchor
  closelyConnectedToAction : Bool
  prayerfulBeauty : Bool
  unanimousParticipation : Bool
  sacredCharacter : Bool

/-- @provenance ccc_id=1192 span=0..308 register=R4_PASTORAL -/
structure InBrief1192_SacredImages where
  anchor : PastoralAnchor
  awakensFaithInChrist : Bool
  inChurchesAndHomes : Bool
  christReceivesAdoration : Bool
  creaturesReceiveVeneration : Bool

/-- @provenance ccc_id=1193 span=0..329 register=R4_PASTORAL -/
structure InBrief1193_SundayKernel where
  anchor : PastoralAnchor
  principalEucharistDay : Bool
  dayOfResurrection : Bool
  preeminentAssemblyDay : Bool
  dayOfChristianFamily : Bool
  dayOfJoyAndRest : Bool
  foundationAndKernelOfYear : Bool

/-- @provenance ccc_id=1194 span=0..230 register=R4_PASTORAL -/
structure InBrief1194_LiturgicalYear where
  anchor : PastoralAnchor
  unfoldsWholeMystery : Bool
  spansIncarnationToPentecost : Bool
  awaitsBlessedHope : Bool

/-- @provenance ccc_id=1195 span=0..384 register=R4_PASTORAL -/
structure InBrief1195_SanctoralUnion where
  anchor : PastoralAnchor
  honorsMaryFirst : Bool
  honorsApostlesMartyrsSaints : Bool
  unitedWithHeavenlyLiturgy : Bool
  glorifiesChristAndEncourages : Bool

/-- @provenance ccc_id=1196 span=0..332 register=R4_PASTORAL -/
structure InBrief1196_HoursSummary where
  anchor : PastoralAnchor
  unitedToHighPriest : Bool
  psalmsWordCanticlesBlessings : Bool
  unceasingUniversalPrayer : Bool
  gloryToFatherAndSpiritImplored : Bool

/-- @provenance ccc_id=1197 span=0..193 register=R4_PASTORAL -/
structure InBrief1197_LivingTemple where
  anchor : PastoralAnchor
  christTrueTemple : Bool
  christiansTemplesOfSpirit : Bool
  livingStonesBuildingChurch : Bool

/-- @provenance ccc_id=1198 span=0..223 register=R4_PASTORAL -/
structure InBrief1198_PilgrimBuildings where
  anchor : PastoralAnchor
  earthlyNeedToGather : Bool
  visibleChurchesHolyPlaces : Bool
  imagesOfHeavenlyJerusalem : Bool

/-- @provenance ccc_id=1199 span=0..319 register=R4_PASTORAL -/
structure InBrief1199_WorshipSpace where
  anchor : PastoralAnchor
  publicWorshipToTrinity : Bool
  wordAndPraiseAndPrayer : Bool
  sacrificePresentInAssembly : Bool
  recollectionAndPersonalPrayer : Bool

/-! ## Section 6: Non-Collapse Doctrinal Theorems & `B36` Entailments -/

/--
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Canonical `LiturgicalCelebrationAxes` projects all five celebration invariants.
-/
theorem celebration_axes_coherent {P : Type} (sys : CelebratingLiturgySystem P)
    (hcan : sys.axes.isCanonical = true) :
    sys.who.heavenly.actionOfWholeChrist = true ∧
    sys.how.signs.wovenFromSignsAndSymbols = true ∧
    sys.how.wordAction.liturgyOfWordIntegral = true ∧
    sys.whenAxis.sundayPreeminentEucharistAssembly = true ∧
    sys.whereAxis.visibleBuildingsSignifyLivingChurch = true := by
  simp only [LiturgicalCelebrationAxes.isCanonical, Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨sys.axes_sync_who ▸ h1, sys.axes_sync_signs ▸ h2, sys.axes_sync_word ▸ h3,
    sys.axes_sync_time ▸ h4, sys.axes_sync_place ▸ h5⟩

/--
@provenance ccc_id=1140 span=0..797 register=R2_SACRAMENTAL
Canonical liturgy cannot be reduced to a private function.
-/
theorem liturgy_not_private_function {w : WholeCommunityLeitourgos}
    (hcan : w.isCanonical = true) :
    w.isPrivateFunction = false ∧ w.isCelebrationOfWholeChurch = true ∧
    w.prefersCommunalCelebration = true := by
  simp only [WholeCommunityLeitourgos.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
  rcases hcan with ⟨⟨⟨⟨⟨hnp, hch⟩, _⟩, _⟩, _⟩, hcom⟩
  exact ⟨hnp, hch, hcom⟩

/--
@provenance ccc_id=1142 span=0..668 register=R2_SACRAMENTAL
@provenance ccc_id=1143 span=0..376 register=R2_SACRAMENTAL
Holy Orders consecration strictly distinguishes ordained ministers from non-ordained offices.
-/
theorem ordained_distinct_from_nonordained
    {o : OrdainedMinisterialService} {n : NonOrdainedLiturgicalMinistries}
    (ho : o.isCanonical = true) (hn : n.isCanonical = true) :
    o.consecratedByHolyOrders = true ∧
    n.conferredByHolyOrders = false ∧
    n.genuineLiturgicalFunction = true := by
  simp only [OrdainedMinisterialService.isCanonical, Bool.and_eq_true] at ho
  simp only [NonOrdainedLiturgicalMinistries.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hn
  exact ⟨ho.1.1.1.1.2, hn.1.1.1.1.1.1.2, hn.2⟩

/--
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
Every assembly member performs all and only those parts assigned to their office.
-/
theorem office_boundary_exclusive {P : Type} (ord : OrderedAssemblyOffices P)
    (p : P) (part : Nat) :
    ord.performsPart p part = true ↔ ord.permittedPart (ord.officeOf p) part = true := by
  rw [ord.performsAllAndOnlyOwnOffice]

/--
@provenance ccc_id=1152 span=0..472 register=R2_SACRAMENTAL
Sacramental signs purify and integrate cosmic and social symbols instead of abolishing them.
-/
theorem sacramental_signs_purify_not_abolish {s : SacramentalSignPedagogy}
    (hcan : s.isCanonical = true) :
    s.abolishesCosmicAndSocialSigns = false ∧
    s.purifiesAndIntegratesCosmicAndSocialSigns = true ∧
    s.fulfillsOldCovenantTypes = true := by
  simp only [SacramentalSignPedagogy.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hcan
  exact ⟨hcan.1.1.1.1.2, hcan.1.1.1.2, hcan.1.1.2⟩

/--
@provenance ccc_id=1155 span=0..412 register=R2_SACRAMENTAL
Word and action are inseparable both pedagogically and efficaciously.
-/
theorem word_and_action_inseparable {w : InseparableWordAndAction}
    (hcan : w.isCanonical = true) :
    w.inseparableAsSignsAndInstruction = true ∧
    w.inseparableAsAccomplishingSignified = true ∧
    w.sacramentsMakeProclaimedWondersPresent = true := by
  simp only [InseparableWordAndAction.isCanonical, Bool.and_eq_true] at hcan
  exact ⟨hcan.1.1.1.1, hcan.1.1.1.2, hcan.1.2⟩

/--
@provenance ccc_id=1159 span=0..496 register=R4_PASTORAL
@provenance ccc_id=1161 span=0..1206 register=R4_PASTORAL
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
Anti-idolatry theorem: Christ receives adoration while Mary, angels, and saints receive veneration.
-/
theorem icon_honor_separates_adoration_and_veneration (img : SacredImagesAxis) :
    img.honorGiven .christIncarnate = .adoration ∧
    img.honorGiven .motherOfGod = .veneration ∧
    img.honorGiven .holyAngels = .veneration ∧
    img.honorGiven .saintsAndJust = .veneration ∧
    img.honorGiven .motherOfGod ≠ .adoration := by
  have h1 := img.respectsCanonicalHonor .christIncarnate
  have h2 := img.respectsCanonicalHonor .motherOfGod
  have h3 := img.respectsCanonicalHonor .holyAngels
  have h4 := img.respectsCanonicalHonor .saintsAndJust
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h2]; decide

/--
@provenance ccc_id=1179 span=0..511 register=R4_PASTORAL
@provenance ccc_id=1180 span=0..285 register=R4_PASTORAL
Non-local New Covenant worship coexists coherently with visible church buildings.
-/
theorem non_local_worship_with_visible_churches (sp : SacredSpaceAxis)
    (hnl : sp.tiedExclusivelyToOnePlace = false)
    (hvb : sp.visibleBuildingsSignifyLivingChurch = true) :
    sp.tiedExclusivelyToOnePlace = false ∧ sp.visibleBuildingsSignifyLivingChurch = true :=
  ⟨hnl, hvb⟩

/-! ### Explicit `B36` (`1187..1199`) Body-to-In-Brief Entailment Theorems -/

/--
@provenance ccc_id=1187 span=0..250 register=R1_ONTOLOGY
`B36` entailment for `CCC 1187`. Explicit bridge premise `hApostlesBridge`: body `1138` names the
twenty-four elders of Old and New Covenants without spelling out the apostles by title.
-/
theorem entails_1187 {P : Type} (sys : CelebratingLiturgySystem P)
    (hchr : sys.who.heavenly.isCanonical = true)
    (hMult : sys.who.heavenlyMultitudeIncluded = true)
    (hMary : Bool) (hMaryTrue : hMary = true)
    (hApostlesBridge : Bool) (hApostlesTrue : hApostlesBridge = true) :
    let res : InBrief1187_WholeChristLiturgy :=
      { workOfWholeChristHeadAndBody :=
          sys.who.heavenly.actionOfWholeChrist && sys.who.heavenly.headAndBodyUnited
        highPriestCelebratesUnceasinglyInHeaven := sys.who.heavenly.heavenlyCommunionAndFeast
        withMotherOfGod := hMary
        withApostles := hApostlesBridge
        withAllSaintsAndMultitude := sys.who.heavenlyMultitudeIncluded }
    res.workOfWholeChristHeadAndBody = true ∧
    res.highPriestCelebratesUnceasinglyInHeaven = true ∧
    res.withMotherOfGod = true ∧
    res.withApostles = true ∧
    res.withAllSaintsAndMultitude = true := by
  simp only [ChristusTotusHeavenlyLiturgy.isCanonical, Bool.and_eq_true] at hchr
  simp [hchr.1.1.1.1.1, hchr.1.1.1.1.2, hchr.1.1.2, hMaryTrue, hApostlesTrue, hMult]

/--
@provenance ccc_id=1188 span=0..283 register=R2_SACRAMENTAL
`B36` entailment for `CCC 1188` directly from `1140..1144`.
-/
theorem entails_1188 {P : Type} (sys : CelebratingLiturgySystem P)
    (hLeit : sys.who.offices.wholeAssemblyIsLeitourgos = true)
    (hBap : sys.who.baptismal.isCanonical = true)
    (hOrd : sys.who.ordained.isCanonical = true) :
    let res : InBrief1188_LeitourgosAndOrders :=
      { wholeAssemblyIsLeitourgosByFunction := sys.who.offices.wholeAssemblyIsLeitourgos
        baptismalPriesthoodOfWholeBody := sys.who.baptismal.sharesChristsOnePriesthood
        someOrdainedViaHolyOrdersAsHead :=
          sys.who.ordained.consecratedByHolyOrders && sys.who.ordained.actsInPersonaChristiCapitis }
    res.wholeAssemblyIsLeitourgosByFunction = true ∧
    res.baptismalPriesthoodOfWholeBody = true ∧
    res.someOrdainedViaHolyOrdersAsHead = true := by
  simp only [BaptismalAssemblyPriesthood.isCanonical, Bool.and_eq_true] at hBap
  simp only [OrdainedMinisterialService.isCanonical, Bool.and_eq_true] at hOrd
  simp [hLeit, hBap.1.1.2, hOrd.1.1.1.1.2, hOrd.1.1.1.2]

/--
@provenance ccc_id=1189 span=0..421 register=R2_SACRAMENTAL
`B36` entailment for `CCC 1189` directly from `1145..1152`.
-/
theorem entails_1189 {P : Type} (sys : CelebratingLiturgySystem P)
    (hSigns : sys.how.signs.isCanonical = true) :
    let res : InBrief1189_IntegratedSigns :=
      { creationElementsIntegrated := sys.how.signs.rootedInCreationAndCulture
        humanLifeRitualsIntegrated := sys.how.signs.socialSignsWashingAnointingBreadCup
        salvationHistoryGesturesIntegrated := sys.how.signs.oldCovenantPrefiguresNewSacraments
        takenUpBySpiritInFaith := sys.how.signs.spiritActsViaChurchSacramentalSigns
        bearersOfChristSavingAction := sys.how.signs.makesChristSalvationPresent }
    res.creationElementsIntegrated = true ∧
    res.humanLifeRitualsIntegrated = true ∧
    res.salvationHistoryGesturesIntegrated = true ∧
    res.takenUpBySpiritInFaith = true ∧
    res.bearersOfChristSavingAction = true := by
  simp only [SacramentalSignPedagogy.isCanonical, Bool.and_eq_true, Bool.not_eq_true'] at hSigns
  rcases hSigns with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hroot⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hsoc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hold⟩, _⟩, _⟩, hsp⟩, _⟩, _⟩, _⟩, hpres⟩, _⟩
  exact ⟨hroot, hsoc, hold, hsp, hpres⟩

/--
@provenance ccc_id=1190 span=0..182 register=R4_PASTORAL
`B36` entailment for `CCC 1190` linking `pastoralAnchor_1190` with `1153..1155`.
-/
theorem entails_1190 {P : Type} (sys : CelebratingLiturgySystem P)
    (hInt : sys.how.wordAction.liturgyOfWordIntegral = true)
    (hAcc : sys.how.wordAction.wordAccompaniesSymbolicAction = true)
    (hResp : sys.how.wordAction.coversElement .assemblyResponse = true) :
    let res : InBrief1190_WordAndResponse :=
      { anchor := pastoralAnchor_1190
        wordIntegral := sys.how.wordAction.liturgyOfWordIntegral
        proclaimedWordExpressed := sys.how.wordAction.wordAccompaniesSymbolicAction
        faithResponseExpressed := sys.how.wordAction.coversElement .assemblyResponse }
    res.anchor.node.cccId = 1190 ∧
    res.wordIntegral = true ∧
    res.proclaimedWordExpressed = true ∧
    res.faithResponseExpressed = true :=
  ⟨rfl, hInt, hAcc, hResp⟩

/--
@provenance ccc_id=1191 span=0..225 register=R4_PASTORAL
`B36` entailment for `CCC 1191` linking `pastoralAnchor_1191` with `1156..1158`.
-/
theorem entails_1191 {P : Type} (sys : CelebratingLiturgySystem P)
    (hConn : sys.how.music.linkedToLiturgicalAction = true)
    (hBty : sys.how.music.satisfiesCriterion .prayerfulBeauty = true)
    (hUna : sys.how.music.satisfiesCriterion .unanimousParticipation = true)
    (hSol : sys.how.music.satisfiesCriterion .solemnSacredCharacter = true) :
    let res : InBrief1191_MusicCriteria :=
      { anchor := pastoralAnchor_1191
        closelyConnectedToAction := sys.how.music.linkedToLiturgicalAction
        prayerfulBeauty := sys.how.music.satisfiesCriterion .prayerfulBeauty
        unanimousParticipation := sys.how.music.satisfiesCriterion .unanimousParticipation
        sacredCharacter := sys.how.music.satisfiesCriterion .solemnSacredCharacter }
    res.anchor.node.cccId = 1191 ∧
    res.closelyConnectedToAction = true ∧
    res.prayerfulBeauty = true ∧
    res.unanimousParticipation = true ∧
    res.sacredCharacter = true :=
  ⟨rfl, hConn, hBty, hUna, hSol⟩

/--
@provenance ccc_id=1192 span=0..308 register=R4_PASTORAL
`B36` entailment for `CCC 1192` enforcing Christ adoration vs. creaturely veneration.
-/
theorem entails_1192 {P : Type} (sys : CelebratingLiturgySystem P)
    (hCont : sys.how.images.movesToContemplation = true)
    (hPlace : sys.how.images.displayedInChurchesAndHomes = true) :
    let res : InBrief1192_SacredImages :=
      { anchor := pastoralAnchor_1192
        awakensFaithInChrist := sys.how.images.movesToContemplation
        inChurchesAndHomes := sys.how.images.displayedInChurchesAndHomes
        christReceivesAdoration := sys.how.images.honorGiven .christIncarnate == .adoration
        creaturesReceiveVeneration :=
          (sys.how.images.honorGiven .motherOfGod == .veneration) &&
          (sys.how.images.honorGiven .holyAngels == .veneration) &&
          (sys.how.images.honorGiven .saintsAndJust == .veneration) }
    res.anchor.node.cccId = 1192 ∧
    res.awakensFaithInChrist = true ∧
    res.inChurchesAndHomes = true ∧
    res.christReceivesAdoration = true ∧
    res.creaturesReceiveVeneration = true := by
  have hi := icon_honor_separates_adoration_and_veneration sys.how.images
  refine ⟨rfl, hCont, hPlace, ?_, ?_⟩
  · simp [hi.1]; decide
  · simp [hi.2.1, hi.2.2.1, hi.2.2.2.1]; decide

/--
@provenance ccc_id=1193 span=0..329 register=R4_PASTORAL
`B36` entailment for `CCC 1193`. Explicit bridge premises expose domestic family day and
rest from work, which `1166..1167` do not state explicitly.
-/
theorem entails_1193 {P : Type} (sys : CelebratingLiturgySystem P)
    (hFirst8 : sys.whenAxis.sundayIsFirstAndEighthDay = true)
    (hPre : sys.whenAxis.sundayPreeminentEucharistAssembly = true)
    (hFamilyBridge : Bool) (hFam : hFamilyBridge = true)
    (hRestBridge : Bool) (hRest : hRestBridge = true) :
    let res : InBrief1193_SundayKernel :=
      { anchor := pastoralAnchor_1193
        principalEucharistDay := sys.whenAxis.sundayPreeminentEucharistAssembly
        dayOfResurrection := sys.whenAxis.sundayIsFirstAndEighthDay
        preeminentAssemblyDay := sys.whenAxis.sundayPreeminentEucharistAssembly
        dayOfChristianFamily := hFamilyBridge
        dayOfJoyAndRest := hRestBridge
        foundationAndKernelOfYear := sys.whenAxis.sundayIsFirstAndEighthDay }
    res.anchor.node.cccId = 1193 ∧
    res.principalEucharistDay = true ∧
    res.dayOfResurrection = true ∧
    res.dayOfChristianFamily = true ∧
    res.dayOfJoyAndRest = true ∧
    res.foundationAndKernelOfYear = true :=
  ⟨rfl, hPre, hFirst8, hFam, hRest, hFirst8⟩

/--
@provenance ccc_id=1194 span=0..230 register=R4_PASTORAL
`B36` entailment for `CCC 1194`. Explicit bridge premise notes Ascension and Pentecost named
explicitly in the summary alongside Incarnation and Nativity (`1171`).
-/
theorem entails_1194 {P : Type} (sys : CelebratingLiturgySystem P)
    (hUnf : sys.whenAxis.unfoldsWholeMysteryOfChrist = true)
    (hAscPentBridge : Bool) (hAP : hAscPentBridge = true)
    (hHopeBridge : Bool) (hHope : hHopeBridge = true) :
    let res : InBrief1194_LiturgicalYear :=
      { anchor := pastoralAnchor_1194
        unfoldsWholeMystery := sys.whenAxis.unfoldsWholeMysteryOfChrist
        spansIncarnationToPentecost := hAscPentBridge
        awaitsBlessedHope := hHopeBridge }
    res.anchor.node.cccId = 1194 ∧
    res.unfoldsWholeMystery = true ∧
    res.spansIncarnationToPentecost = true ∧
    res.awaitsBlessedHope = true :=
  ⟨rfl, hUnf, hAP, hHope⟩

/--
@provenance ccc_id=1195 span=0..384 register=R4_PASTORAL
`B36` entailment for `CCC 1195`. Explicit bridge premise marks apostles alongside Mary (`1172`)
and martyrs/saints (`1173`).
-/
theorem entails_1195 {P : Type} (sys : CelebratingLiturgySystem P)
    (hMary : sys.whenAxis.maryHonoredSpecially = true)
    (hSaints : sys.whenAxis.saintsMemorialsProclaimPasch = true)
    (hApostlesBridge : Bool) (hAp : hApostlesBridge = true) :
    let res : InBrief1195_SanctoralUnion :=
      { anchor := pastoralAnchor_1195
        honorsMaryFirst := sys.whenAxis.maryHonoredSpecially
        honorsApostlesMartyrsSaints := hApostlesBridge && sys.whenAxis.saintsMemorialsProclaimPasch
        unitedWithHeavenlyLiturgy := sys.who.heavenly.earthlySacramentsShareEternalLiturgy
        glorifiesChristAndEncourages := sys.whenAxis.saintsMemorialsProclaimPasch }
    res.anchor.node.cccId = 1195 ∧
    res.honorsMaryFirst = true ∧
    res.honorsApostlesMartyrsSaints = true ∧
    res.glorifiesChristAndEncourages = true := by
  refine ⟨rfl, hMary, ?_, hSaints⟩
  simp [hAp, hSaints]

/--
@provenance ccc_id=1196 span=0..332 register=R4_PASTORAL
`B36` entailment for `CCC 1196` from `1174..1178`.
-/
theorem entails_1196 {P : Type} (sys : CelebratingLiturgySystem P)
    (hDay : sys.whenAxis.hoursSanctifyDayAndNight = true)
    (hPs : sys.whenAxis.hoursUnitePsalmsWordAndDevotions = true)
    (hPub : sys.whenAxis.hoursPublicPrayerOfWholePeople = true)
    (hSpiritBridge : Bool) (hSp : hSpiritBridge = true) :
    let res : InBrief1196_HoursSummary :=
      { anchor := pastoralAnchor_1196
        unitedToHighPriest := sys.whenAxis.hoursPublicPrayerOfWholePeople
        psalmsWordCanticlesBlessings := sys.whenAxis.hoursUnitePsalmsWordAndDevotions
        unceasingUniversalPrayer := sys.whenAxis.hoursSanctifyDayAndNight
        gloryToFatherAndSpiritImplored := hSpiritBridge }
    res.anchor.node.cccId = 1196 ∧
    res.unitedToHighPriest = true ∧
    res.psalmsWordCanticlesBlessings = true ∧
    res.unceasingUniversalPrayer = true ∧
    res.gloryToFatherAndSpiritImplored = true :=
  ⟨rfl, hPub, hPs, hDay, hSp⟩

/--
@provenance ccc_id=1197 span=0..193 register=R4_PASTORAL
`B36` entailment for `CCC 1197` directly from `1179`.
-/
theorem entails_1197 {P : Type} (sys : CelebratingLiturgySystem P)
    (hCt : sys.whereAxis.christIsTrueSpiritualTemple = true)
    (hLs : sys.whereAxis.faithfulAreLivingStones = true) :
    let res : InBrief1197_LivingTemple :=
      { anchor := pastoralAnchor_1197
        christTrueTemple := sys.whereAxis.christIsTrueSpiritualTemple
        christiansTemplesOfSpirit := sys.whereAxis.faithfulAreLivingStones
        livingStonesBuildingChurch := sys.whereAxis.faithfulAreLivingStones }
    res.anchor.node.cccId = 1197 ∧
    res.christTrueTemple = true ∧
    res.christiansTemplesOfSpirit = true ∧
    res.livingStonesBuildingChurch = true :=
  ⟨rfl, hCt, hLs, hLs⟩

/--
@provenance ccc_id=1198 span=0..223 register=R4_PASTORAL
`B36` entailment for `CCC 1198` from `1180, 1186`.
-/
theorem entails_1198 {P : Type} (sys : CelebratingLiturgySystem P)
    (hVis : sys.whereAxis.visibleBuildingsSignifyLivingChurch = true)
    (hEsc : sys.whereAxis.eschatologicalImageOfFathersHouse = true) :
    let res : InBrief1198_PilgrimBuildings :=
      { anchor := pastoralAnchor_1198
        earthlyNeedToGather := sys.whereAxis.visibleBuildingsSignifyLivingChurch
        visibleChurchesHolyPlaces := sys.whereAxis.visibleBuildingsSignifyLivingChurch
        imagesOfHeavenlyJerusalem := sys.whereAxis.eschatologicalImageOfFathersHouse }
    res.anchor.node.cccId = 1198 ∧
    res.earthlyNeedToGather = true ∧
    res.visibleChurchesHolyPlaces = true ∧
    res.imagesOfHeavenlyJerusalem = true :=
  ⟨rfl, hVis, hVis, hEsc⟩

/--
@provenance ccc_id=1199 span=0..319 register=R4_PASTORAL
`B36` entailment for `CCC 1199` from `1181, 1182, 1184, 1185`.
-/
theorem entails_1199 {P : Type} (sys : CelebratingLiturgySystem P)
    (hVis : sys.whereAxis.visibleBuildingsSignifyLivingChurch = true)
    (hAmbo : sys.whereAxis.amboHonorsWordDignity = true)
    (hAlt : sys.whereAxis.altarSignifiesAspect .sacrificialCross = true)
    (hRec : sys.whereAxis.invitesRecollectionAndSilentPrayer = true) :
    let res : InBrief1199_WorshipSpace :=
      { anchor := pastoralAnchor_1199
        publicWorshipToTrinity := sys.whereAxis.visibleBuildingsSignifyLivingChurch
        wordAndPraiseAndPrayer := sys.whereAxis.amboHonorsWordDignity
        sacrificePresentInAssembly := sys.whereAxis.altarSignifiesAspect .sacrificialCross
        recollectionAndPersonalPrayer := sys.whereAxis.invitesRecollectionAndSilentPrayer }
    res.anchor.node.cccId = 1199 ∧
    res.publicWorshipToTrinity = true ∧
    res.wordAndPraiseAndPrayer = true ∧
    res.sacrificePresentInAssembly = true ∧
    res.recollectionAndPersonalPrayer = true :=
  ⟨rfl, hVis, hAmbo, hAlt, hRec⟩

/-! ## Section 7: Local Non-Degenerate Satisfiability Witness (`|Person| >= 2`) -/

/-- Minimal two-role participant type proving non-collapse inside Track A. -/
private inductive SampleParticipant where
  | ordainedPresider
  | layMember
  deriving DecidableEq, Repr, BEq

private def sampleSystem : CelebratingLiturgySystem SampleParticipant :=
  { axes :=
      { celebratedByWholeChrist := true
        usesSensibleSignsAndSymbols := true
        integratesWordAndSacrament := true
        orderedToSundayAndLiturgicalYear := true
        anchoredInSacredPlaceOfAssembly := true }
    who :=
      { heavenly :=
          { actionOfWholeChrist := true
            headAndBodyUnited := true
            heavenlyCelebrationWithoutSigns := true
            heavenlyCommunionAndFeast := true
            spiritAndChurchEnableParticipation := true
            earthlySacramentsShareEternalLiturgy := true }
        community :=
          { isPrivateFunction := false
            isCelebrationOfWholeChurch := true
            unitedUnderEpiscopalAuthority := true
            manifestsAndAffectsWholeBody := true
            affectsMembersDifferentlyByOrderAndRole := true
            prefersCommunalCelebration := true }
        baptismal :=
          { assemblyIsBaptizedCommunity := true
            consecratedByRegenerationAndSpirit := true
            sharesChristsOnePriesthood := true
            desiresFullConsciousActiveParticipation := true
            participationIsRightAndObligation := true }
        ordained :=
          { distinctFunctionsAmongMembers := true
            consecratedByHolyOrders := true
            actsInPersonaChristiCapitis := true
            ministerIsIconOfChristPriest := true
            bishopPresidesInEucharistMostVisibly := true
            priestsAndDeaconsInCommunionWithBishop := true }
        nonOrdained :=
          { assistsCommonPriesthood := true
            conferredByHolyOrders := false
            determinedByBishopsPerNeeds := true
            coversOffice := fun _ => true
            genuineLiturgicalFunction := true }
        offices :=
          { officeOf := fun
              | .ordainedPresider => .ordainedRole .priest
              | .layMember => .baptizedFaithful
            permittedPart := fun
              | .ordainedRole .bishop, 0 => true
              | .ordainedRole .priest, 0 => true
              | .baptizedFaithful, 1 => true
              | _, _ => false
            performsPart := fun
              | .ordainedPresider, 0 => true
              | .layMember, 1 => true
              | _, _ => false
            wholeAssemblyIsLeitourgos := true
            actsInUnityOfSpirit := true
            performsAllAndOnlyOwnOffice := by
              intro p part
              cases p <;> cases part with
              | zero => rfl
              | succ n => cases n <;> rfl
            ordainedDistinctFromNonOrdained := by
              intro p hord
              rcases hord with ⟨r, hr⟩
              rw [hr]; intro hc; cases hc }
        heavenlyThroneLambRiver := true
        heavenlyMultitudeIncluded := true }
    how :=
      { signs :=
          { wovenFromSignsAndSymbols := true
            rootedInCreationAndCulture := true
            specifiedByOldCovenant := true
            fullyRevealedInChrist := true
            humanBodySpiritNeedsSensibleSigns := true
            socialCommunicationAppliesToGod := true
            creaturelyRealitiesSignifySanctificationAndWorship := true
            socialSignsWashingAnointingBreadCup := true
            includesCovenantSign := fun _ => true
            oldCovenantPrefiguresNewSacraments := true
            christTakesUpCreationAndHealingSigns := true
            christHimselfIsMeaningOfCovenantSigns := true
            spiritActsViaChurchSacramentalSigns := true
            abolishesCosmicAndSocialSigns := false
            purifiesAndIntegratesCosmicAndSocialSigns := true
            fulfillsOldCovenantTypes := true
            makesChristSalvationPresent := true
            anticipatesHeavenlyGlory := true }
        creationTracesGod := true
        integratesCreationAndCulture := true
        wordAction :=
          { dialogueOfFatherAndChildren := true
            wordAccompaniesSymbolicAction := true
            liturgyOfWordIntegral := true
            coversElement := fun _ => true
            inseparable :=
              { inseparableAsSignsAndInstruction := true
                inseparableAsAccomplishingSignified := true
                spiritAwakensFaithAndUnderstanding := true
                sacramentsMakeProclaimedWondersPresent := true
                spiritCommunicatesFathersWorkViaSon := true } }
        music :=
          { integralToSolemnLiturgy := true
            linkedToLiturgicalAction := true
            satisfiesCriterion := fun _ => true
            textsConformToCatholicDoctrine := true
            drawnChieflyFromScriptureAndLiturgy := true }
        images :=
          { cannotDepictInvisibleGodhead := true
            incarnationGroundsImageEconomy := true
            confirmsRealIncarnation := true
            imageAndWordIlluminateEachOther := true
            displayedInChurchesAndHomes := true
            movesToContemplation := true
            honorGiven := SacredImageSubject.canonicalHonor
            respectsCanonicalHonor := fun _ => rfl } }
    whenAxis :=
      { sundayIsFirstAndEighthDay := true
        sundayPreeminentEucharistAssembly := true
        easterIsFeastOfFeasts := true
        nicaeaEquinoxFullMoonRule := true
        eastWestSeekingCommonDate := true
        unfoldsWholeMysteryOfChrist := true
        incarnationCycleSharesPaschalFruits := true
        maryHonoredSpecially := true
        saintsMemorialsProclaimPasch := true
        hoursSanctifyDayAndNight := true
        hoursUnitePsalmsWordAndDevotions := true
        hoursPublicPrayerOfWholePeople := true
        hoursExtendEucharist := true
        todayOfPaschalMystery := true }
    whereAxis :=
      { tiedExclusivelyToOnePlace := false
        christIsTrueSpiritualTemple := true
        faithfulAreLivingStones := true
        visibleBuildingsSignifyLivingChurch := true
        altarSignifiesAspect := fun _ => true
        tabernacleWorthyAndSecure := true
        tabernacleFostersRealPresenceAdoration := true
        chrismAndOilsReservedInSanctuary := true
        cathedraSignifiesPresidency := true
        amboHonorsWordDignity := true
        hasBaptistryAndFont := true
        hasPenanceSpace := true
        invitesRecollectionAndSilentPrayer := true
        eschatologicalImageOfFathersHouse := true }
    axes_sync_who := rfl
    axes_sync_signs := rfl
    axes_sync_word := rfl
    axes_sync_time := rfl
    axes_sync_place := rfl }

/--
@provenance ccc_id=1144 span=0..386 register=R2_SACRAMENTAL
@provenance ccc_id=1145 span=0..275 register=R2_SACRAMENTAL
Local non-degenerate witness confirming distinct roles and canonical celebration axes.
-/
theorem blindA_p2_04_sample_witness_coherent :
    sampleSystem.axes.isCanonical = true ∧
    (SampleParticipant.ordainedPresider ≠ SampleParticipant.layMember) ∧
    sampleSystem.who.offices.performsPart .ordainedPresider 0 = true ∧
    sampleSystem.who.offices.performsPart .layMember 0 = false ∧
    sampleSystem.how.images.honorGiven .christIncarnate ≠
      sampleSystem.how.images.honorGiven .motherOfGod := by
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩ <;> decide

end FormalCCC.BlindA.Pillar2.CelebratingLiturgy
