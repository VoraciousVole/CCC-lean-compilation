# System Architecture — `CCC-lean-compilation`

## 1. Mission & Verification Philosophy

`CCC-lean-compilation` conducts an end-to-end, machine-verified **philosophical, structural, and logical self-coherence audit** of the entire *Catechism of the Catholic Church* (CCC), spanning all four pillars and all **2,865 numbered paragraphs** (`1..2865`). Verification combines **Lean 4** (`leanprover/lean4:v4.36.0`) constructive formalization with complementary finite-model and SMT checks via **Z3** (`5.5.0`).

### Anti-Theater & Constructive Consistency Laws
1. **Zero `sorry` / `admit` / Custom Doctrinal `axiom`s:** Every verified Lean module under `FormalCCC/` compiles with zero `sorry`, zero `admit`, and zero custom doctrinal `axiom`, `constant`, or `opaque` declarations. Only Lean 4 core / Classical kernel foundations are permitted.
2. **Doctrinal Systems as `structure` / `class` Definitions:** Theological, sacramental, and moral subsystems are packaged as Lean `structure` or `class` types rather than bare axioms, preventing inconsistent premises from silently compiling.
3. **Inhabited Non-Trivial Model Witnesses ($|D| > 1$):** Every doctrinal `structure`/`class` (and `GlobalCoherence`) is paired with an explicit constructive model witness in `FormalCCC/Models/` proving domain cardinality $|D| > 1$ and distinctness of canonical persons, states, or moral objects (`@non_trivial_witness`), ruling out vacuous 1-element collapse.
4. **The *"In Brief"* Entailment Oracle:** Body paragraphs in each thematic section are tested for deductive entailment of their concluding *"In Brief"* summary paragraphs (`81` contiguous blocks totaling `548` paragraphs). Any unstated Scholastic or philosophical bridge lemma required to close an entailment is isolated explicitly in `FormalCCC/ImplicitPremises/` (`IP-<NNN>`).
5. **Adversarial Heresy-Mutant Refutation (`MUT-<NNN>`):** Every doctrinal cluster is tested against formal counter-positions in `FormalCCC/Mutants/` encoded as `Mutant_<Name>` predicates paired with compiled refutation theorems (`CanonicalModel -> ¬ Mutant_<Name>`).

---

## 2. Four-Register Formal Architecture

Flattening metaphysical dogma, juridical sacramental rules, moral-action norms, and liturgical/homiletic prose into a single untyped predicate calculus introduces false contradictions and vacuous formalizations. Every paragraph (`1..2865`) is classified upfront into one primary register (with optional secondary registers):

| Register | Dominant Corpus Locus | Logical Treatment & Core Guardrails |
| :--- | :--- | :--- |
| **`R1_ONTOLOGY`** | Part One (*Profession of Faith*, plus metaphysical foundations throughout) | Sorted metaphysical and dogmatic logic. Separates Essence (`Ousia`) from Person / Subsistent Relation (`Hypostasis`) per CCC 253–255, models primary vs. secondary causality, treats evil as privation of due good, and enforces analogical predication per CCC 41–43. |
| **`R2_SACRAMENTAL`** | Part Two (*Celebration of the Christian Mystery*) | State-transition and juridical validity automata. Separates **matter, form, minister, intention, and recipient disposition**, and enforces the structural distinction between **validity** (*ex opere operato*), **liceity**, and **fruitfulness**. |
| **`R3_DEONTIC`** | Part Three (*Life in Christ*) | Moral-action and deontic calculus. Models the moral triad of **object, intention, and circumstances** (CCC 1750–1756), intrinsic evil vs. prudential weighting, double effect, and objective morality vs. subjective culpability modifiers. |
| **`R4_PASTORAL`** | Part Four (*Christian Prayer*) & typological/homiletic/liturgical prose | 100% anchored in `FormalCCC/Structure/` and `data/graph/structural_index.json` with verified cross-references, footnotes, and register rationale. Vacuous `True` theorems are prohibited. |

---

## 3. Lean 4 Namespace & Directory Architecture

```text
FormalCCC.lean                  -- Root module (auditSchemaVersion = "1.0.0", expectedParagraphCount = 2865)
FormalCCC/
  Kernel/                       -- Shared foundational types & cross-pillar interfaces (Kernel Architect only)
  Structure/                    -- Complete 2,865-node typed citation DAG, hierarchy paths, registers, In-Brief links
  BlindA/                       -- Epistemically isolated Track A autoformalizations (reads Kernel/ + Structure/ only)
  BlindB/                       -- Epistemically isolated Track B autoformalizations (reads Kernel/ + Structure/ only)
  Adjudicated/                  -- Equivalence proofs (A <-> B), locked signatures, In-Brief entailment proofs
  ImplicitPremises/             -- Cataloged background Scholastic/philosophical bridge lemmas (IP-<NNN>)
  Models/                       -- Inhabited non-trivial (|D| > 1) model witnesses (@non_trivial_witness)
  Mutants/                      -- Adversarial historical heresy-mutant refutation theorems (@mutant id=MUT-<NNN>)
  GlobalCoherence.lean          -- Cross-pillar integration theorem & unified inhabited non-trivial model witness
```

### 3.1 `FormalCCC/Kernel/` Foundations
1. **Trinitarian Essence vs. Subsistent Relation (CCC 253–255):** Separate carrier types for divine Essence (`Ousia`) and Persons/Hypostases (`Hypostasis`) with relation-of-origin projections, ensuring distinctness of Father, Son, and Holy Spirit cannot collapse via untyped equality transitivity (`Father = God ∧ Son = God ⇏ Father = Son`).
2. **Analogical Predication (CCC 41–43 / Lateran IV):** Indexed predicate families, typeclasses, and explicit analogical bridge laws separating Creator and creature domains so spatiotemporal creaturely bounds never leak univocally into divine attributes.
3. **Sacramental Transition Automaton:** Typed configurations separating minister, valid matter, valid form, ministerial intention, and recipient disposition (faith/obstacles), deriving three independent outcomes: `isValid` (*ex opere operato*), `isLicit`, and `isFruitful`.
4. **Moral-Action Calculus (CCC 1750–1756):** Typed `MoralAct` structures decomposing `object`, `intention`, and `circumstances`, distinguishing intrinsically disordered objects from circumscribable double-effect conditions and subjective culpability modifiers.
5. **Cross-Pillar Bridge Interfaces:** Typeclass/structure projections linking Part One ontology (grace, intellect, free will), Part Two *ex opere operato* sacramental efficacy, and Part Three moral accountability and virtue.

### 3.2 `FormalCCC/Structure/` (2,865-Node Citation DAG)
Represents all 2,865 numbered paragraphs, their 4-pillar mappings (`1..4`), hierarchy breadcrumbs, *In Brief* block boundaries (`81` blocks, `548` nodes), margin cross-reference edges, categorized footnote citations (`SCRIPTURE`, `COUNCIL`, `PAPAL`, `PATRISTIC`, `CANON_LAW`, `LITURGICAL`, `OTHER`), and register classifications—mirroring `data/graph/structural_index.json` without embedding copyrighted body text.

### 3.3 Epistemic Isolation (`BlindA/` vs. `BlindB/`), Adjudication & Adversarial Suite
- **Strict Read/Write Partitioning:** `BlindA` workers may write only under `FormalCCC/BlindA/` and are forbidden from listing, reading, grepping, or importing `FormalCCC/BlindB/` or `FormalCCC/Adjudicated/` (and symmetrically for `BlindB` against `BlindA`/`Adjudicated`). Enforced statically by `scripts/verify_gate.py`.
- **Adjudication & Signature Locking (`Adjudicated/`):** Equivalence verifiers test semantic equivalence (`A ↔ B` / structural isomorphism or Z3/Lean counterexample search) across dual-blind tracks, record semantic/scope divergences in `data/graph/divergences.jsonl`, and freeze canonical theorem signatures prior to any proof-completion pass.
- **Provenance Tags:** Every formal declaration translating CCC text carries `/-! @provenance ccc_id=<1..2865> span=<start..end> register=<R1_ONTOLOGY|R2_SACRAMENTAL|R3_DEONTIC|R4_PASTORAL> -/`.
- **Implicit Premises (`ImplicitPremises/`):** Every missing deductive bridge lemma needed to prove body-to-*In Brief* entailment or cross-pillar integration is named `IP-<NNN>` with `@implicit_premise id=IP-<NNN> tradition="..." bridges_ccc=[...]`, and tested for non-redundancy.
- **Models & Mutants (`Models/` & `Mutants/`):** Constructive model witnesses (`@non_trivial_witness`) prove satisfiability and anti-collapse ($|D| > 1$); adversarial heresy-mutant modules (`@mutant id=MUT-<NNN>`) prove `¬ Mutant_<Name> M` across historical counter-positions (Modalism, Arianism, Subordinationism, Nestorianism, Monophysitism, Pelagianism, Semi-Pelagianism, Donatism, *ex opere operantis*-only sacramental validity, moral proportionalism, and 1-element collapse).

---

## 4. Toolchain & Pinned Dependencies

### 4.1 Lean 4 & Lake
- **Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.36.0`
  - Compiler: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - Build tool: `Lake version 5.0.0-src+611c117 (Lean version 4.36.0)`
  - Version manager: `elan 4.5.0 (36ddaff58 2026-11-30)` with `/usr/local/bin/{elan,lean,lake}` symlinks pointing to `/home/antigravity/.elan/bin/{elan,lean,lake}`.
- **Build Configuration (`lakefile.lean`):**
  - Package: `«ccc-lean-compilation»` (`version := v!"0.1.0"`)
  - Default target: `lean_lib FormalCCC` with `globs := #[.one `FormalCCC, .submodules `FormalCCC]`
  - Dependencies (`lake-manifest.json`): `packages: []` (zero external Lean package dependencies, ensuring fast deterministic compilation and self-contained reproducibility).

### 4.2 Python 3.12.16 & Solver Stack (`requirements.txt`)
- `z3-solver==5.5.0.0` (Z3 `5.5.0` SMT/finite-model verification)
- `jsonschema==4.26.0` (Draft 2020-12 schema validation)
- `beautifulsoup4==4.15.0` & `lxml==6.2.1` (deterministic DOM extraction & HTML cross-verification)
- `requests==2.34.2` & `httpx==0.29.0` (pinned source acquisition)
- `pypdf==7.3.1` (auxiliary PDF inspection if needed)
- `networkx==3.7` (citation DAG, centrality, SCC/cycle, and topological analysis)
- `pytest==9.2.0` (pipeline & gate verification tests)

---

## 5. Corpus Provenance & Deterministic Normalization Specification

All `383` raw source files reside solely inside `.gitignore`d `data/raw/` and are verified deterministically against `data/provenance.lock.json` (`157,396` bytes, SHA-256 `93c79ffef1110cda52049705e6b0d5d762b135dc91d719138726392109ffe55c`) by `scripts/acquire_and_normalize.py`. Lockfile `sources` entries are purely declarative (no ephemeral cache flags): `380` byte-stable sources enforce strict raw byte `sha256` (`verification_mode: "sha256"`), while the `3` Vatican `catechism_lt` HTML witnesses enforce strict `canonical_text_sha256` (`verification_mode: "canonical_text_sha256"`) over whitespace-collapsed NFC Latin body text (stripping `<script>`/`<style>` and CDN-volatile Vatican header navigation anchors `latin_index.html` / `index_lt.htm` banner) so non-semantic Vatican CDN HTML wrapper rewrites never break cold reproduction while any Latin textual change still fails loudly.

### 5.1 Pinned Primary & Reference Sources

| Local Path (`data/raw/...`) | Upstream Pinned Origin | Bytes | SHA-256 *(Lock-Time Raw / Canonical Text)* | Role |
| :--- | :--- | ---: | :--- | :--- |
| `hjorthjort/catechism-graph.json` | `hjorthjort/catechism-core@aa1dfdf901cc05d513fa3322854cc9f06bfedb34` | 7,720,912 | `387f6f0674011b89365b328e78d659bc8b68519494251cd845cff2f433e28594` | Primary structured corpus (2,865 nodes) |
| `vatican_eng0015/_INDEX.HTM` + 374 pages (`__P1.HTM`..`__PAE.HTM`) | `www.vatican.va/archive/ENG0015/` | 38,941 *(index)* | `92199edc96afdb8d76df6682fced3a2e631f786c2d171abfed49a3dc64e3e05d` *(index)* | Official Vatican English HTML witness (`sha256` across all 375 files) |
| `vatican_lt/index_lt.htm` | `www.vatican.va/archive/catechism_lt/index_lt.htm` | 71,124 | `fb1067cfc34227c1eee2f9806aa05e468a323d6ef8eb9d79dbc79d48456487b2` *(canonical text: `25b9cb2acd8ddd315de1633ddca12b582749eb5dbb7acda3f40eaaa2c318166e`)* | Vatican Latin *Editio Typica* index (`canonical_text_sha256`) |
| `vatican_lt/p3s2c2a7_lt.htm` | `www.vatican.va/archive/catechism_lt/p3s2c2a7_lt.htm` | 45,356 | `0ba177d3cca0bb5172704e3e23f793ea2bc409a9ffd6b6c7c4a6504560a91e52` *(canonical text: `87ea4a28748e32c54eeeb57c2517003a20cfd12786a5b5e3fbdb75d5188cbbcd`)* | Latin witness for CCC 2436 sentence 1 (`canonical_text_sha256`) |
| `vatican_lt/p3s2c2a5_lt.htm` | `www.vatican.va/archive/catechism_lt/p3s2c2a5_lt.htm` | 49,304 | `186fda6b74d2a644a558cc5edf5e3a47c5abbb95ba4b65d278d855d3f459793e` *(canonical text: `6e54220810546122d5c153212d7b1ac164ef06697e60ffc75284c8f27407f766`)* | Latin witness for 2018 CCC 2267 revision (`canonical_text_sha256`) |
| `vatican_2018/...penadimorte_en.html` | Vatican CDF 2018 Rescriptum (EN) | 8,502 | `fa5cea2c6e6ca13bb5a292abcb10598388963a8e1a0aaa7e46cbf93676df932c` | Authoritative 2018 CCC 2267 English text |
| `vatican_2018/...penadimorte_la.html` | Vatican CDF 2018 Rescriptum (LA) | 8,594 | `6078b43bd1024ce7b2d51789ccfdcee3b028402c8a4470f6347d79f93f5a058e` | Authoritative 2018 CCC 2267 Latin text |
| `nossbigg/ccc.json` | `nossbigg/catechism-ccc-json@v0.0.2` | 2,779,722 | `adf88ebe79be36ce56dc23554410fea1f5efe4d92d290d6d0634243bd9e030a7` | 1997 *Editio Typica* baseline (`toc-305` CCC 2267 SHA-256 `5f54edf39527ca1a2a3bac076af7c386db995056cd7027cbd200b3456d1b85b9`) |
| `carteratate/catechism_corrections.json` | `carteratate/body-of-christ@9618a33d71082d3886c2a8c1c8dd2986487a3c68` | 294,679 | `7fb9f90a4feb121bece7fc7139612b70e0d105f01402ea52df9709d98fd4e39d` | Pinned editorial, OCR & `1061–1065` footnote errata |

### 5.2 Deterministic Normalization & Patch Rules
1. **`node.textHtml` DOM Extraction:** Text is extracted deterministically from `node["textHtml"]` (never pre-flattened `node["text"]`) by removing footnote superscript links (`<a><sup>N</sup></a>`), unwrapping `<a class="inline-citation">` while preserving parenthetical inline citations, converting `<p>` boundaries to `\n\n`, `<br>` / `</li>` to `\n`, `<li>` to `\n- `, and `<span class="table">` to `\n`, collapsing horizontal whitespace, normalizing to **Unicode NFC**, and preserving ASCII straight quotes (`"` and `'`).
2. **Prologue Schema Mapping:** Paragraphs `1..25` (*Prologue*) map to `pillar = 1` with `hierarchy_path[0] = "Prologue"` to conform strictly to `schemas/corpus_and_provenance.schema.json` (`pillar` enum `[1, 2, 3, 4]`), yielding pillar totals: Pillar 1 = `1,065` (`25` Prologue + `1,040` *Profession of Faith*), Pillar 2 = `625`, Pillar 3 = `867`, Pillar 4 = `308`.
3. **Dynamic CCC `2267` Revision & Baseline Check:** The 2018 3-paragraph revised text is parsed dynamically from `cdf_2018_en.html` with ASCII straight quotes restored, verified word-for-word against `node[2267]`, preserving `margin_cross_refs = [2306]` and footnote `68` (`11 October 2017`). Simultaneously, the 1997 *Editio Typica* text in `nossbigg/ccc.json` (`toc-305`) is verified against SHA-256 `5f54edf39527ca1a2a3bac076af7c386db995056cd7027cbd200b3456d1b85b9` and the Latin 2018 revision is confirmed in `p3s2c2a5_lt.htm` and `cdf_2018_la.html`.
4. **Dynamic CCC `1061–1065` Footnote Reconciliation:** Shifted CCR footnote records on `1061`, `1063`, `1064`, and `1065` are dynamically replaced from `carteratate/catechism_corrections.json` (`footnote_lists`: `1061 -> [646]`, `1063 -> [647, 648]`, `1064 -> [649]`, `1065 -> [650, 651, 652]`) and cross-verified against Vatican `ENG0015/__P2S.HTM` (`644–649`; `652` documented USCCB print note).
5. **Dynamic Textual & OCR Errata Reconciliation (`63` Paragraphs):** Using `carteratate/catechism_corrections.json` (pinned SHA-256 `7fb9f90a4feb121bece7fc7139612b70e0d105f01402ea52df9709d98fd4e39d`), `scripts/acquire_and_normalize.py` dynamically applies `60` verified non-retranslation entries (`11` auto-selected `"why"` categories + `49` `(ccc_id, sha256(find)[:16])` keys, excluding `33` post-2011 Roman Missal retranslations and validated against Vatican *Editio Typica* Latin) plus `6` generic mechanical regex fixes (`119, 529, 561, 2583, 2616, 2657`) with unique-match assertions (`count == 1`). Across **`63` reconciled paragraphs** (`9, 30, 47, 53, 119, 186, 197, 232, 258, 401, 405, 425, 426, 430, 515, 529, 548, 561, 673, 696, 702, 797, 978, 1106, 1113, 1136, 1170, 1289, 1300, 1367, 1372, 1405, 1434, 1471, 1475, 1477, 1567, 1584, 1617, 1965, 2103, 2289, 2296, 2309, 2352, 2425, 2559, 2573, 2583, 2616, 2648, 2657, 2697, 2701, 2704, 2710, 2711, 2731, 2757, 2825, 2830, 2845, 2854`), this restores omitted clauses/words (`702, 1289, 1477, 2296, 2352, 2731`), repairs doctrinal/grammatical/OCR corruptions (`258` singular essence alignment, `1300` Greek accent quote normalization, `1405/1584` `cl`/`d` OCR, `1965`, `2309`, `2425`, `2583`, `2830`, `2845`), normalizes punctuation/hyphens/embedded headings (`425, 529, 561, 1471, 2103, 2616, 2657`, etc.), and appends `edition_note` metadata (preserving existing notes such as `CCC 9` via `"; "` joining). Post-normalization invariants across all `2,865` paragraphs assert `0` curly quotes (`U+2018..U+201D`), `0` paragraphs lacking terminal `[.!?:]`, `0` HTML `<`/`>`, `0` double spaces, and `100%` NFC.
6. **Corpus & Cross-Verification Output Metrics (`data/normalized/paragraphs.jsonl`):**
   - **Normalized Output:** `2,865` contiguous UTF-8 NFC JSONL records (`1..2865`), `4,597,435` bytes, SHA-256 `def4722e69994cb5acb620629bfb9e42c1a7a49812e2c217598ff5f07ebc9653`.
   - ***In Brief* Summary Blocks:** `548` paragraphs (`is_in_brief = true`) organized across `81` contiguous blocks.
   - **Footnotes:** `4,021` total footnotes (`3,710` `body`, `215` `inline`, `96` `heading`), zero within-node duplicate `footnote_num`.
   - **Vatican `ENG0015` 374-Page Cross-Check:** `2,865 / 2,865` paragraphs extracted (`0` missing, `0` duplicates):
     - `2,712` exact folded-word matches (including `2267` after stripping inline `[Francis, ..., 2017]` attribution, and `8` nodes where `ENG0015` fused the next heading onto `<p>`).
     - `1` confirmed Vatican `ENG0015` dropped-sentence defect at `2436` (`__P8D.HTM` omits paragraph 1, verified authentic in Latin `p3s2c2a7_lt.htm`).
     - `152` minor/edition variants (`52` `ocr_or_1_to_1_lexical_variant`, `41` `spacing_concatenation_or_minor_variant`, `59` `edition_1994_vs_1997_or_epigraph_variant`), reflecting both `1994` vs. `1997` edition differences and upstream `ENG0015` print/OCR errors exposed after textual errata reconciliation (e.g., `258, 1405, 1584, 2583, 2616, 2701, 2710, 2731, 2830, 2845`).

---

## 6. Schema Strictness & Open-Source Copyright Hygiene

1. **Closed Draft 2020-12 Schema (`schemas/corpus_and_provenance.schema.json`):** Enforces `"additionalProperties": false` at the top level, `ParagraphStructuralNode`, and `FootnoteCitation`. Therefore, `data/graph/structural_index.json` stores strictly the closed structural manifest (`schema_version`, `edition`, `paragraph_count`, `paragraphs`), while derived graph metrics (centrality rankings, cluster partitions, dead/circular reference audit reports, and dual-blind semantic divergences) are stored in sibling files under `data/graph/` (e.g., `centrality_and_clusters.json`, `audit_findings.json`, `divergences.jsonl`).
2. **Copyright & Build Exclusion (`.gitignore`):** `data/raw/`, `data/normalized/`, `data/cache/`, `.lake/`, `build/`, `*.pdf`, `*.olean`, `*.ilean`, `*.trace`, and `*.hash` are strictly ignored by Git, while `!data/provenance.lock.json` and `!data/graph/**` remain tracked. No copyrighted full-corpus CCC prose is ever committed to Git or embedded in `.lean` / `.md` / `.json` tracked artifacts; downstream users reconstruct `data/normalized/paragraphs.jsonl` deterministically via `REPRODUCE.md`.
3. **Automated Enforcement (`scripts/verify_gate.py`):** Checks `git ls-files` against forbidden prefixes/suffixes, scans comment- and string-stripped `.lean` files for `\b(sorry|admit|axiom)\b` and cross-blind imports (`BlindA` vs. `BlindB`/`Adjudicated`), validates 100% `1..2865` coverage, and runs `lake build`.
