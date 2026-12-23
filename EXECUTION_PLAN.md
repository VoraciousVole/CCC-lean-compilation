# Execution Plan — `CCC-lean-compilation`

## 1. Current Checkpoint Status

- **Current Phase:** `PHASE_4_VERIFIED` (pending final whole-project `5/5` verification wave & atomic commit `chore(gate): verify phase 4`)
- **Active Wave:** `null` (All 4 Pillars + `FormalCCC/GlobalCoherence.lean` unified over `Ω₀`: `77` substantive adjudicated clusters + `7` pure-`R4_PASTORAL` structural clusters = `84` MECE clusters covering `CCC 1..2865`)
- **Verified Baseline:**
  - Toolchain: `leanprover/lean4:v4.36.0` (`Lake 5.0.0-src+611c117`, `elan 4.5.0`), Python `3.12.16`, Z3 `5.5.0` (`z3-solver==5.5.0.0`).
  - Corpus: `2,865 / 2,865` normalized paragraphs (`data/normalized/paragraphs.jsonl`, `4,597,435` bytes, SHA-256 `def4722e69994cb5acb620629bfb9e42c1a7a49812e2c217598ff5f07ebc9653`), locked across `383` raw sources in `data/provenance.lock.json` (`157,396` bytes, SHA-256 `93c79ffef1110cda52049705e6b0d5d762b135dc91d719138726392109ffe55c` — enforcing strict raw `sha256` on all `380` byte-stable sources and `canonical_text_sha256` on the `3` Vatican `catechism_lt` witnesses for CDN HTML wrapper resilience), with `63` verified textual/OCR errata reconciled (`60` pinned/auto-why entries from `carteratate/catechism_corrections.json` SHA-256 `7fb9f90a4feb121bece7fc7139612b70e0d105f01402ea52df9709d98fd4e39d` + `6` mechanical regex fixes) and cross-verified against Vatican `ENG0015` (374 pages: `2,712` exact folded matches, `1` `2436` defect, `152` minor/edition variants), `catechism_lt`, CDF 2018 `2267`, and `nossbigg` 1997 baseline.
  - **Phase 1 Baseline:** `2,865 / 2,865` classified paragraphs (`R1_ONTOLOGY: 960`, `R3_DEONTIC: 794`, `R4_PASTORAL: 584`, `R2_SACRAMENTAL: 527`), `4,021 / 4,021` footnotes categorized across `7` schema categories (`SCRIPTURE=2,288, COUNCIL=852, PATRISTIC=298, PAPAL=188, OTHER=164, CANON_LAW=138, LITURGICAL=93`), `81` *In Brief* blocks (`548` nodes) bidirectionally mapped (`0` cycles/self-links), `3,314` cross-ref edges (`213` non-trivial SCCs), `84` MECE thematic clusters (`Tier 1=39, Tier 2=32, Tier 3=13`), and compiled `FormalCCC/Structure/*.lean` (`2,865` `@provenance` tags, `0` `sorry`/`axiom`, `0` warnings).
  - **Phase 2 Baseline (`92eff3b`):** `FormalCCC/Kernel/` (`Core`, `Ontology`, `Sacramental`, `Deontic`, `Pastoral` + `Kernel.lean`), `3` Tier-1 pilots (`P1_09_Trinity_TheFather` 36 paras, `P2_07_SacramentOfBaptism` 72 paras, `P3_05_MoralityOfHumanActs` 13 paras) across `BlindA`/`BlindB`/`Adjudicated`/`ImplicitPremises`/`Models`/`Mutants`, `7` Adjudicated structures, `36` `IP-` implicit premises (`@implicit_premise`), `48` divergence records in `data/graph/divergences.jsonl`, `9` `@non_trivial_witness` theorems (`|D| > 1`), `23` `@mutant` refutations, `4,823` `@provenance` tags across `37` `FormalCCC` Lean source files (`FormalCCC.lean` + `36` modules under `FormalCCC/`), `76` `lake build` jobs with `0` warnings, and `python3 scripts/verify_gate.py --phase 2` passing.
  - **`M3.1` Pillar 1 & `M3.1-SPINE` (`f77a385`, `3493cec`, `5/5` Verified):** `FormalCCC/Kernel/CreedExt.lean`, `34` adjudicated clusters (`CCC 1..1065` + 2 Pillar 2/3 pilots), `FormalCCC/Models/CanonicalUniverse.lean` (`Ω₀`), `5` wave-sharded spine bundles (`PilotsSpine`, `Pillar1W1A..D`), `FormalCCC/Models/Pillar1/Pillar1Coherence.lean`, `164/164` Pillar 1 mutants counterfeit-satisfiable, unanimous `5/5` sign-off.
  - **`M3.2` Pillar 2 (`9213046`, `5/5` Verified):** `FormalCCC/Kernel/SacramentsExt.lean`, `13` new direct-`Ω₀` Pillar 2 clusters (+ `P2_07` pilot + `P2_15` pure-`R4_PASTORAL` anchor), `Spine/Pillar2W2{A,B}.lean`, `FormalCCC/Models/Pillar2/Pillar2Coherence.lean`, unanimous `5/5` sign-off.
  - **`M3.3` Pillar 3 (`dd904a8`, `5/5` Verified):** `FormalCCC/Kernel/MoralLawExt.lean`, `24` new direct-`Ω₀` Pillar 3 clusters (+ `P3_05` pilot + `P3_01` pure-`R4_PASTORAL` anchor), `71` adjudicated clusters, `443` `IP-` implicit premises, `561` mutant refutations, `Spine/Pillar3W3{A..D}.lean`, `FormalCCC/Models/Pillar3/Pillar3Coherence.lean`, `860` `lake build` jobs (`0` warnings), `429/429` `.olean` parity, unanimous `5/5` sign-off.
  - **`M3.4` Pillar 4 & Phase 3 Gate (`PHASE_3_VERIFIED`):** `FormalCCC/Kernel/Prayer.lean`, additive Pillar 4 `Ω₀` extensions (`WIT-SPINE-119`), `6` new direct-`Ω₀` Pillar 4 clusters (`P4_01, P4_04, P4_05, P4_08, P4_10, P4_11`, `196` paras, `73` counterfeit-satisfiable mutants, `44` new `IP-` premises, `26` new divergences -> `508` total), `5` pure-`R4_PASTORAL` clusters (`P4_02, P4_03, P4_06, P4_07, P4_09`, `112` paras) anchored in `Structure/Pillar4.lean`, `Spine/Pillar4W4A.lean` (`WIT-SPINE-120..121`), `Pillar4/Pillar4Coherence.lean` (`WIT-SPINE-122..123`).
  - **Gate 3 Build & Hygiene (`409c182`):** `lake build` (`926` jobs, `0` warnings, `0` errors), `462/462` regular-file `.olean`/`.ilean` parity (`symlinks=0`), live `Lean.collectAxioms` (`754` constants checked, `bad=0`), `verify_gate.py --phase 3` exit `0` (`lean_files=461`, `provenance_tags=36,641`, `non_trivial_witnesses=293`, `mutant_refutations=634`, `implicit_premises=487`), `0` multi-file `WIT`/`MUT`/`IP` collisions (`backtick_ip_global=0`), `T5-ADV-02` (`22/22` Pillar 4 witnesses `bad=0`), `T5-ADV-03` (`73/73` Pillar 4 mutants `bad=0`), `T2-F12-05` (`20/20` Pillar 4 structures `missing=0`), `0` copyrighted `>= 10`-gram hits across all Pillar 4 files and cleaned Phase 2 files (`BlindA/Pillar3/MoralityOfHumanActs.lean`, `ImplicitPremises/{Trinity,MoralityOfHumanActs}.lean`).
  - **Phase 4 (`M4`) Verified Summary (`PHASE_4_VERIFIED`):** `FormalCCC/GlobalCoherence.lean` (wired into `FormalCCC.lean`, `WIT-SPINE-130..131`, `global_all_pillars_inhabited`, 4 concrete cross-pillar lifecycle trace theorems over `Ω₀`), global `lake build` (`928` jobs, `0` warnings, `0` errors), `463/463` regular-file `.olean`/`.ilean` parity (`symlinks=0`), `Lean.collectAxioms` clean on `GlobalCoherence` + `FormalCCC` (`10/10` constants, `bad=0`), `AUDIT_REPORT.md` (`216,435` bytes, `487/487` verbatim `IP-*` IDs, `0` verbatim `>= 250`-char leaks, `0` 10-gram hits), cold `REPRODUCE.md` offline SHA-256 & `paragraphs.jsonl` reproduction verified (`4,597,435` bytes, SHA-256 `def4722e69994cb5acb620629bfb9e42c1a7a49812e2c217598ff5f07ebc9653`; full cold empty-`.lake/` rebuild not re-run in `$REPRO_DIR`), and `verify_gate.py --phase 4` exit `0` (`lean_files=462`, `provenance_tags=36641`, `non_trivial_witnesses=295`, `mutant_refutations=634`, `implicit_premises=487`, `2026-12-22T16:48:07Z`).

---

## 2. Multi-Agent Concurrency & Wave Scheduling Protocol

All workers execute inside `/home/antigravity/CCC-lean-compilation` with shared filesystem visibility (`Workspace: inherit`). Concurrency, epistemic independence, and `.olean` integrity rely on four strict operational laws:

1. **Wave Size & VM Resource Cap:**
   - Dispatch at most **6–10 subagents per wave** overall.
   - Because this VM provides **2 vCPUs (`nproc = 2`)**, run at most **`<= 4` concurrent Lean leaf typechecking workers** in parallel so `lake env lean` processes do not thrash CPU or memory.
2. **Leaf Checking vs. Serialized `lake build`:**
   - Parallel leaf workers (`BlindA`, `BlindB`, `Models`, `Mutants`, shard builders) MUST ONLY typecheck their own target module using `lake env lean <path/to/File.lean>` against precompiled `.olean` caches. They MUST NEVER run full `lake build`.
   - Full `lake build` and edits to shared `FormalCCC/Kernel/` or `lakefile.lean` are serialized strictly **between waves** by the **Ontology / Kernel Architect** or **Checkpoint Gatekeeper**.
3. **Epistemic Isolation & Separation of Duties:**
   - `BlindA` workers never read, list, grep, or import `FormalCCC/BlindB/` or `FormalCCC/Adjudicated/`.
   - `BlindB` workers never read, list, grep, or import `FormalCCC/BlindA/` or `FormalCCC/Adjudicated/`.
   - No single agent thread may translate a cluster, write its adjudication/entailment proof, and author its models/mutants.
4. **Disk-Backed State (`STATE.json`):**
   - Update `STATE.json` before dispatching each wave, immediately upon wave completion, and at every phase gate (`chore(gate): verify phase <N>`), never relying solely on transient chat context.

---

## 3. Verification Tiers Across All 2,865 Paragraphs

| Tier | Scope | Required Verification Pipeline |
| :--- | :--- | :--- |
| **Tier 1 (High-Centrality / Load-Bearing `R1_ONTOLOGY`, `R2_SACRAMENTAL`, `R3_DEONTIC`)** | Top PageRank / in-degree dogmatic, sacramental, and moral clusters (including all 3 Phase 2 calibration pilots and core pillar hubs) | `BlindA` + `BlindB` parallel formalization $\rightarrow$ Equivalence Adjudication (`Adjudicated/` + `data/graph/divergences.jsonl`) $\rightarrow$ Locked theorem signatures $\rightarrow$ *"In Brief"* entailment (`ImplicitPremises/IP-<NNN>`) $\rightarrow$ Inhabited Non-Trivial Model ($|D| > 1$ in `Models/`) $\rightarrow$ Adversarial Heresy-Mutant Refutation (`Mutants/MUT-<NNN>`). |
| **Tier 2 (Standard Thematic Clusters `R1_ONTOLOGY`, `R2_SACRAMENTAL`, `R3_DEONTIC`)** | Remaining substantive ontological, sacramental, and moral clusters across Pillars 1–3 (and `R1–R3` nodes in Pillar 4) | Formalizer $\rightarrow$ Independent Verifier / Non-Trivial Model ($|D| > 1$) & *"In Brief"* Entailment Prover + cluster-level Mutant check (separate translator vs. verifier threads, zero `sorry`, zero custom `axiom`). |
| **Tier 3 (`R4_PASTORAL`)** | Typological, homiletic, liturgical, and pastoral prose (heavy in Part Four and woven throughout) | 100% typed integration in `FormalCCC/Structure/` and `data/graph/structural_index.json` with verified cross-references, footnotes, and register rationale. Vacuous `True` theorems are strictly prohibited. |

---

## 4. End-to-End Phase Schedule & Gate Criteria (Phases 0–4)

### Phase 0 — Discovery, Corpus Acquisition & Deterministic Normalization *(COMPLETED / VERIFIED)*
- **Artifacts:** `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`, `FormalCCC.lean`, `requirements.txt`, `scripts/acquire_and_normalize.py`, `data/provenance.lock.json`, `ARCHITECTURE.md`, `EXECUTION_PLAN.md`, `REPRODUCE.md`, `.gitignore`d `data/raw/` & `data/normalized/paragraphs.jsonl`.
- **Exit Gate:** `python3 scripts/verify_gate.py --phase 0` + `lake build` + atomic commit `chore(gate): verify phase 0`.

### Phase 1 — Full-Corpus Structural Citation DAG & 4-Register Classification *(COMPLETED / VERIFIED)*
- **Wave 1A (Register Classification Shards — up to 6 parallel Python/classifier workers):**
  - Classify all `2,865` normalized paragraphs into `R1_ONTOLOGY`, `R2_SACRAMENTAL`, `R3_DEONTIC`, `R4_PASTORAL` (plus `secondary_registers`, `register_rationale`, and categorized `footnotes`).
- **Wave 1B (Citation DAG, Centrality & *In Brief* Mapping):**
  - Build `data/graph/structural_index.json` strictly validating against `schemas/corpus_and_provenance.schema.json` (`Draft 2020-12`, `additionalProperties: false`).
  - Map every thematic section's body paragraphs to its `81` *In Brief* summary blocks (`summarizes_body_ids` / `summarized_by_in_brief_ids`).
  - Compute PageRank, in-degree/out-degree centrality, strongly connected components (SCCs), and dead/self-referential reference audits in sibling `data/graph/centrality_and_clusters.json` and `data/graph/audit_findings.json`.
- **Wave 1C (Lean 4 Structural Compilation):**
  - Generate `FormalCCC/Structure/` Lean modules encoding all `2,865` nodes, pillars, hierarchy paths, register tags, and cross-reference adjacency without copyrighted text, and run serialized `lake build`.
- **Exit Gate:** `python3 scripts/verify_gate.py --phase 1` + `lake build` + `STATE.json` update + atomic commit `chore(gate): verify phase 1`.

### Phase 2 — Shared Kernel & 3 Cross-Register Vertical Calibration Pilots
- **Wave 2A (Kernel Architect — Serialized):**
  - Implement `FormalCCC/Kernel/` foundations: Essence/`Ousia` vs. Person/`Hypostasis` (CCC 253–255), Analogical Predication (CCC 41–43 / Lateran IV), Sacramental State Automata (`Validity` vs. `Liceity` vs. `Fruitfulness`), Moral Triad (`Object`, `Intention`, `Circumstances`, CCC 1750–1756), and cross-pillar interfaces. Run `lake build`.
- **Wave 2B (Dual-Blind Pilot Formalization — `<= 4` concurrent Lean leaf workers):**
  - Dispatch isolated `BlindA` and `BlindB` workers across 3 vertical Tier-1 calibration slices:
    1. **`R1_ONTOLOGY` Pilot:** Trinity (CCC 232–267; *In Brief* 261–267).
    2. **`R2_SACRAMENTAL` Pilot:** Baptism or Eucharist sacramental validity/liceity/fruitfulness cluster.
    3. **`R3_DEONTIC` Pilot:** Morality of Human Acts (CCC 1749–1761; *In Brief* 1757–1761).
- **Wave 2C (Adjudication, Implicit Premises, Non-Trivial Models & Mutants):**
  - Equivalence Verifiers reconcile `BlindA`/`BlindB` into locked `FormalCCC/Adjudicated/` signatures, log divergences in `data/graph/divergences.jsonl`, and isolate uncovered Scholastic lemmas into `FormalCCC/ImplicitPremises/` (`IP-<NNN>`).
  - Consistency & Mutant Testers construct $|D| > 1$ witnesses (`@non_trivial_witness`) in `FormalCCC/Models/` and prove 100% mutant rejection (`@mutant id=MUT-<NNN>`) refuting Modalism, Arianism, Tritheism/1-element collapse, Donatism/*ex opere operantis*, and moral proportionalism.
  - Measure dual-agent alignment rate and apply any required `Kernel/` refinements between waves with full `lake build`.
- **Exit Gate:** `python3 scripts/verify_gate.py --phase 2` (`>= 10` `@provenance`, `>= 3` `@non_trivial_witness`, `>= 3` `@mutant`, zero `sorry`/custom `axiom`, clean `lake build`) + `STATE.json` update + atomic commit `chore(gate): verify phase 2`.

### Phase 3 — Wave-Scheduled Full-Corpus Scaling (Pillars 1–4)
- **Dependency-Ordered Waves (`3.1 .. 3.N`):**
  - **`M3.1` — Pillar 1 (Prologue + Part One, `1..1065`) *(5/5 VERIFIED at `f77a385`)*:** Creation & Providence, Fall & Original Sin, Christology & Incarnation, Pneumatology, Ecclesiology, Resurrection & Eschatology.
  - **`M3.1-SPINE` — Tightened Option B Shared-Universe Spine *(ACTIVE; MUST complete & push BEFORE `M3.2`)*:**
    - **S1:** Update governance (`AGENTS.md`, `FormalCCC/Models/AGENTS.md`), `EXECUTION_PLAN.md`, `SKILL.md`, `scripts/verify_gate.py` (Gate 3/4 spine checks), and `tests/test_f13_f14_phase4_coherence_and_release.py`.
    - **S2:** Build `FormalCCC/Models/CanonicalUniverse.lean` (`Ω₀` / `canonicalCatholicUniverse`) with unified `privatio : PrivatioBoni`, `CanonicalPersonId × CanonicalSoulStage` (`CanonicalPerson`), `personLedger`, identity-preserving `stepSacrament` / `stepAct` (`(step* p a).id = p.id` by `rfl`), `CanonicalAct` + `actLedger` + `toKernelAct`, and `CanonicalSacramentEvent` + `toSacramentalConfig`.
    - **S3:** Build 5 wave-sharded spine bundles under `FormalCCC/Models/Spine/` (`<= 10` clusters per shard; zero edits to the 34 pre-spine files): `PilotsSpine.lean`, `Pillar1W1A.lean`, `Pillar1W1B.lean`, `Pillar1W1C.lean`, `Pillar1W1D.lean`.
    - **S4:** Build `FormalCCC/Models/Pillar1/Pillar1Coherence.lean` (including the `.baptismWithVainglory` cross-pillar pointwise trace theorem) and wire into `FormalCCC/Models.lean`.
    - **S5:** Serialized `lake build` (`0` warnings), `Lean.collectAxioms` (`bad=0`), `lean_inspector.py`, `verify_gate.py --phase 2`, `pytest`, unanimous `5/5` spine verification wave, commit, and `git push origin main`.
  - **`M3.2` — Pillar 2 (Part Two, `1066..1690`):** Extend `Kernel/SacramentsExt.lean` + `CanonicalUniverse.lean` additively; build new `Models/Pillar2/*.lean` directly on `Ω₀` (`= rfl` projections, counterfeit-satisfiable mutants without `Body`); wave-sharded `Pillar2Coherence.lean` with cross-sacrament lifecycle traces.
  - **`M3.3` — Pillar 3 (Part Three, `1691..2557`):** Extend `Kernel/MoralLawExt.lean` + `CanonicalUniverse.lean` additively; build new `Models/Pillar3/*.lean` directly on `Ω₀` (`= rfl` projections, counterfeit-satisfiable mutants); wave-sharded `Pillar3Coherence.lean`.
  - **`M3.4` — Pillar 4 (Part Four, `2558..2865` + Gate 3):** Extend `Kernel/Prayer.lean` + `CanonicalUniverse.lean` additively; Tier-3 `R4_PASTORAL` anchored structurally alongside Tier-2 formalization of `R1`/`R3` assertions directly on `Ω₀`; `Pillar4Coherence.lean`.
- **Wave Discipline:** Each wave dispatches `<= 4` concurrent Lean leaf workers (`lake env lean`), followed by independent adjudication/entailment/model/mutant verification, serialized `Kernel/` extension (only if needed) + full `lake build`, and `STATE.json` metric updates. Every `.lean` file under `FormalCCC/Models/` must export `>= 1` strict `@non_trivial_witness` (`T5-ADV-02`).
- **Exit Gate:** `python3 scripts/verify_gate.py --phase 3` (all `2,865` paragraphs accounted for per register contract, Tightened Option B spine checks covering `CanonicalUniverse.lean`, `Spine/*.lean` `<= 10` clusters/shard, `Pillar{1..4}Coherence.lean`, and `= rfl` `Ω₀` projections on newly authored Pillar 2–4 cluster models, zero `sorry`/custom `axiom`, clean `lake build`) + `STATE.json` update + atomic commit `chore(gate): verify phase 3`.

### Phase 4 — Global Cross-Pillar Integration, Cold Reproduction & Final Audit Report
- **Wave 4A (`FormalCCC/GlobalCoherence.lean`):**
  - Import `FormalCCC.Models.CanonicalUniverse`, `FormalCCC.Models.Pillar{1..4}.Pillar{1..4}Coherence`, and transitively `FormalCCC.Structure.*`. Prove concrete pointwise cross-pillar Giant-SCC lifecycle trace theorems over shared `p : Ω₀.Person` and `a : Ω₀.Act` (`stepSacrament`/`stepAct`, `personLedger`/`toKernelAct`, `rfl`; shallow tuple bundles prohibited), backed by inhabited non-trivial (`|D| > 1`) global model witness(es).
- **Wave 4B (Cold Reproduction & Audit Synthesis):**
  - Execute end-to-end verification following `REPRODUCE.md` (`acquire_and_normalize.py`, `lake build`, `verify_gate.py --phase 4`, `git ls-files` copyright hygiene check).
  - Synthesize complete structural, satisfiability, implicit-premise (`IP-<NNN>`), mutant-refutation (`MUT-<NNN>`), and dual-agent divergence findings into `AUDIT_REPORT.md` (strictly distinguishing formalization/parser limits from substantive conceptual tensions, and respecting brief fair-use scholarly citation limits).
- **Exit Gate:** `python3 scripts/verify_gate.py --phase 4` (including deep `GlobalCoherence.lean` spine/trace checks) + clean `lake build` + `T5-ADV-01..06` + `STATE.json` finalized (`PHASE_4_VERIFIED`) + atomic commit `chore(gate): verify phase 4`.
