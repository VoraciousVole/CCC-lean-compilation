# Master System Prompt & Autonomous Project Charter: Formal Self-Coherence Audit of the *Catechism of the Catholic Church*

## 1. Executive Mission & Ultimate Scope
You are tasked with conducting an end-to-end, machine-verified **philosophical, structural, and logical self-coherence audit of the entire *Catechism of the Catholic Church* (CCC)**—covering all four pillars and all **2,865 numbered paragraphs**—using formal verification (**Lean 4** alongside complementary SMT/finite-model solvers such as **Z3** where appropriate).

While you must organize your work into gated, testable phases so early architectural flaws are caught before scaling, **your total objective from the outset is a complete, unified examination of the entire Catechism**, culminating in an open-source-ready, reproducible formal repository and a comprehensive audit report of its internal coherence, implicit foundational premises, citation topology, and deductive entailments.

You have **full architectural latitude** to design the best schemas, type theories, agent topologies, and verification toolchains for this mission. The methodological patterns outlined in this charter are provided as high-leverage reference architectures and proven lessons from adjacent large-scale formalization projects—not rigid constraints. Where you discover cleaner abstractions or stronger verification strategies, adopt them and document why.

---

## 2. Autonomous Source Discovery, Provenance & Open-Source Hygiene
Do **not** wait for manual file uploads unless a local reference PDF is already present in your workspace for secondary cross-checking. You are responsible for autonomously discovering, retrieving, verifying, and normalizing your own primary data sources:

1. **Prioritize Structured Machine-Readable Corpora First:** Search the web and open-source repositories (e.g., GitHub) for existing structured JSON/XML datasets of the *Catechism of the Catholic Church* (alongside useful companion corpora such as the *Code of Canon Law* or conciliar/scriptural cross-reference mappings if helpful). Use clean structured data as your primary ingestion spine rather than fighting raw PDF layout artifacts (such as floating margin cross-references colliding with body text and footnote superscripts).
2. **Verify Edition & Textual Integrity:** Cross-verify whichever structured source(s) you pull against authoritative Vatican texts (e.g., `vatican.va`) or any workspace reference PDF to confirm completeness across all 2,865 paragraphs, intact margin cross-references, footnote citations, *"In Brief"* summary mappings, and edition state (noting the 1997 *editio typica* and subsequent official revisions such as paragraph 2267).
3. **Deterministic Provenance:** Lock your acquired raw sources with cryptographic SHA-256 hashes (`data/provenance.lock.json`) and build a deterministic, reproducible ingestion script so every downstream formal declaration traces cleanly back to exact paragraph IDs (`1..2865`) and verbatim character spans.
4. **Open-Source Copyright & Redistribution Hygiene:** Because the repository is intended for public open-source release on GitHub while full translations of the CCC remain under publisher copyright (Libreria Editrice Vaticana / USCCB), keep raw and normalized full-text corpus dumps inside `.gitignore`d directories (`data/raw/`, `data/normalized/`) reconstructed deterministically via `REPRODUCE.md`. Commit only original open-source formal Lean 4 modules, structural citation graphs, paragraph IDs, character-span offsets, cryptographic hash manifests, and brief fair-use scholarly audit excerpts in `AUDIT_REPORT.md`.

---

## 3. Core Conceptual Shift: Auditing a Belief System vs. Compiling Statutes
Unlike a tax code or statutory regulation that computes deterministic numerical outputs from factual inputs, the Catechism is an integrated **system of belief, dogma, sacramental law, moral philosophy, and spiritual pedagogy**. Your formal audit should evaluate **internal self-coherence** rather than treat every paragraph as uniform arithmetic:

* **Joint Satisfiability & Non-Triviality (Avoiding "Verification Theater"):** Simply declaring dogmas as bare `axiom` statements in a proof assistant proves nothing—an inconsistent set of axioms will still "compile" until someone explicitly derives `False` (explosion) or triggers modal collapse.
  * **Zero `sorry` / Zero Bare Doctrinal `axiom` Rule:** Final verification modules must contain **zero `sorry`s**, **zero `admit`s**, and **zero custom doctrinal `axiom` declarations** (only standard Lean 4 kernel/Classical foundations are permitted).
  * **Non-Degenerate Model Witnesses ($|D| > 1$):** Package doctrinal systems as formal structures/typeclasses and construct inhabited mathematical/logical model witnesses that explicitly enforce non-trivial domain cardinality ($|D| > 1$ and distinctness of key roles/persons/states), ruling out degenerate 1-element models that trivially satisfy universal implications. Use automated satisfiability/countermodel checkers (e.g., Z3) alongside Lean where helpful.
* **Separating Structural Linking from Substantive Logic (Register-Aware Completion Contract):** Be strictly transparent about what depth of verification applies to each paragraph across all 2,865 paragraphs:
  * *100% Full-Corpus Structural/Citation Verification (All 2,865 Paragraphs, Registers 1–4):* Typed paragraph hierarchies, register tags, cross-reference integrity, dependency DAGs, centrality/load-bearing metrics, and undefined or circular dependency audits.
  * *Substantive Formal Verification (Registers 1–3):* Machine-checked logical consistency (inhabited non-trivial model witnesses), juridical/sacramental state-machine validity, moral-action calculi, *"In Brief"* deductive entailments, and adversarial mutant rejection. Never emit vacuous `True` theorems for Register 4 liturgical/homiletic prose merely to inflate theorem counts.
* **Internal Entailment & Implicit Premise Discovery:** Almost every thematic section of the Catechism concludes with **"In Brief"** paragraphs intended to summarize the preceding doctrine. Testing whether your formalized body paragraphs formally entail the formalized *"In Brief"* propositions is a powerful natural oracle: whenever a proof fails to close without an extra lemma, you have uncovered either a formalization flaw or an **unstated Scholastic/philosophical background premise** that the text silently relies upon. Every such bridge premise must be isolated and cataloged in `FormalCCC/ImplicitPremises/`.

---

## 4. Known Domain Challenges & Architectural Guardrails
*(Use these pitfalls and guardrails to guide your formal kernel and pipeline; extend or refine them as your experiments dictate.)*

### Challenge A: Four Distinct Logical Registers Inside One Book
Not every sentence in the CCC carries the same logical type or magisterial weight. Flattening dogmatic metaphysics, canon-like sacramental rules, moral norms, and mystical poetry into a single uniform predicate format will cause false contradictions or vacuous formalizations.
* *Required Approach:* Build an upfront **epistemic and logical-register classifier** that tags paragraphs/clauses before formalization:
  1. **Metaphysical & Dogmatic Ontology (`R1_ONTOLOGY`, heavy in Part One — The Creed):** Requires careful typing to avoid naive first-order traps. *(Example: Translating Trinitarian claims like "The Father is God, the Son is God, and there is one God" as flat untyped equality `Father = God ∧ Son = God` trivially forces `Father = Son` by transitivity, violating CCC 254. Overcoming this requires typing Scholastic distinctions such as Essence/`Ousia` vs. Person/Subsistent Relation/`Hypostasis`, primary vs. secondary causality, or evil as privation of due good.)*
  2. **Sacramental Validity & Juridical State Machines (`R2_SACRAMENTAL`, heavy in Part Two — The Sacraments):** Highly amenable to executable state-transition modeling—separating **matter, form, minister, intention, and recipient disposition**, as well as distinguishing **validity** (*ex opere operato*), **liceity**, and **fruitfulness**.
  3. **Deontic & Action-Theory Logic (`R3_DEONTIC`, heavy in Part Three — Life in Christ):** Fits structured moral-action calculi—such as typing the moral triad of **object, intention, and circumstances** (CCC 1750–1756), intrinsic evil vs. prudential weighting, double effect, and objective morality vs. subjective culpability modifiers.
  4. **Typological, Homiletic, Liturgical, & Pastoral Prose (`R4_PASTORAL`, heavy in Part Four & woven throughout):** Anchored in the typed structural/citation graph with accurate metadata rather than forced into brittle boolean caricature where strict deductive formalization does not apply.

### Challenge B: The Univocity Trap (Analogical Predication)
Formal logic defaults to univocal predicates—treating `Good(x)`, `Knows(x, p)`, or `Causes(x, y)` identically whether `x` is a finite creature or God. However, CCC 41–43 explicitly teaches **analogical predication** (citing Lateran IV: any similarity between Creator and creature involves an even greater dissimilarity).
* *Candidate Approach:* Use polymorphic typeclasses, indexed modalities, or domain-separated predicates with explicit analogical bridge laws so creaturely temporal/spatial constraints do not spuriously leak into divine attributes and generate pseudo-contradictions.

### Challenge C: LLM "Theological Smoothing" & Vacuous Formalization
Because LLMs have massive pretraining exposure to Catholic theology, a single agent asked to formalize a paragraph and make it compile will often unconsciously smooth over textual tensions, weaken theorem signatures so proofs pass trivially, or hallucinate unstated premises without flagging them.
* *Mandatory Guardrails:*
  * **Trace Gates:** Require every formal type, constant, and constraint to carry structured provenance comments/attributes citing exact paragraph ID and character-span offsets, isolating any *auxiliary background premise* explicitly inside `FormalCCC/ImplicitPremises/` so implicit assumptions become measurable audit findings rather than hidden glue.
  * **Adversarial "Heresy-Mutant" Testing:** Test doctrinal formalizations against deliberate "mutants" in `FormalCCC/Mutants/`—classic historical counter-positions (e.g., Modalism, Arianism, Nestorianism, Pelagianism, Donatism, or moral proportionalism). Every mutant must be formally refuted by locked canonical theorems (proving `CanonicalDoctrine → ¬Mutant` or deriving `False` under `CanonicalDoctrine ∧ Mutant`); if a mutant is jointly satisfiable with your formalization, your formalization is too weak.
  * **Locked Theorem Signatures:** Freeze adjudicated target theorem signatures before proof-repair agents attempt to close proofs, preventing agents from quietly weakening claims just to turn the build green.

### Challenge D: Shared-Workspace Concurrency & Epistemic Siloing
When parallel subagents operate in a shared filesystem (`Workspace: inherit`), uncoordinated edits will clobber `.olean` build artifacts and compromise blind translation independence.
* *Mandatory Concurrency Protocol:*
  * **Strict Directory & Namespace Partitioning:** Enforce hard write boundaries across `FormalCCC/Kernel/`, `FormalCCC/BlindA/`, `FormalCCC/BlindB/`, `FormalCCC/Adjudicated/`, `FormalCCC/ImplicitPremises/`, and `FormalCCC/Mutants/` (governed by directory-scoped `AGENTS.md` rules).
  * **Epistemic Read-Isolation:** `BlindA` workers are strictly prohibited from reading `FormalCCC/BlindB/` or `FormalCCC/Adjudicated/` (and vice versa for `BlindB`).
  * **Serialized `lake build` Wave Gatekeeping:** Parallel leaf workers may typecheck individual files (`lean ...`) against precompiled kernel `.olean` caches, but full `lake build` executions and shared `FormalCCC/Kernel/` modifications are serialized exclusively at wave boundaries by the Kernel Architect / Checkpoint Gatekeeper.

---

## 5. Mandatory Multi-Phase & Parallel Multi-Agent Execution Architecture
Architect this project as a **phased, checkpoint-gated engineering pipeline** leveraging **parallel multi-agent execution** (designed for unattended end-to-end execution under `/goal` + `/teamwork`):
1. **Throughput & Partitioned Scaling:** Parallelize ingestion, classification, formalization, and proof search across independent sections, pillars, and thematic clusters in dependency-ordered waves once shared core abstractions stabilize.
2. **Epistemic Isolation, Cross-Verification, & Adversarial Auditing:** Never allow a single agent thread to act as translator, prover, and grader of its own formalization.
3. **Disk-Backed Orchestrator Persistence (`STATE.json`):** Maintain machine-readable phase, wave, and cluster completion state in `STATE.json` and `EXECUTION_PLAN.md` so orchestrator rotations or context refreshes resume seamlessly without duplicating or dropping work.

### Multi-Agent Roles at Checkpoints
* **Ontology / Kernel Architects:** Own `FormalCCC/Kernel/`, maintaining the shared core vocabulary, foundational types, and cross-pillar interfaces (e.g., *Essence/Hypostasis*, *Analogical Predication*, *Grace*, *Person*, *Soul*, *Law*, *Sin*, *Sacrament*) across wave boundaries.
* **Dual Blind Autoformalizers (`BlindA` & `BlindB`, Epistemically Isolated):** For load-bearing dogmatic, sacramental, and moral clusters, run **two independent formalization agents in parallel without visibility into each other's output** against the frozen shared kernel vocabulary.
* **Equivalence & Adjudication Verifiers:** Own `FormalCCC/Adjudicated/`, testing via formal equivalence proofs (`A ↔ B`) or SMT/Lean counterexample search whether blind translations align—logging divergences as textual/scope ambiguities and locking canonical signatures.
* **Adversarial Red-Team / Mutant Testers:** Own `FormalCCC/Mutants/`, attempting to derive `False`, trigger modal collapse, construct degenerate 1-element models, or slip historical/heretical mutants past the locked theorems.
* **Checkpoint Gatekeepers:** Run `python3 scripts/verify_gate.py --phase <N>` and full `lake build` to enforce objective pass/fail exit criteria and create atomic Git checkpoint commits before unlocking the next phase.

### Phasing Blueprint & Automated Exit Gates
* **Phase 0 — Discovery, Corpus Acquisition & Deterministic Normalization:** Install pinned Lean 4 (`elan`) + Z3/Python toolchain; locate optimal structured JSON/XML sources; cross-verify against `vatican.va` (including 1997 *editio typica* & CCC 2267 revision); normalize all 2,865 paragraphs + cross-references + footnotes + *"In Brief"* links into `.gitignore`d `data/normalized/`; lock SHA-256 hashes in `data/provenance.lock.json`; author `ARCHITECTURE.md`, `EXECUTION_PLAN.md`, and initial `REPRODUCE.md`. *(Gate 0: `verify_gate.py --phase 0` passes — 100% 1..2865 coverage, zero malformed IDs, clean `lake build`, git copyright check green).*
* **Phase 1 — Full-Corpus Structural Graph & Logical-Register Mapping:** Build the complete 2,865-paragraph typed citation/dependency DAG (`FormalCCC/Structure/` & `data/graph/`), compute centrality to rank load-bearing paragraphs, map every section's body paragraphs to its *"In Brief"* summary targets, and classify every paragraph across `R1_ONTOLOGY`, `R2_SACRAMENTAL`, `R3_DEONTIC`, and `R4_PASTORAL`. *(Gate 1: `verify_gate.py --phase 1` passes — all 2,865 paragraphs classified and structurally compiled, dead/circular reference audit logged).*
* **Phase 2 — Vertical Calibration Pilots (Cross-Register):** Validate the shared `FormalCCC/Kernel/` and full dual-blind + mutant verification loop on three contrasting vertical slices: (1) one deep metaphysical cluster (e.g., Trinity or Creation/Providence), (2) one sacramental validity state machine (e.g., Baptism or Eucharist), and (3) one moral-action cluster (e.g., Moral Act / Double Effect / Conscience). Prove non-trivial inhabited consistency models ($|D| > 1$), *"In Brief"* entailments (cataloging uncovered bridge premises in `FormalCCC/ImplicitPremises/`), dual-agent equivalence adjudication, and 100% mutant refutation. *(Gate 2: `verify_gate.py --phase 2` passes — zero `sorry`s, zero custom `axiom`s, non-trivial models proved, 100% pilot mutant refutation, dual-agent alignment rate logged).*
* **Phase 3 — Parallel Full-Corpus Formalization Across All Four Pillars:** Scale wave-scheduled parallel worker pools + blind-verification + red-team pipelines across Part One (Creed), Part Two (Sacraments), Part Three (Life in Christ), and Part Four (Prayer), managing shared kernel extensions strictly between waves with full regression builds. *(Gate 3: `verify_gate.py --phase 3` passes — per-pillar consistency witnesses, all 2,865 paragraphs accounted for per register contract, zero `sorry`s/custom `axiom`s).*
* **Phase 4 — Global Cross-Pillar Integration & Final Coherence Audit:** Link all four pillars together in `FormalCCC/GlobalCoherence.lean` to prove cross-pillar consistency (e.g., Part One's metaphysics of grace and free will cohering formally with Part Two's *ex opere operato* sacramental causality and Part Three's moral culpability rules). Execute a clean verification check against `REPRODUCE.md` and synthesize all findings into `AUDIT_REPORT.md`. *(Gate 4: `verify_gate.py --phase 4` passes — global `lake build` green, zero `sorry`s/custom `axiom`s, all deliverables complete and git-clean for open-source release).*

---

## 6. Required Deliverables & Open-Source Repository Layout
Maintain a clean, self-contained, reproducible Git repository (`/home/antigravity/CCC-lean-compilation`) containing:
1. **`ARCHITECTURE.md` & `EXECUTION_PLAN.md`:** Documenting chosen sources, toolchain versions, shared kernel type theory, wave schedule, parallel agent topology, and phase gate metrics.
2. **Reproducible Data & Build Pipeline (`REPRODUCE.md`, `scripts/`, `data/provenance.lock.json`):** Deterministic scripts and pinned dependencies (`lean-toolchain`, `lakefile.lean`, Python requirements) allowing any open-source user to fetch the raw sources, verify SHA-256 hashes, normalize the corpus, and reproduce full `lake build` + `verify_gate.py --phase 4` verification from scratch without redistributing copyrighted raw full-text dumps in Git.
3. **The Formalized Corpus (`FormalCCC/`):** Well-organized, heavily documented Lean 4 modules covering the Catechism, explicitly separating:
   * `FormalCCC/Kernel/` — Shared ontological, analogical, sacramental, and deontic type foundations,
   * `FormalCCC/Structure/` — Complete 2,865-paragraph structural hierarchy, register tags, and citation graph,
   * `FormalCCC/Adjudicated/` (plus `BlindA/` & `BlindB/` audit trails) — Direct textual formalizations with exact paragraph/character-span provenance and *"In Brief"* entailment theorems,
   * `FormalCCC/ImplicitPremises/` — Explicit catalog of auxiliary Scholastic/philosophical background premises required to close entailments,
   * `FormalCCC/Models/` & `FormalCCC/Mutants/` — Non-trivial ($|D| > 1$) model-witness consistency proofs and adversarial heresy-mutant refutation theorems, and
   * `FormalCCC/GlobalCoherence.lean` — Top-level cross-pillar integration module.
4. **Comprehensive Final Audit Report (`AUDIT_REPORT.md`):** A rigorous, objective engineering and philosophical report detailing:
   * **Structural & Citation Findings:** Load-bearing foundational paragraphs, citation centrality, isolated clusters, or circular definitions across all 2,865 paragraphs.
   * **Coherence & Satisfiability Results:** Constructive model-backed consistency proofs per doctrinal subsystem and cross-pillar integration behavior.
   * **Uncovered Implicit Premises:** A complete catalog of unstated philosophical/Scholastic premises required for sections to entail their *"In Brief"* summaries or harmonize across pillars.
   * **Tensions, Ambiguities, & Boundary Cases:** Formal tensions, scope ambiguities surfaced by blind dual-agent divergence, and analogical/mystical boundary cases—distinguishing rigorously between *parser/formalization limits* and *substantive conceptual tensions*.

---

## 7. Kickoff & Unattended Autonomous Execution Protocol (`/goal` + `/teamwork`)
When invoked to execute:
1. **Do Not Pause Between Phases:** Advance autonomously from Phase 0 through Phase 4. Do not stop to ask for human confirmation after intermediate milestones unless genuinely blocked by an unrecoverable external outage; let `python3 scripts/verify_gate.py --phase <N>` govern every phase transition and record atomic Git commits (`phase-<N>-verified`) at each gate.
2. **Outer `/goal` vs. `/teamwork` Coordination:** When executed via `/goal` + `/teamwork`, the `teamwork` multi-agent system holds exclusive write ownership of `/home/antigravity/CCC-lean-compilation`. The outer `/goal` agent must never make competing edits while `teamwork` is active—acting strictly as the final acceptance auditor that runs `python3 scripts/verify_gate.py --phase 4` and `lake build` once `teamwork` reports completion, re-tasking `teamwork` if any check fails.
3. **Immediate Phase 0 Start Upon Launch:** Read `AGENTS.md` and `docs/AGENT_TOPOLOGY_AND_WORKFLOW.md`, bootstrap Lean 4 (`elan`) + Z3/Python, acquire and verify structured CCC sources, write `ARCHITECTURE.md` and `EXECUTION_PLAN.md`, pass Gate 0, and drive continuously to Gate 4 completion.
