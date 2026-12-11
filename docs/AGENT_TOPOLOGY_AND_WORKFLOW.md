# Multi-Agent Topology, Wave Scheduling & Unattended Runbook

This runbook specifies how `/teamwork` orchestrators and subagents execute `CHARTER.md` end-to-end across Phases 0–4 inside `/home/antigravity/CCC-lean-compilation`.

---

## 1. Orchestrator Lifecycle & Context Rotation Protocol

Because formalizing 2,865 paragraphs spans multiple hours and waves:
1. **Disk State Is Ground Truth:** Before dispatching any wave—and immediately after every wave completes—update `STATE.json` and `EXECUTION_PLAN.md`. Never keep wave progress exclusively in chat memory.
2. **Wave Size Cap:** Dispatch at most **6–10 concurrent subagents per wave** so results can be adjudicated, compiled cleanly via a single serialized `lake build`, and committed to Git before launching the next wave.
3. **Never Self-Grade:** No single subagent thread may translate a cluster, write its adjudication/model proof, and author its red-team mutants.

---

## 2. Subagent Role Dispatch Blueprint (`Workspace: inherit`)

All subagents in this environment run in `Workspace: inherit`. Enforce epistemic and build isolation via directory ownership:

| Role | Owned Write Path | Permitted Reads | Forbidden Reads / Actions |
| :--- | :--- | :--- | :--- |
| **Ontology / Kernel Architect** | `FormalCCC/Kernel/`, `lakefile.*` | Entire repo | Runs **between** waves only; must finish with clean `lake build`. |
| **Blind Autoformalizer A** | `FormalCCC/BlindA/<Pillar>/<Cluster>.lean` | `FormalCCC/Kernel/`, `FormalCCC/Structure/`, assigned `data/normalized/` slice | **NEVER** read `BlindB/` or `Adjudicated/`; **NEVER** run full `lake build` (use `lake env lean <file>`). |
| **Blind Autoformalizer B** | `FormalCCC/BlindB/<Pillar>/<Cluster>.lean` | `FormalCCC/Kernel/`, `FormalCCC/Structure/`, assigned `data/normalized/` slice | **NEVER** read `BlindA/` or `Adjudicated/`; **NEVER** run full `lake build` (use `lake env lean <file>`). |
| **Equivalence & Entailment Adjudicator** | `FormalCCC/Adjudicated/`, `FormalCCC/ImplicitPremises/`, `data/graph/divergences.jsonl` | `Kernel/`, `BlindA/`, `BlindB/`, `data/normalized/` | Freezes target theorem signatures before proof repair; isolates unstated bridge lemmas in `ImplicitPremises/`. |
| **Consistency & Red-Team Mutant Verifier** | `FormalCCC/Models/`, `FormalCCC/Mutants/` | `Kernel/`, `Adjudicated/`, `ImplicitPremises/` | Must prove non-triviality ($|D| > 1$) in `Models/` and `¬ Mutant M` refutations in `Mutants/` without weakening `Adjudicated/`. |
| **Checkpoint Gatekeeper** | `STATE.json`, Git commits, `AUDIT_REPORT.md` | Entire repo | Runs serialized `lake build` + `python3 scripts/verify_gate.py --phase <N>`. |

---

## 3. Verification Tiers Across the 2,865 Paragraphs

To maximize formal rigor without creating vacuous formalizations:

1. **Tier 1 — High-Centrality / Load-Bearing Doctrinal, Sacramental & Moral Clusters (`R1_ONTOLOGY`, `R2_SACRAMENTAL`, `R3_DEONTIC`):**
   - Full **Dual-Blind Autoformalization (`BlindA` + `BlindB`)** $\rightarrow$ **Equivalence Adjudication** $\rightarrow$ **Inhabited Non-Trivial Model ($|D| > 1$)** $\rightarrow$ ***"In Brief"* Deductive Entailment** $\rightarrow$ **Adversarial Heresy-Mutant Refutation Suite**.
2. **Tier 2 — Standard Thematic Clusters (`R1_ONTOLOGY`, `R2_SACRAMENTAL`, `R3_DEONTIC`):**
   - **Formalizer** $\rightarrow$ **Independent Verifier / Model & *"In Brief"* Entailment Prover** (still separate translator vs. verifier threads, zero `sorry`s, zero custom `axiom`s, non-trivial model witness, and cluster-level mutant check).
3. **Tier 3 — Typological, Homiletic, Liturgical & Pastoral Prose (`R4_PASTORAL`):**
   - **100% Typed Structural & Citation Graph Integration** in `FormalCCC/Structure/` and `data/graph/structural_index.json` with verified cross-references, footnotes, and register justification—no fake `True` propositions.

---

## 4. Phase-by-Phase Execution Checklist

### Phase 0: Toolchain & Deterministic Corpus Spine
- Install `elan` (pin stable Lean 4 toolchain) + Python 3 dependencies (`z3-solver`, `jsonschema`, etc.).
- Discover and fetch structured machine-readable CCC JSON/XML corpora; cross-verify all `1..2865` paragraphs, margin cross-references, footnotes, and *"In Brief"* sections against `vatican.va` (confirming 1997 *editio typica* + 2018 CCC 2267 revision).
- Save raw/normalized texts only inside `.gitignore`d `data/raw/` and `data/normalized/`; emit SHA-256 lockfile `data/provenance.lock.json`.
- Initialize Lean 4 Lake project (`FormalCCC`), write `ARCHITECTURE.md`, `EXECUTION_PLAN.md`, and `REPRODUCE.md`.
- Pass `python3 scripts/verify_gate.py --phase 0` and commit `chore(gate): verify phase 0`.

### Phase 1: Full-Corpus Citation DAG & 4-Register Classification
- Partition `1..2865` across parallel classifier shards to populate `data/graph/structural_index.json` (validating against `schemas/corpus_and_provenance.schema.json`) and generate `FormalCCC/Structure/`.
- Compute PageRank / in-degree citation centrality to rank load-bearing paragraphs and map every section's body paragraphs to its concluding *"In Brief"* summary IDs.
- Audit dead, self-referential, or circular cross-reference chains.
- Pass `python3 scripts/verify_gate.py --phase 1` and commit `chore(gate): verify phase 1`.

### Phase 2: Shared Kernel & 3 Cross-Register Vertical Calibration Pilots
- Kernel Architect builds `FormalCCC/Kernel/` (Essence vs. Hypostasis, analogical predication per CCC 41–43, sacramental validity/liceity/fruitfulness transition types, moral object/intention/circumstances triad per CCC 1750–1756) and runs `lake build`.
- Run full Tier-1 dual-blind + mutant pipeline on 3 calibration slices:
  1. **Metaphysical (`R1_ONTOLOGY`):** e.g., Trinity (CCC 232–267, *In Brief* 261–267) — refuting Modalism, Arianism, Tritheism/1-element collapse.
  2. **Sacramental (`R2_SACRAMENTAL`):** e.g., Baptism or Eucharist validity/fruitfulness — refuting Donatism & pure *ex opere operantis* validity.
  3. **Moral-Action (`R3_DEONTIC`):** e.g., The Morality of Human Acts (CCC 1749–1761, *In Brief* 1757–1761) — refuting proportionalism / good-intention-justifies-intrinsically-evil-object.
- Calibrate dual-agent alignment rate and refine kernel interfaces if needed.
- Pass `python3 scripts/verify_gate.py --phase 2` and commit `chore(gate): verify phase 2`.

### Phase 3: Wave-Scheduled Full-Corpus Scaling (Pillars 1–4)
- Execute dependency-ordered waves across Part One (Creed), Part Two (Sacraments), Part Three (Life in Christ), and Part Four (Prayer).
- Apply kernel updates strictly between waves via the Kernel Architect + full `lake build` regression check.
- Pass `python3 scripts/verify_gate.py --phase 3` and commit `chore(gate): verify phase 3`.

### Phase 4: Cross-Pillar Global Integration & Final Audit Report
- Author `FormalCCC/GlobalCoherence.lean` importing all four pillars and proving a unified cross-pillar inhabited non-trivial model witness ($|D| > 1$) verifying joint consistency across Part One grace/free will, Part Two sacramental causality, and Part Three moral culpability.
- Write comprehensive `AUDIT_REPORT.md` and verify cold reproducibility instructions in `REPRODUCE.md`.
- Pass `python3 scripts/verify_gate.py --phase 4` and commit `chore(gate): verify phase 4`.

---

## 5. Copy-Paste One-Shot Kickoff Command

When ready to launch the autonomous run in Antigravity chat:

```text
/goal /teamwork [skip-interview] Execute the full Catechism Formal Coherence Audit in /home/antigravity/CCC-lean-compilation following /home/antigravity/CCC-lean-compilation/CHARTER.md, AGENTS.md, and docs/AGENT_TOPOLOGY_AND_WORKFLOW.md end-to-end from Phase 0 through Phase 4. Do not pause for human confirmation between phases: enforce python3 scripts/verify_gate.py --phase <N> and atomic git commits at every phase gate (0, 1, 2, 3, 4), maintain STATE.json across waves, keep raw full-text CCC dumps gitignored for open-source copyright compliance, and finish only when Phase 4 global lake build, verify_gate.py --phase 4, REPRODUCE.md, and AUDIT_REPORT.md pass completely.
```
