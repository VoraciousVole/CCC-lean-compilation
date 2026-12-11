# Formal Self-Coherence Audit of the *Catechism of the Catholic Church*

An end-to-end, machine-verified structural, philosophical, and logical self-coherence audit across all four pillars and all **2,865 numbered paragraphs** of the *Catechism of the Catholic Church* (CCC), built in **Lean 4** with complementary SMT/finite-model verification.

> **Current Status:** `PRE_KICKOFF` — Repository governance, epistemic-isolation directory rules, JSON schemas, and automated phase gatekeepers are configured and ready for Phase 0 execution.

## Architectural Pillars

1. **Constructive Consistency over Bare Axioms:** Doctrinal subsystems are formalized as Lean 4 structures/typeclasses backed by **inhabited, non-trivial model witnesses ($|D| > 1$)** with **zero `sorry`s** and **zero custom doctrinal `axiom`s**.
2. **Upfront 4-Register Typing:** Paragraphs are classified before formalization into:
   - `R1_ONTOLOGY` — Metaphysical & Dogmatic Ontology (typed Essence/`Ousia` vs. Person/`Hypostasis`, analogical predication per CCC 41–43)
   - `R2_SACRAMENTAL` — Sacramental Validity & Juridical State Machines (*ex opere operato* validity vs. liceity vs. fruitfulness)
   - `R3_DEONTIC` — Moral-Action & Deontic Calculi (object/intention/circumstances triad per CCC 1750–1756, double effect, culpability modifiers)
   - `R4_PASTORAL` — Typological, Liturgical, Homiletic & Pastoral Prose (typed in the structural citation DAG without vacuous boolean distortion)
3. **The *"In Brief"* Entailment Oracle:** Section body propositions are tested for deductive entailment of concluding *"In Brief"* summary paragraphs; any auxiliary philosophical/Scholastic lemmas required to close proofs are isolated in `FormalCCC/ImplicitPremises/`.
4. **Epistemic Isolation & Adversarial Heresy-Mutant Testing:** Dual blind autoformalizers (`FormalCCC/BlindA/` and `FormalCCC/BlindB/`) translate load-bearing clusters independently prior to equivalence adjudication (`FormalCCC/Adjudicated/`), while red-team counter-models (`FormalCCC/Mutants/`) verify formal refutation of historical counter-positions (Modalism, Arianism, Nestorianism, Pelagianism, Donatism, proportionalism).
5. **Open-Source Copyright Hygiene:** Raw and normalized full-text CCC corpora are excluded from Git (`.gitignore`) and reconstructed deterministically from public sources via `REPRODUCE.md` and cryptographic SHA-256 locks (`data/provenance.lock.json`).

## Repository Layout

- `CHARTER.md` — Master System Prompt & Autonomous Project Charter
- `AGENTS.md` (and `FormalCCC/*/AGENTS.md`) — Directory-scoped multi-agent governance and epistemic isolation rules
- `docs/AGENT_TOPOLOGY_AND_WORKFLOW.md` — Orchestrator wave-scheduling, blind-dispatch, and checkpoint runbook
- `schemas/corpus_and_provenance.schema.json` — Strict JSON Schema for normalized paragraphs, spans, citations, and register tags
- `scripts/verify_gate.py` — Automated exit-gate verifier enforcing zero `sorry`/custom `axiom`s, paragraph coverage, and copyright hygiene across Phases 0–4
- `STATE.json` — Persistent execution state for unattended multi-agent orchestration

## License

Licensed under the [Apache License, Version 2.0](LICENSE) (target public repository: `https://github.com/VoraciousVole/CCC-lean-compilation`). Raw and normalized full-text CCC corpora are excluded from version control and reconstructed locally from public sources via `REPRODUCE.md`.
