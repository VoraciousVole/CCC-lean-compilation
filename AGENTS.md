---
description: Core formal verification, epistemic isolation, concurrency, and open-source hygiene laws for CCC-lean-compilation.
---
# Repository Governance & Multi-Agent Laws (`CCC-lean-compilation`)

Every orchestrator, formalizer, verifier, and gatekeeper operating in `/home/antigravity/CCC-lean-compilation` MUST obey these seven invariants:

## 1. Zero "Verification Theater" Law
- **Zero `sorry` / `admit`:** No verified module under `FormalCCC/` may contain `sorry` or `admit`.
- **Zero Custom Doctrinal `axiom`s:** Never declare theological, sacramental, or moral claims as Lean `axiom`s or `constant`s. Package doctrinal systems as `structure` or `class` definitions so inconsistent premises cannot silently compile.
- **Non-Degenerate Model Witnesses ($|D| > 1$):** Every doctrinal `structure`/`class` must have a proven inhabited model witness in `FormalCCC/Models/` with explicit non-triviality/distinctness proofs (e.g., $\exists x\, y : D,\; x \neq y$, distinct Persons, distinct moral objects/states) ruling out 1-element collapse.

## 2. Provenance & Implicit Premise Separation
- Every formal definition, structure field, or theorem translating CCC text must include a structured doc-comment provenance tag:
  `/-! @provenance ccc_id=<1..2865> span=<start..end> register=<R1_ONTOLOGY|R2_SACRAMENTAL|R3_DEONTIC|R4_PASTORAL> -/`
- Never sneak unstated Scholastic or philosophical background assumptions into direct textual modules just to make an *"In Brief"* entailment compile. Isolate every uncovered background bridge premise inside `FormalCCC/ImplicitPremises/` with an explicit premise ID (`IP-<NNN>`).

## 3. Shared-Workspace Concurrency & Epistemic Siloing (`Workspace: inherit`)
All subagents share this filesystem. Respect strict directory read/write boundaries:
- `FormalCCC/Kernel/` — **Write:** Kernel Architect ONLY (between waves). **Read:** All agents.
- `FormalCCC/BlindA/` — **Write:** Blind Autoformalizer A ONLY. **FORBIDDEN READS:** Must NEVER read `FormalCCC/BlindB/` or `FormalCCC/Adjudicated/`.
- `FormalCCC/BlindB/` — **Write:** Blind Autoformalizer B ONLY. **FORBIDDEN READS:** Must NEVER read `FormalCCC/BlindA/` or `FormalCCC/Adjudicated/`.
- `FormalCCC/Adjudicated/` — **Write:** Equivalence & Adjudication Verifier ONLY (freezes theorem signatures before proof repair).
- `FormalCCC/ImplicitPremises/` — **Write:** Adjudication / Entailment Provers (append/module-partitioned per cluster).
- `FormalCCC/Models/` & `FormalCCC/Mutants/` — **Write:** Consistency Model Provers & Red-Team Mutant Testers.

## 4. Serialized `lake build` Wave Protocol
- Parallel leaf workers MUST NOT invoke full `lake build` concurrently (which causes `.olean` lock/cache corruption). Leaf workers may typecheck their own isolated file via `lake env lean <path/to/File.lean>` against precompiled `.olean` caches.
- Only the **Kernel Architect** or **Checkpoint Gatekeeper** runs full `lake build` at wave and phase boundaries.

## 5. Register-Aware Completion Contract (All 2,865 Paragraphs)
- **All 2,865 Paragraphs (`1..2865`):** Must appear in `data/provenance.lock.json` validation, `data/graph/`, and `FormalCCC/Structure/` with verified citations and register tags.
- **Registers 1–3 (`R1_ONTOLOGY`, `R2_SACRAMENTAL`, `R3_DEONTIC`):** Require substantive formal types/constraints, non-trivial consistency models, *"In Brief"* entailment checks, and mutant coverage.
- **Register 4 (`R4_PASTORAL`):** Anchor in `FormalCCC/Structure/` citation graph with accurate typing; NEVER fabricate vacuous `True` theorems for liturgical/homiletic prose.

## 6. Open-Source Copyright & Git Hygiene
- Full-text CCC dumps are copyrighted. Keep raw and normalized full-text files strictly inside `.gitignore`d `data/raw/` and `data/normalized/` (reconstructible via `REPRODUCE.md`).
- Never stage or commit verbatim full-corpus text files or PDFs to Git.

## 7. Automated Gatekeeping & Disk-Backed State (`STATE.json`)
- No phase transition (`0 -> 1 -> 2 -> 3 -> 4`) is valid until `python3 scripts/verify_gate.py --phase <N>` exits with code `0`, `STATE.json` is updated, and an atomic Git commit (`chore(gate): verify phase <N>`) is recorded.
