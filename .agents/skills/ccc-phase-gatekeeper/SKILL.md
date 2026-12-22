---
name: ccc-phase-gatekeeper
description: Run objective exit-gate checks for Phases 0-4 of the Catechism Formal Coherence Audit, verifying zero sorry/custom axioms, epistemic isolation between BlindA and BlindB, 2,865-paragraph structural coverage, non-trivial model witnesses, mutant refutations, open-source copyright hygiene, and clean lake build.
---
# CCC Phase Gatekeeper Skill

Use this skill at the end of every wave and every phase (`0`, `1`, `2`, `3`, `4`) before advancing `STATE.json` or reporting phase completion.

## Procedure

1. **Run Serialized Build & Gate Verification** (never concurrently with leaf workers):
   ```bash
   python3 /home/antigravity/CCC-lean-compilation/scripts/verify_gate.py --phase <N>
   ```
   *(For pre-kickoff or intermediate repository hygiene checks prior to Phase 0 completion, run `python3 /home/antigravity/CCC-lean-compilation/scripts/verify_gate.py --hygiene-only`.)*

2. **Verify Tightened Option B Spine Invariants (Gates 3 & 4):**
   - Keep `--phase 2` free of Gate 3/4 spine requirements while `M3.1-SPINE` is in progress.
   - **Gate 3:** Verify `FormalCCC/Models/CanonicalUniverse.lean` (`Ω₀`, `CanonicalPersonId`, `CanonicalSoulStage`, `personLedger`, `stepSacrament`, `stepAct`, `toKernelAct`, `toSacramentalConfig`), wave-sharded `FormalCCC/Models/Spine/*.lean` (`<= 10` clusters per shard, importing `CanonicalUniverse`, using `Ω₀` and `rfl`), `FormalCCC/Models/Pillar{1..4}/Pillar{1..4}Coherence.lean`, `= rfl` `Ω₀` projections on newly authored Pillar 2–4 cluster models (exempting frozen legacy `Baptism.lean`, `MoralityOfHumanActs.lean`, and pre-spine `Models/Pillar1/*.lean`), `T5-ADV-02` (`>= 1` strict `@non_trivial_witness` in every `.lean` file under `FormalCCC/Models/`), and `T2-F11-05` span bounds on `@provenance` tags.
   - **Gate 4:** Verify `FormalCCC/GlobalCoherence.lean` imports `FormalCCC.Models.CanonicalUniverse`, `FormalCCC.Models.Pillar{1..4}.Pillar{1..4}Coherence`, and transitively `FormalCCC.Structure.*`, and proves concrete pointwise cross-pillar trace theorems over `Ω₀`, `stepSacrament`/`stepAct`, `personLedger`/`toKernelAct`, `rfl`, and `CanonicalPerson`/`Ω₀.Person`/`CanonicalAct`/`Ω₀.Act` (rejecting shallow tuple bundles).
   - After serialized `lake build`, run `T5-ADV-01..06` (`tests/test_tier5_adversarial_hardening.py`).

3. **Handle Failures Honestly:**
   - **Forbidden `sorry` / `admit` / `axiom`:** Reject the module and dispatch a proof-completion pass without weakening locked signatures in `FormalCCC/Adjudicated/`.
   - **Epistemic Isolation Violation:** Delete any contaminated module that imported across `BlindA` and `BlindB` and re-run the blind formalizer cleanly.
   - **Copyright Hygiene Violation:** Immediately `git rm --cached` any raw/normalized full-text dump or PDF; ensure it remains inside `.gitignore`d `data/raw/` or `data/normalized/`.

4. **Record Checkpoint:**
   Once `--phase <N>` exits `0`, update `STATE.json` (`status: "verified"`, timestamp, and metrics) and create an atomic Git commit:
   ```bash
   git -C /home/antigravity/CCC-lean-compilation add -A
   git -C /home/antigravity/CCC-lean-compilation commit -m "chore(gate): verify phase <N>"
   ```
