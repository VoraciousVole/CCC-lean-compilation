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

2. **Handle Failures Honestly:**
   - **Forbidden `sorry` / `admit` / `axiom`:** Reject the module and dispatch a proof-completion pass without weakening locked signatures in `FormalCCC/Adjudicated/`.
   - **Epistemic Isolation Violation:** Delete any contaminated module that imported across `BlindA` and `BlindB` and re-run the blind formalizer cleanly.
   - **Copyright Hygiene Violation:** Immediately `git rm --cached` any raw/normalized full-text dump or PDF; ensure it remains inside `.gitignore`d `data/raw/` or `data/normalized/`.

3. **Record Checkpoint:**
   Once `--phase <N>` exits `0`, update `STATE.json` (`status: "verified"`, timestamp, and metrics) and create an atomic Git commit:
   ```bash
   git -C /home/antigravity/CCC-lean-compilation add -A
   git -C /home/antigravity/CCC-lean-compilation commit -m "chore(gate): verify phase <N>"
   ```
