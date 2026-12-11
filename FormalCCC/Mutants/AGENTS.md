---
description: Red-Team adversarial heresy-mutant and non-triviality verification rules.
---
# `FormalCCC/Mutants/` Rules (Adversarial Red-Team Suite)

1. **Purpose:** Prove that adjudicated doctrinal formalizations in `FormalCCC/Adjudicated/` have real logical teeth and are not vacuously satisfied.
2. **Required Mutant Pattern (Positive Refutation Theorems, Not Broken Builds):**
   Encode each historical counter-position or structural relaxation (e.g., Modalism, Arianism, Subordinationism, Nestorianism, Monophysitism, Pelagianism, Semi-Pelagianism, Donatism, *ex opere operantis*-only sacramental validity, moral proportionalism/consequentialism, 1-element domain collapse) as a formal predicate/constraint `Mutant_<Name>` and **prove a machine-checked refutation theorem** inside `FormalCCC/Mutants/`:
   ```lean
   /-- @mutant id=MUT-<NNN> target=<Cluster> target_ccc=[...] -/
   theorem refutes_<mutant_name> (M : CanonicalClusterModel) : ¬ Mutant_<Name> M := by ...
   ```
   *(Encoding mutant rejection as a compiled `¬ Mutant M` theorem inside `lake build` ensures every regression build continuously verifies 100% mutant rejection without relying on brittle "expected compiler error" scripts!)*
3. **Escalation on Surviving Mutant:** If a mutant IS jointly satisfiable with `CanonicalClusterModel` (i.e., you can construct a model satisfying both), you have discovered an under-specified formalization (or genuine textual silence). Log the surviving mutant witness immediately and escalate to Adjudication to tighten the formalization if warranted by the verbatim CCC text.
