---
description: Rules for constructive non-trivial model witnesses in FormalCCC/Models/.
---
# `FormalCCC/Models/` Rules (Constructive Consistency & Non-Triviality Witnesses)

1. **Inhabited Witness Requirement:** Every doctrinal `structure` or `class` in `FormalCCC/Adjudicated/` (and `FormalCCC/GlobalCoherence.lean`) must be instantiated by a concrete mathematical model in `FormalCCC/Models/` with **zero `sorry`s** and **zero custom `axiom`s**.
2. **Anti-Collapse / Non-Triviality Proof ($|D| > 1$):** Every model file must export at least one explicit non-degeneracy theorem tagged `@non_trivial_witness` proving that carrier types contain distinct elements and distinct doctrinal states (e.g., distinct Trinitarian Hypostases sharing one Ousia; valid-but-unfruitful vs. valid-and-fruitful sacramental states; objectively evil vs. licit moral acts), preventing trivial 1-point model satisfaction.
