---
description: Rules for Equivalence Adjudication, signature freezing, and In-Brief entailments.
---
# `FormalCCC/Adjudicated/` & `FormalCCC/ImplicitPremises/` Rules

1. **Equivalence Testing Before Synthesis:** For every dual-blind cluster, compare `FormalCCC.BlindA.<Cluster>` and `FormalCCC.BlindB.<Cluster>` via formal equivalence proofs (`A ↔ B` / structural isomorphism) or Z3/Lean counterexample search. Record every genuine semantic divergence in `data/graph/divergences.jsonl` (distinguishing translator error from genuine textual/scope ambiguity).
2. **Locked Theorem Signatures:** Once canonical structures and *"In Brief"* target theorem signatures are written into `FormalCCC/Adjudicated/`, **freeze the theorem statements**. Downstream proof-repair passes must never weaken conclusions or silently add hypotheses inline to turn a failing proof green.
3. **Implicit Premise Extraction:** When a section's formalized body paragraphs do not deductively entail its formalized *"In Brief"* summary paragraphs without an unstated Scholastic/philosophical lemma, define that lemma explicitly inside `FormalCCC/ImplicitPremises/` with structured metadata (`@implicit_premise id=IP-<NNN> required_by=[...] rationale="..."`) and import it explicitly into the entailment proof.
