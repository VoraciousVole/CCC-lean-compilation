---
description: Rules for cataloged implicit Scholastic and philosophical premises.
---
# `FormalCCC/ImplicitPremises/` Rules

1. Every unstated philosophical, metaphysical, juridical, or moral background premise required to close an *"In Brief"* entailment or cross-pillar integration proof MUST reside here as a named structure field or explicit hypothesis type—never as a global `axiom`.
2. Tag every premise declaration with:
   `/-! @implicit_premise id=IP-<NNN> tradition="<Aristotelian-Thomistic|Augustinian|Canonical|NaturalLaw|...>" bridges_ccc=[<body_ids> -> <in_brief_ids>] -/`
3. Confirm via countermodel witness (where feasible) that omitting `IP-<NNN>` genuinely leaves the entailment unprovable (proving the premise is non-redundant).
