---
description: Epistemic isolation rules for Blind Autoformalizer B.
---
# `FormalCCC/BlindB/` Rules (Epistemically Isolated Track B)

1. **STRICT EPISTEMIC ISOLATION:** Agents operating on Track B (`FormalCCC/BlindB/`) are **categorically forbidden** from listing, reading, grepping, or importing anything under `FormalCCC/BlindA/` or `FormalCCC/Adjudicated/`.
2. **Allowed Inputs:** You may read ONLY:
   - `FormalCCC/Kernel/` and `FormalCCC/Structure/`
   - Your assigned paragraph spans in `data/normalized/` and `data/graph/`
   - `schemas/`
3. **Namespace & Provenance:** Place all declarations in `namespace FormalCCC.BlindB.<Pillar>.<Cluster>` and attach `@provenance ccc_id=... span=... register=...` comments to every declaration.
4. **Leaf Typechecking Only:** Verify compilation with `lake env lean FormalCCC/BlindB/<path>.lean`. Do NOT run full `lake build`.
