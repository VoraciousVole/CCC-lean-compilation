---
description: Epistemic isolation rules for Blind Autoformalizer A.
---
# `FormalCCC/BlindA/` Rules (Epistemically Isolated Track A)

1. **STRICT EPISTEMIC ISOLATION:** Agents operating on Track A (`FormalCCC/BlindA/`) are **categorically forbidden** from listing, reading, grepping, or importing anything under `FormalCCC/BlindB/` or `FormalCCC/Adjudicated/`.
2. **Allowed Inputs:** You may read ONLY:
   - `FormalCCC/Kernel/` and `FormalCCC/Structure/`
   - Your assigned paragraph spans in `data/normalized/` and `data/graph/`
   - `schemas/`
3. **Namespace & Provenance:** Place all declarations in `namespace FormalCCC.BlindA.<Pillar>.<Cluster>` and attach `@provenance ccc_id=... span=... register=...` comments to every declaration.
4. **Leaf Typechecking Only:** Verify compilation with `lake env lean FormalCCC/BlindA/<path>.lean`. Do NOT run full `lake build`.
