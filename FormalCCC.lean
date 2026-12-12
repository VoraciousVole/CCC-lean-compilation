/-!
Root module for the Catechism Formal Coherence Audit (`FormalCCC`).
Submodules live under `FormalCCC/` (`Kernel`, `Structure`, `BlindA`, `BlindB`,
`Adjudicated`, `ImplicitPremises`, `Models`, `Mutants`, and `GlobalCoherence`).
-/

namespace FormalCCC

/-- Semantic schema version aligned with `schemas/corpus_and_provenance.schema.json`. -/
def auditSchemaVersion : String := "1.0.0"

/-- Total number of numbered paragraphs in the Catechism of the Catholic Church. -/
def expectedParagraphCount : Nat := 2865

end FormalCCC
