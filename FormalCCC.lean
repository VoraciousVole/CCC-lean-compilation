import FormalCCC.Structure
import FormalCCC.Kernel
import FormalCCC.ImplicitPremises
import FormalCCC.Adjudicated
import FormalCCC.Models
import FormalCCC.Mutants
import FormalCCC.GlobalCoherence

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

/-- Structural index paragraph list length matches the expected Catechism paragraph count. -/
theorem structureMatchesExpectedCount :
    FormalCCC.Structure.allParagraphNodes.length = expectedParagraphCount :=
  FormalCCC.Structure.allParagraphNodes_len

end FormalCCC
