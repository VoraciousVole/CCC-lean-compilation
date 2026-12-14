import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.Pastoral

/-!
Top-level import hub for the shared Catechism Formal Coherence Kernel (`FormalCCC.Kernel`).
Re-exports:
- `Core`: provenance spans, cluster references, shared `VoluntaryIntention`, grace, freedom, conscience
- `Ontology`: `Ousia` vs. `Hypostasis`, analogical predication (`CCC 41..43`), causality & grace cooperation
- `CreedExt`: Pillar 1 extensions (`PrivatioBoni`/`CreationGoodness`, `CompositeHumanNature`/`OriginalSinTransmission`, `HypostaticUnion`, `EcclesialCommunion`, `EschatologicalJudgment`)
- `Sacramental`: *ex opere operato* validity/liceity/fruitfulness automaton, character, extraordinary channels
- `Deontic`: moral-act triad (`CCC 1749..1756`), intrinsic evil, culpability, double-effect boundary
- `Pastoral`: non-vacuous structural/typological/liturgical anchoring for `R4_PASTORAL`
-/
