import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Ontology
import FormalCCC.Kernel.CreedExt
import FormalCCC.Kernel.Sacramental
import FormalCCC.Kernel.SacramentsExt
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt
import FormalCCC.Kernel.Pastoral
import FormalCCC.Kernel.Prayer

/-!
Top-level import hub for the shared Catechism Formal Coherence Kernel (`FormalCCC.Kernel`).
Re-exports:
- `Core`: provenance spans, cluster references, shared `VoluntaryIntention`, grace, freedom, conscience
- `Ontology`: `Ousia` vs. `Hypostasis`, analogical predication (`CCC 41..43`), causality & grace cooperation
- `CreedExt`: Pillar 1 extensions (`PrivatioBoni`/`CreationGoodness`, `CompositeHumanNature`/`OriginalSinTransmission`, `HypostaticUnion`, `EcclesialCommunion`, `EschatologicalJudgment`)
- `Sacramental`: *ex opere operato* validity/liceity/fruitfulness automaton, character, extraordinary channels
- `SacramentsExt`: Pillar 2 extensions (liturgical economy, seven-sacrament taxonomy, Confirmation, Eucharistic transubstantiation, Penance faculty & seal, Anointing, Holy Orders degrees, Matrimony covenant, Sacramentals)
- `Deontic`: moral-act triad (`CCC 1749..1756`), intrinsic evil, culpability, double-effect boundary
- `MoralLawExt`: Pillar 3 extensions (beatitude teleology, virtue habits, sin gravity, law hierarchy, justification order, moral precept polarity, social justice principles)
- `Pastoral`: non-vacuous structural/typological/liturgical anchoring for `R4_PASTORAL`
- `Prayer`: Pillar 4 extensions (Trinitarian mediation, prayer forms/expressions, filial petition order, combat/perseverance bridge to `PastoralAnchor` and `RecipientDisposition.openToGrace`, heresy classifiers)
-/
