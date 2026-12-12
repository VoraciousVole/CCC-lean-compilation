"""Shared static Lean 4 inspection and Z3 finite-model helpers for the E2E suite."""

import sys

sys.dont_write_bytecode = True

from .lean_inspector import (
    FORBIDDEN_TOKENS,
    VALID_REGISTERS,
    extract_declared_structures,
    extract_imports,
    find_char_literal_double_quote_hazards,
    find_epistemic_isolation_violations,
    find_forbidden_tokens,
    find_vacuous_true_theorems,
    parse_implicit_premise_tags,
    parse_mutant_tags,
    parse_non_trivial_witness_tags,
    parse_provenance_tags,
    strip_lean_comments_and_strings_safe,
)
from .z3_models import (
    check_analogical_predication_model,
    check_global_cross_pillar_model,
    check_moral_act_canonical_model,
    check_moral_proportionalism_mutant,
    check_sacramental_canonical_model,
    check_sacramental_donatism_mutant,
    check_trinity_canonical_model,
    check_trinity_modalism_mutant,
    check_trinity_one_element_collapse,
    check_trinity_tritheism_mutant,
)

__all__ = [
    "FORBIDDEN_TOKENS",
    "VALID_REGISTERS",
    "strip_lean_comments_and_strings_safe",
    "find_forbidden_tokens",
    "find_char_literal_double_quote_hazards",
    "find_epistemic_isolation_violations",
    "parse_provenance_tags",
    "parse_implicit_premise_tags",
    "parse_non_trivial_witness_tags",
    "parse_mutant_tags",
    "find_vacuous_true_theorems",
    "extract_declared_structures",
    "extract_imports",
    "check_trinity_canonical_model",
    "check_trinity_modalism_mutant",
    "check_trinity_tritheism_mutant",
    "check_trinity_one_element_collapse",
    "check_analogical_predication_model",
    "check_sacramental_canonical_model",
    "check_sacramental_donatism_mutant",
    "check_moral_act_canonical_model",
    "check_moral_proportionalism_mutant",
    "check_global_cross_pillar_model",
]
