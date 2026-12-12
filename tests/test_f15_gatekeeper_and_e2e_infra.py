"""Opaque-box E2E tests for Feature F15 (Gatekeeper Security, Lean AST, Z3 & Hygiene)."""

from __future__ import annotations

import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from conftest import compute_verified_phase
from helpers import (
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


def _run_cmd(
    args: list[str], cwd: Path, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, check=False)


def _collect_docstring_nodes(tree: ast.Module) -> set[int]:
    """Return id()s of AST Constant nodes that serve as module/class/function docstrings."""
    doc_ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if (
                node.body
                and isinstance(node.body[0], ast.Expr)
                and isinstance(node.body[0].value, ast.Constant)
                and isinstance(node.body[0].value.value, str)
            ):
                doc_ids.add(id(node.body[0].value))
    return doc_ids


# ---------------------------------------------------------------------------
# F15: Tier 1 Normal Contract (6 tests)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.always
def test_t1_f15_01_zero_copyrighted_ccc_prose_in_tests(repo_root: Path) -> None:
    tests_dir = repo_root / "tests"
    norm_path = repo_root / "data" / "normalized" / "paragraphs.jsonl"
    norm_hashes: set[str] = set()
    joined_norm = ""
    if norm_path.is_file():
        texts = [
            json.loads(line)["text"]
            for line in norm_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        norm_hashes = {hashlib.sha256(t.encode("utf-8")).hexdigest() for t in texts}
        joined_norm = "\x00".join(texts)

    lean_probe_re = re.compile(r"\b(?:theorem|lemma|structure|axiom|opaque|import|def)\b")
    for path in sorted(tests_dir.rglob("*")):
        if not path.is_file() or path.suffix not in (".py", ".ini"):
            continue
        raw = path.read_text(encoding="utf-8")
        assert not re.search(r'"ccc_id"\s*:\s*\d+.*"text"\s*:', raw), (
            f"Corpus dump pattern detected in {path}"
        )
        if path.suffix != ".py":
            continue

        tree = ast.parse(raw, filename=str(path))
        doc_ids = _collect_docstring_nodes(tree)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                val = node.value.strip()
                if not val:
                    continue
                if norm_hashes:
                    digest = hashlib.sha256(val.encode("utf-8")).hexdigest()
                    assert digest not in norm_hashes, f"Paragraph hash match in {path}:{node.lineno}"
                    if len(val) >= 60:
                        assert val not in joined_norm, (
                            f"Copyrighted corpus substring in {path}:{node.lineno}"
                        )
                if id(node) not in doc_ids and not lean_probe_re.search(val):
                    assert len(val) <= 400, (
                        f"Unexpectedly long literal ({len(val)} chars) in {path}:{node.lineno}"
                    )


@pytest.mark.tier1
@pytest.mark.always
def test_t1_f15_02_lean_inspector_parses_comments_strings_chars() -> None:
    safe_lean = "\n".join(
        [
            "-- sorry admit axiom opaque constant sorryAx",
            "/- outer /- inner sorry admit -/ still_comment axiom -/",
            'def s : String := "sorry admit axiom opaque @provenance ccc_id=1"',
            'def s_braces : String := "{sorry}"',
            "def c1 : Char := '\"'",
            "def c2 : Char := '\\''",
            "def x' : Nat := 1",
            "/-! @provenance ccc_id=253 span=0..42 register=R1_ONTOLOGY -/",
            '/-! @implicit_premise id=IP-001 tradition="Thomistic" bridges_ccc=[253,261] -/',
            "/-! @non_trivial_witness id=W0 -/",
            "theorem w : ∃ a b : Nat, a ≠ b := ⟨0, 1, by decide⟩",
            "/-! @mutant id=MUT-001 target=Modalism target_ccc=[254] -/",
            "theorem refutes_modalism (M : Prop) : M → ¬ (¬ M) := by intro hm hnm; exact hnm hm",
        ]
    )

    assert find_forbidden_tokens(safe_lean) == []
    stripped = strip_lean_comments_and_strings_safe(safe_lean)
    assert "x'" in stripped
    assert "sorry" not in stripped

    # Interpolated strings expose code inside {...} (including nested braces) while plain "{sorry}" stays ignored
    interp_src = "\n".join(
        [
            'def ok_plain : String := "{sorry}"',
            'def bad_interp : String := s!"{(sorry : Nat)}"',
            'def bad_nested : String := s!"{ { a := admit } }"',
            'def ok_nested_str : String := s!"{ "sorry" }"',
        ]
    )
    assert find_forbidden_tokens(interp_src) == [(2, "sorry"), (3, "admit")]

    # Guillemet identifiers with punctuation must not mask `sorry` or break `extract_imports` / char hazards
    guil_src = "\n".join(
        [
            'def «a"b» : Nat := sorry',
            "def «a--b» : Nat := sorry",
            "def «a/-b» : Nat := sorry",
            'def x : String := s!"{ let «}» := 1; (sorry : Nat) }"',
        ]
    )
    assert find_forbidden_tokens(guil_src) == [(1, "sorry"), (2, "sorry"), (3, "sorry"), (4, "sorry")]
    assert find_char_literal_double_quote_hazards('def «a"b» : Nat := 1\ndef q : Char := \'"\'\n') == [2]
    assert extract_imports(
        "import FormalCCC.«BlindB».Foo\nimport «FormalCCC» . «Adjudicated» . Bar\n"
    ) == ["FormalCCC.«BlindB».Foo", "«FormalCCC».«Adjudicated».Bar"]

    # Closing-delimiter, numeric-literal (incl. underscore), and ∅ adjacent imports caught while dotted/identifier-digit names stay unflagged
    assert extract_imports(
        "def ok : Nat := (1)import FormalCCC.BlindB.Adj\n"
        "def ok2 : Nat := 0import FormalCCC.BlindB.NumAdj\n"
        "def ok3 : Nat := 0x1Aimport FormalCCC.BlindB.HexAdj\n"
        "def ok4 : Nat := 1_000import FormalCCC.BlindB.UnderAdj\n"
        "def ok5 : List Nat := ∅import FormalCCC.BlindB.EmptyAdj\n"
        "def Foo.import : Nat := 1\n"
        "def foo0import : Nat := 1\n"
        "def foo_1_000import : Nat := 1\n"
    ) == [
        "FormalCCC.BlindB.Adj",
        "FormalCCC.BlindB.NumAdj",
        "FormalCCC.BlindB.HexAdj",
        "FormalCCC.BlindB.UnderAdj",
        "FormalCCC.BlindB.EmptyAdj",
    ]

    # Epistemic isolation allowlist & guillemet-quoted namespace checks
    assert find_epistemic_isolation_violations(
        "FormalCCC/BlindA/Test.lean", "import FormalCCC.«BlindB».Foo\n"
    ) == [(1, "FormalCCC.«BlindB»")]
    assert find_epistemic_isolation_violations(
        "FormalCCC/BlindB/Test.lean", "import FormalCCC.«Adjudicated».Bar\n"
    ) == [(1, "FormalCCC.«Adjudicated»")]
    for track_path in ("FormalCCC/BlindA/Pillar1/T.lean", "FormalCCC/BlindB/Pillar1/T.lean"):
        for bad_imp in (
            "import FormalCCC\n",
            "import «FormalCCC»\n",
            "import FormalCCC.Models.Pillar1.Trinity\n",
            "import FormalCCC.Mutants.Pillar1.Trinity\n",
            "import FormalCCC.ImplicitPremises.Trinity\n",
            "import FormalCCC.GlobalCoherence\n",
            "import FormalCCC.KernelEvil\n",
        ):
            assert find_epistemic_isolation_violations(track_path, bad_imp), (
                f"Expected epistemic violation for {bad_imp!r} in {track_path}"
            )
        for ok_imp in (
            "import FormalCCC.Kernel\n",
            "import FormalCCC.Kernel.Core\n",
            "import FormalCCC.Structure\n",
            "import FormalCCC.Structure.Pillar1\n",
        ):
            assert find_epistemic_isolation_violations(track_path, ok_imp) == []

    prov = parse_provenance_tags(safe_lean)
    assert len(prov) == 1
    assert prov[0]["ccc_id"] == 253 and prov[0]["span_end"] == 42

    ips = parse_implicit_premise_tags(safe_lean)
    assert len(ips) == 1 and ips[0]["id"] == "IP-001"

    wits = parse_non_trivial_witness_tags(safe_lean)
    assert len(wits) == 1 and wits[0]["has_distinctness"] is True

    # Valid @[simp] decorated witness & inline trailing comment bind cleanly to following decl
    attr_wit = "/-! @non_trivial_witness id=W1 -/\n@[simp] theorem w1 : 1 ≠ 2 := by decide\n"
    attr_res = parse_non_trivial_witness_tags(attr_wit)
    assert len(attr_res) == 1
    assert attr_res[0]["declaration_name"] == "w1"
    assert attr_res[0]["has_distinctness"] is True
    assert attr_res[0]["is_vacuous_true"] is False

    inline_wit = (
        "def prev : Nat := 1 /-! @non_trivial_witness id=W_INLINE -/\n"
        "theorem real_wit : 1 ≠ 2 := by decide\n"
    )
    inline_res = parse_non_trivial_witness_tags(inline_wit)
    assert len(inline_res) == 1
    assert inline_res[0]["declaration_name"] == "real_wit"
    assert inline_res[0]["has_distinctness"] is True
    assert inline_res[0]["is_vacuous_true"] is False

    # Witness distinctness: positive controls vs Reviewer/Challenger bypasses
    cheat_wits = "\n".join(
        [
            "/-! @non_trivial_witness id=W_POS_NE -/",
            "theorem w_pos_ne : 1 ≠ 2 := by decide",
            "/-! @non_trivial_witness id=W_POS_EX -/",
            "theorem w_pos_ex : ∃ a b : Nat, a ≠ b := ⟨0, 1, by decide⟩",
            "/-! @non_trivial_witness id=W_POS_AND -/",
            "theorem w_pos_and : Father ≠ Son ∧ Son ≠ Spirit := ⟨h1, h2⟩",
            "/-! @non_trivial_witness id=W_POS_CARD -/",
            "theorem w_pos_card : Fintype.card D > 1 := by decide",
            "/-! @non_trivial_witness id=W_POS_FORALL -/",
            "theorem w_pos_forall : ∀ (_ : Nat), 1 ≠ 2 := fun _ => by decide",
            "/-! @non_trivial_witness id=W_POS_LET -/",
            "theorem w_pos_let : let a := 0; let b := 1; a ≠ b := by decide",
            "/-! @non_trivial_witness id=W_POS_PAND -/",
            "theorem w_pos_pand : And (1 ≠ 2) True := ⟨by decide, trivial⟩",
            "/-! @non_trivial_witness id=W_POS_POR -/",
            "theorem w_pos_por : Or (1 ≠ 2) (3 ≠ 4) := Or.inl (by decide)",
            "/-! @non_trivial_witness id=W_POS_MATCH -/",
            "theorem w_pos_match : Nat → 1 ≠ 2 | _ => by decide",
            "/-! @non_trivial_witness id=W_HYP -/",
            "theorem w_hyp (_ : 1 ≠ 2) : 1 = 1 := rfl",
            "/-! @non_trivial_witness id=W_FALSE -/",
            "theorem w_false (_ : False) : 1 ≠ 2 := False.elim ‹_›",
            "/-! @non_trivial_witness id=W_NTRUE -/",
            "theorem w_ntrue (_ : ¬ True) : 1 ≠ 2 := False.elim (‹_› trivial)",
            "/-! @non_trivial_witness id=W_PI_FALSE -/",
            "theorem w_pi_false : (h : False) → 1 ≠ 2 := fun h => False.elim h",
            "/-! @non_trivial_witness id=W_EX_PI_FALSE -/",
            "theorem w_ex_pi_false : ∃ x : Nat, (h : False) → x ≠ x := ⟨0, fun h => False.elim h⟩",
            "/-! @non_trivial_witness id=W_EX_EMPTY -/",
            "theorem w_ex_empty : ∃ _ : Empty, 1 ≠ 2 := sorry",
            "/-! @non_trivial_witness id=W_OR_TRUE -/",
            "theorem w_or_true : (1 ≠ 1) ∨ True := Or.inr trivial",
            "/-! @non_trivial_witness id=W_OR_EQ -/",
            "theorem w_or_eq : 1 ≠ 1 ∨ 0 = 0 := Or.inr rfl",
            "/-! @non_trivial_witness id=W_OR_NEG -/",
            "theorem w_or_neg : 1 ≠ 2 ∨ ¬ (1 ≠ 1) := Or.inl (by decide)",
            "/-! @non_trivial_witness id=W_CARD_OR_TRUE -/",
            "theorem w_card_or_true : (Fintype.card D > 1) ∨ True := Or.inr trivial",
            "/-! @non_trivial_witness id=W_NOT_NE -/",
            "theorem w_not_ne : ¬ (1 ≠ 1) := by decide",
            "/-! @non_trivial_witness id=W_CARD_NEG -/",
            "theorem w_card_neg : ¬ (Fintype.card D > 1) := by decide",
            "/-! @non_trivial_witness id=W_IFF -/",
            "theorem w_iff : (1 ≠ 1) ↔ False := by simp",
            "/-! @non_trivial_witness id=W_AND_FALSE -/",
            "theorem w_and_false : 1 ≠ 2 ∧ False := sorry",
            "/-! @non_trivial_witness id=W_IFF_ARROW -/",
            "theorem w_iff_arrow : False ↔ (1 = 1) → (1 ≠ 1) := ⟨False.elim, fun h => absurd rfl (h rfl)⟩",
            "/-! @non_trivial_witness id=W_EX_OR_TRUE -/",
            "theorem w_ex_or_true : Exists (fun x : Nat => x ≠ x) ∨ True := Or.inr trivial",
            "/-! @non_trivial_witness id=W_EX_IFF_FALSE -/",
            "theorem w_ex_iff_false : Exists (fun x : Nat => x ≠ x) ↔ False := ⟨fun ⟨x, h⟩ => h rfl, False.elim⟩",
            "/-! @non_trivial_witness id=W_EX_FALSE_ARROW -/",
            "theorem w_ex_false_arrow : Exists (fun (_ : False) => True) → 1 ≠ 2 := fun ⟨h, _⟩ => False.elim h",
            "/-! @non_trivial_witness id=W_EX_MAPSTO_ARROW -/",
            "theorem w_ex_mapsto_arrow : Exists (fun (_ : False) ↦ True) → 1 ≠ 2 := fun ⟨h, _⟩ => False.elim h",
            "/-! @non_trivial_witness id=W_EX_MAPSTO_OR -/",
            "theorem w_ex_mapsto_or : Exists (fun _ : Nat ↦ (1 ≠ 1) ∨ True) := ⟨0, Or.inr trivial⟩",
            "/-! @non_trivial_witness id=W_EX_MAPSTO_NOT -/",
            "theorem w_ex_mapsto_not : Exists (fun _ : Nat ↦ ¬ (1 ≠ 1)) := ⟨0, by decide⟩",
            "/-! @non_trivial_witness id=W_EX_NAMED_P -/",
            "theorem w_ex_named_p : Exists (p := fun _ : Nat => ¬ (1 ≠ 1)) := ⟨0, by decide⟩",
            "/-! @non_trivial_witness id=W_EX_PIPE -/",
            "theorem w_ex_pipe : Exists <| fun _ : Nat => ¬ (1 ≠ 1) := ⟨0, by decide⟩",
            "/-! @non_trivial_witness id=W_EX_AT -/",
            "theorem w_ex_at : @Exists False (fun _ => True) → 1 ≠ 2 := fun ⟨h, _⟩ => False.elim h",
            "/-! @non_trivial_witness id=W_EX_ALPHA -/",
            "theorem w_ex_alpha : Exists (α := False) (fun _ => True) → 1 ≠ 2 := fun ⟨h, _⟩ => False.elim h",
            "/-! @non_trivial_witness id=W_LET_NOT_NE -/",
            "theorem w_let_not_ne : (let _ := 1; ¬ (1 ≠ 1)) := by decide",
            "/-! @non_trivial_witness id=W_EX_LET -/",
            "theorem w_ex_let : (∃ _ : Nat, (let _ := 1; ¬ (1 ≠ 1))) := ⟨0, by decide⟩",
            "/-! @non_trivial_witness id=W_MATCH_BY -/",
            "theorem w_match_by : Nat → 1 = 1\n  | _ => (by have : 1 ≠ 2 := (by decide); exact rfl)",
            "/-! @non_trivial_witness id=W_MATCH_FUN -/",
            "theorem w_match_fun : Nat → 1 = 1\n  | _ => (fun _ : (1 ≠ 2) → True => rfl) (fun _ => trivial)",
            "/-! @non_trivial_witness id=W_OR_PREFIX -/",
            "theorem w_or_prefix : Or (1 ≠ 1) True := Or.inr trivial",
            "/-! @non_trivial_witness id=W_IFF_PREFIX -/",
            "theorem w_iff_prefix : Iff (1 ≠ 1) False := by simp",
            "/-! @non_trivial_witness id=W_IFF_CARD -/",
            "theorem w_iff_card : Iff (Fintype.card Empty > 1) False := by simp [Fintype.card]",
            "/-! @non_trivial_witness id=W_AND_HYP -/",
            "theorem w_and_hyp (h : And False True) : 1 ≠ 2 := False.elim h.1",
            "/-! @non_trivial_witness id=W_IFF_HYP -/",
            "theorem w_iff_hyp (h : Iff True False) : 1 ≠ 2 := False.elim (h.mp trivial)",
            "/-! @non_trivial_witness id=W_EQ_FALSE -/",
            "theorem w_eq_false : (1 ≠ 1) = False := by simp",
            "/-! @non_trivial_witness id=W_NE_TRUE -/",
            "theorem w_ne_true : (1 ≠ 1) ≠ True := by simp",
            "/-! @non_trivial_witness id=W_DECIDE_FALSE -/",
            "theorem w_decide_false : decide (1 ≠ 1) = false := rfl",
            "/-! @non_trivial_witness id=W_CARD_EQ_FALSE -/",
            "theorem w_card_eq_false : (Fintype.card Empty > 1) = False := by simp [Fintype.card]",
            "/-! @non_trivial_witness id=W_ITE_DEAD -/",
            "theorem w_ite_dead : (if True then 0 = 0 else 1 ≠ 2) := rfl",
            "/-! @non_trivial_witness id=W_FA_TRUE_HYP -/",
            "theorem w_fa_true_hyp (h : ∀ _ : True, False) : 1 ≠ 2 := False.elim (h trivial)",
            "/-! @non_trivial_witness id=W_FA_NAT_HYP -/",
            "theorem w_fa_nat_hyp (h : ∀ _ : Nat, False) : 1 ≠ 2 := False.elim (h 0)",
            # Stage B.9 valid term-level witnesses & cardinality positive controls
            "/-! @non_trivial_witness id=W_POS_ITE_TERM -/",
            "theorem w_pos_ite_term (n : Nat) : (if n = 0 then 1 else 2) ≠ 3 := by split <;> decide",
            "/-! @non_trivial_witness id=W_POS_SUBTYPE -/",
            "theorem w_pos_subtype : ({ val := 1, property := Nat.zero_lt_one } : { x : Nat // x > 0 }) ≠ ⟨2, Nat.zero_lt_two⟩ := by decide",
            "/-! @non_trivial_witness id=W_POS_FUN -/",
            "theorem w_pos_fun : (fun x : Nat => if x = 0 then 1 else 2) ≠ (fun _ => 0) := sorry",
            "/-! @non_trivial_witness id=W_POS_CARD_NAT -/",
            "theorem w_pos_card_nat : Nat.card D ≥ 2 := sorry",
            "/-! @non_trivial_witness id=W_POS_CARD_LE -/",
            "theorem w_pos_card_le : 2 ≤ Fintype.card D := sorry",
            "/-! @non_trivial_witness id=W_POS_CARD_LT -/",
            "theorem w_pos_card_lt : 1 < Fintype.card D := sorry",
            # Stage B.9 Reviewer & Challenger witness bypasses
            "/-! @non_trivial_witness id=W_PROP_EQ -/",
            "theorem w_prop_eq : (0 = 0) ≠ (0 = 1) := sorry",
            "/-! @non_trivial_witness id=W_PROP_LT -/",
            "theorem w_prop_lt : (1 < 2) ≠ (2 < 1) := sorry",
            "/-! @non_trivial_witness id=W_PROP_NEG -/",
            "theorem w_prop_neg : (¬ True) ≠ (¬ False) := sorry",
            "/-! @non_trivial_witness id=W_PROP_HEQ -/",
            "theorem w_prop_heq : (1 ≠ 2) ≍ (1 ≠ 2) := HEq.rfl",
            "/-! @non_trivial_witness id=W_LET_MATCH2 -/",
            "theorem w_let_match2 : let _ := match 0 with | 0 => 1 | _ => 2\n  Nat → True\n  | _ => (by have : 1 ≠ 2 := (by decide); exact trivial)",
            "/-! @non_trivial_witness id=W_NE_ALPHA -/",
            "theorem w_ne_alpha : Ne (α := Prop) (1 ≠ 1) True := sorry",
            "/-! @non_trivial_witness id=W_ITE_ALPHA -/",
            "theorem w_ite_alpha : ite (α := Prop) True (0 = 0) (1 ≠ 2) := rfl",
            "/-! @non_trivial_witness id=W_DITE_P -/",
            "theorem w_dite_p : dite True (fun _ => 0 = 0) (fun _ => 1 ≠ 2) := rfl",
            "/-! @non_trivial_witness id=W_EX_NAT_NEG -/",
            "theorem w_ex_nat_neg (h : ¬ (∃ _ : Nat, True)) : 1 ≠ 2 := False.elim (h ⟨0, trivial⟩)",
            "/-! @non_trivial_witness id=W_EX_ID_NEG -/",
            "theorem w_ex_id_neg (h : ¬ (Exists id)) : 1 ≠ 2 := False.elim (h ⟨True, trivial⟩)",
            "/-! @non_trivial_witness id=W_EX_REORDER -/",
            "theorem w_ex_reorder : Exists (p := fun _ : False => True) (α := False) → 1 ≠ 2 := fun ⟨h, _⟩ => False.elim h",
            "/-! @non_trivial_witness id=W_EX_PIPE_R -/",
            "theorem w_ex_pipe_r : ((fun _ : False => True) |> Exists) → 1 ≠ 2 := fun ⟨h, _⟩ => False.elim h",
            "/-! @non_trivial_witness id=W_FIN0 -/",
            "theorem w_fin0 (h : Fin 0) : 1 ≠ 2 := Fin.elim0 h",
            "/-! @non_trivial_witness id=W_PLIFT_F -/",
            "theorem w_plift_f (h : PLift False) : 1 ≠ 2 := False.elim h.down",
            "/-! @non_trivial_witness id=W_PROD_E -/",
            "theorem w_prod_e (h : Nat × Empty) : 1 ≠ 2 := Empty.elim h.2",
            "/-! @non_trivial_witness id=W_SUM_E -/",
            "theorem w_sum_e (h : Empty ⊕ Empty) : 1 ≠ 2 := sorry",
            "/-! @non_trivial_witness id=W_SUBTYPE_F -/",
            "theorem w_subtype_f (h : { _x : Nat // False }) : 1 ≠ 2 := False.elim h.2",
            "/-! @non_trivial_witness id=W_FA_PROP_F -/",
            "theorem w_fa_prop_f (h : ∀ (P : Prop), P → False) : 1 ≠ 2 := False.elim (h True trivial)",
            "/-! @non_trivial_witness id=W_LT_FALSE -/",
            "theorem w_lt_false (h : 1 < 0) : 1 ≠ 2 := by omega",
            "/-! @non_trivial_witness id=W_ARITH_FALSE -/",
            "theorem w_arith_false (h : 0 + 1 = 0) : 1 ≠ 2 := by omega",
            "/-! @non_trivial_witness id=W_EQ_ALPHA -/",
            "theorem w_eq_alpha : Eq (α := Prop) (1 ≠ 2) (1 ≠ 2) := rfl",
            "/-! @non_trivial_witness id=W_MATCH_DEAD -/",
            "theorem w_match_dead : (match 0 with | 0 => 0 = 0 | _ => 1 ≠ 2) := rfl",
            "/-! @non_trivial_witness id=W_BETA_OR -/",
            "theorem w_beta_or : (fun _ : Nat => (1 ≠ 1) ∨ True) 0 := Or.inr trivial",
            "/-! @non_trivial_witness id=W_RAW_BETA -/",
            "theorem w_raw_beta : (fun _ : Prop => True) (1 ≠ 2) := trivial",
            "/-! @non_trivial_witness id=W_RAW_NONEMPTY -/",
            "theorem w_raw_nonempty : Nonempty (PLift (1 ≠ 2 ∨ True)) := ⟨⟨Or.inr trivial⟩⟩",
            "/-! @non_trivial_witness id=W_RAW_NE_VAR -/",
            "theorem w_raw_ne_var : ∀ (Ne : Prop), Ne → Ne := fun _ h => h",
            "/-! @non_trivial_witness id=W_RAW_CARD_VAR -/",
            "theorem w_raw_card_var (card : Nat) : 1 < 2 + card := by omega",
            "/-! @non_trivial_witness id=W_RAW_CARD_ADD -/",
            "theorem w_raw_card_add : Fintype.card Empty + 2 > 1 := by omega",
            "/-! @non_trivial_witness id=W_RAW_ZERO_LT -/",
            "theorem w_raw_zero_lt : 0 < (if 1 ≠ 2 then 1 else 1) := by decide",
            "/-! @non_trivial_witness id=W_CARD_EMPTY -/",
            "theorem w_card_empty : Fintype.card Empty > 1 := sorry",
            # Stage B.10 positive controls & Challenger witness bypasses
            "/-! @non_trivial_witness id=W_OK_NLS -/",
            "theorem w_ok_nl_shadow :\n  let a := 0\n  let a := 1\n  0 ≠ a := by decide",
            "/-! @non_trivial_witness id=W_OK_FN_SHADOW -/",
            "theorem w_ok_fn_shadow :\n  let x := 0\n  let f (x : Nat) : Nat := x\n  f 1 ≠ x := by decide",
            "/-! @non_trivial_witness id=W_OK_FN_MIXED_SHADOW -/",
            "theorem w_ok_fn_mixed_shadow :\n  let x := 0\n  let f x (y : Nat) : Nat := x + y\n  f 1 2 ≠ x := by decide",
            "/-! @non_trivial_witness id=W_OK_LIST_LEN -/",
            "theorem w_ok_list_len : List.length [1, 2] > 1 := by decide",
            "/-! @non_trivial_witness id=W_OK_LIST_DOT -/",
            "theorem w_ok_list_dot : [1, 2].length > 1 := by decide",
            "/-! @non_trivial_witness id=W_OK_ARR_SIZE -/",
            "theorem w_ok_arr_size : Array.size #[1, 2] > 1 := by decide",
            "/-! @non_trivial_witness id=W_OK_COND_TERM -/",
            "theorem w_ok_cond_term (n : Nat) : cond (n == 0) 1 2 ≠ 3 := sorry",
            "/-! @non_trivial_witness id=W_NL_SHADOW -/",
            "theorem w_nl_shadow :\n  let P := 1 ≠ 2\n  let P := True\n  P := trivial",
            "/-! @non_trivial_witness id=W_DEC_NE_F -/",
            "theorem w_dec_ne_f (h : decide (1 ≠ 2) = false) : 1 ≠ 2 := by contradiction",
            "/-! @non_trivial_witness id=W_BEQ_NE -/",
            "theorem w_beq_ne : (0 == 0) ≠ (0 == 1) := by decide",
            "/-! @non_trivial_witness id=W_BOOL_NOT_NE -/",
            "theorem w_bool_not_ne : (!false) ≠ false := by decide",
            "/-! @non_trivial_witness id=W_BETA_MULTI -/",
            "theorem w_beta_multi (h : (fun (_ _ : Nat) => False) 0 1) : 1 ≠ 2 := False.elim h",
            "/-! @non_trivial_witness id=W_PAREN_EX -/",
            "theorem w_paren_ex : (Exists) (fun _ : False => True) → 1 ≠ 2 := fun ⟨h, _⟩ => False.elim h",
            "/-! @non_trivial_witness id=W_EX_PROP -/",
            "theorem w_ex_prop (h : ¬ (∃ P : Prop, P)) : 1 ≠ 2 := False.elim (h ⟨True, trivial⟩)",
            "/-! @non_trivial_witness id=W_TYPE_FALSE -/",
            "theorem w_type_false (h : ∀ (α : Type), α → False) : 1 ≠ 2 := False.elim (h Unit ())",
            "/-! @non_trivial_witness id=W_SUB_TRUE -/",
            "theorem w_sub_true (h : ∀ _ : { _x : Nat // True }, False) : 1 ≠ 2 := False.elim (h ⟨0, trivial⟩)",
            "/-! @non_trivial_witness id=W_LIST_EMPTY -/",
            "theorem w_list_empty : List.length [] > 1 := sorry",
            "/-! @non_trivial_witness id=W_LIST_EMPTY_TYPED -/",
            "theorem w_list_empty_typed : List.length ([] : List Nat) > 1 := sorry",
            "/-! @non_trivial_witness id=W_LIST_EMPTY_DOT -/",
            "theorem w_list_empty_dot : [].length > 1 := sorry",
            "/-! @non_trivial_witness id=W_LIST_SINGLETON -/",
            "theorem w_list_singleton : List.length [1] > 1 := sorry",
            # Stage B.11 positive controls & Reviewer/Challenger witness bypasses
            "/-! @non_trivial_witness id=W_OK_FUN_SHADOW -/",
            "theorem w_ok_fun_shadow :\n  let x := 0\n  (fun (x : Nat) => 0 ≠ x) 1 := by decide",
            "/-! @non_trivial_witness id=W_OK_COND_ADD -/",
            "theorem w_ok_cond_add (n : Nat) : 1 + cond (n == 0) 1 2 ≠ 4 := sorry",
            "/-! @non_trivial_witness id=W_OK_SUBTYPE_CARD -/",
            "theorem w_ok_subtype_card : Nat.card { x : Fin 3 // x.1 < 2 } > 1 := by decide",
            "/-! @non_trivial_witness id=W_OK_CDOT_FN -/",
            "theorem w_ok_cdot_fn : (· = 0) ≠ (· = 1) := sorry",
            "/-! @non_trivial_witness id=W_OK_LET_SELF_PARAM -/",
            "theorem w_ok_let_self_param (x : Nat) : let x := x + 1; 0 ≠ x := by omega",
            "/-! @non_trivial_witness id=W_OK_ORPAT -/",
            "theorem w_ok_orpat (n : Nat) : match n with | 0 | 1 => 1 ≠ 2 | _ => 3 ≠ 4 := sorry",
            "/-! @non_trivial_witness id=W_OK_LET_PIPE -/",
            "theorem w_ok_let_pipe (n : Nat) :\n  let f : Nat → Nat\n  | 0 => 1\n  | _ => 2\n  f n ≠ 3 := sorry",
            "/-! @non_trivial_witness id=W_CHEAT_QUANT_SHADOW -/",
            "theorem w_cheat_quant_shadow :\n  let x := False\n  (∀ (x : Prop), x) → 1 ≠ 2 := fun h => False.elim (h False)",
            "/-! @non_trivial_witness id=W_CHEAT_FUN_SHADOW -/",
            "theorem w_cheat_fun_shadow :\n  let x := 0\n  (fun (x : Nat) => 1 = 0) 1 → 1 ≠ 2 := fun h => False.elim (Nat.noConfusion h)",
            "/-! @non_trivial_witness id=W_QUANT_SHADOW_EX -/",
            "theorem w_quant_shadow_ex :\n  let x := Nat\n  ¬ (∃ (x : Prop), x) → 1 ≠ 2 := fun h => False.elim (h ⟨True, trivial⟩)",
            "/-! @non_trivial_witness id=W_CHEAT_TY_EX -/",
            "theorem w_cheat_ty_ex :\n  let T := Empty\n  (∃ _x : T, True) → 1 ≠ 2 := fun ⟨x, _⟩ => Empty.elim x",
            "/-! @non_trivial_witness id=W_CHEAT_SUB_TY -/",
            "theorem w_cheat_sub_ty :\n  let T := Empty\n  { _x : T // True } → 1 ≠ 2 := fun ⟨x, _⟩ => Empty.elim x",
            "/-! @non_trivial_witness id=W_LEN_GT_0 -/",
            "theorem w_len_gt_0 : List.length [1, 2] > 0 := by decide",
            "/-! @non_trivial_witness id=W_BETA_SELF -/",
            "theorem w_beta_self (P : Prop) (h : (fun P : Prop => False) P) : 1 ≠ 2 := False.elim h",
            "/-! @non_trivial_witness id=W_LET_SELF -/",
            "theorem w_let_self (P : Prop) (h : let P := False ∧ P; P) : 1 ≠ 2 := False.elim h.1",
            "/-! @non_trivial_witness id=W_LET_SELF_IF -/",
            "theorem w_let_self_if (P : Prop) (h : let P := if True then False else P; P) : 1 ≠ 2 := False.elim h",
            "/-! @non_trivial_witness id=W_CONT_SHADOW -/",
            "theorem w_cont_shadow :\n  let P := True\n  let P := False\n    ∧\n    P\n  P → 1 ≠ 2 := fun h => False.elim h.1",
            "/-! @non_trivial_witness id=W_LET_PIPE -/",
            "theorem w_let_pipe (h : let f : Nat → Prop\n  | 0 => False\n  | _ => False\n  f 0) : 1 ≠ 2 := False.elim h",
            "/-! @non_trivial_witness id=W_PI_PROP_ARROW -/",
            "theorem w_pi_prop_arrow (h : (P : Prop) → P → False) : 1 ≠ 2 := False.elim (h True trivial)",
            "/-! @non_trivial_witness id=W_PI_TYPE_ARROW -/",
            "theorem w_pi_type_arrow (h : (α : Type) → α → False) : 1 ≠ 2 := False.elim (h Unit ())",
            "/-! @non_trivial_witness id=W_EX_UNANNOT -/",
            "theorem w_ex_unannot (h : ¬ (∃ P, P)) : 1 ≠ 2 := False.elim (h ⟨True, trivial⟩)",
            "/-! @non_trivial_witness id=W_P_IMP_P_HYP -/",
            "theorem w_p_imp_p_hyp (P : Prop) (h : ¬ (P → P)) : 1 ≠ 2 := False.elim (h id)",
            "/-! @non_trivial_witness id=W_LEN_EQ -/",
            "theorem w_len_eq (h : ([] : List Nat).length = 1) : 1 ≠ 2 := by cases h",
            "/-! @non_trivial_witness id=W_ARR_EQ -/",
            "theorem w_arr_eq (h : #[1].size ≠ 1) : 1 ≠ 2 := by contradiction",
            "/-! @non_trivial_witness id=W_FCONST -/",
            "theorem w_fconst (h : Function.const Nat False 0) : 1 ≠ 2 := False.elim h",
            "/-! @non_trivial_witness id=W_CDOT_EQ_SELF -/",
            "theorem w_cdot_eq_self : (· = 0) ≠ (· = 0) := sorry",
            "/-! @non_trivial_witness id=W_CDOT_APP -/",
            "theorem w_cdot_app : ((· = 0) 0) ≠ ((· = 0) 1) := sorry",
        ]
    )
    cw_parsed = {w["attrs"]["id"]: w for w in parse_non_trivial_witness_tags(cheat_wits)}
    for ok_wid in (
        "W_POS_NE",
        "W_POS_EX",
        "W_POS_AND",
        "W_POS_CARD",
        "W_POS_FORALL",
        "W_POS_LET",
        "W_POS_PAND",
        "W_POS_POR",
        "W_POS_MATCH",
        "W_POS_ITE_TERM",
        "W_POS_SUBTYPE",
        "W_POS_FUN",
        "W_POS_CARD_NAT",
        "W_POS_CARD_LE",
        "W_POS_CARD_LT",
        "W_OK_NLS",
        "W_OK_FN_SHADOW",
        "W_OK_FN_MIXED_SHADOW",
        "W_OK_LIST_LEN",
        "W_OK_LIST_DOT",
        "W_OK_ARR_SIZE",
        "W_OK_COND_TERM",
        "W_OK_FUN_SHADOW",
        "W_OK_COND_ADD",
        "W_OK_SUBTYPE_CARD",
        "W_OK_CDOT_FN",
        "W_OK_LET_SELF_PARAM",
        "W_OK_ORPAT",
        "W_OK_LET_PIPE",
    ):
        assert cw_parsed[ok_wid]["has_distinctness"] is True, f"{ok_wid} must pass distinctness"
        assert not cw_parsed[ok_wid]["is_vacuous_true"]
        assert not cw_parsed[ok_wid]["has_false_hypothesis"]
        assert cw_parsed[ok_wid]["ret_type"] is not None
    for card_wid in (
        "W_POS_CARD",
        "W_POS_CARD_NAT",
        "W_POS_CARD_LE",
        "W_POS_CARD_LT",
        "W_OK_LIST_LEN",
        "W_OK_LIST_DOT",
        "W_OK_ARR_SIZE",
        "W_OK_SUBTYPE_CARD",
    ):
        assert cw_parsed[card_wid]["has_cardinality"] is True

    for bad_wid in (
        "W_HYP",
        "W_FALSE",
        "W_NTRUE",
        "W_PI_FALSE",
        "W_EX_PI_FALSE",
        "W_EX_EMPTY",
        "W_OR_TRUE",
        "W_OR_EQ",
        "W_OR_NEG",
        "W_CARD_OR_TRUE",
        "W_NOT_NE",
        "W_CARD_NEG",
        "W_IFF",
        "W_AND_FALSE",
        "W_IFF_ARROW",
        "W_EX_OR_TRUE",
        "W_EX_IFF_FALSE",
        "W_EX_FALSE_ARROW",
        "W_EX_MAPSTO_ARROW",
        "W_EX_MAPSTO_OR",
        "W_EX_MAPSTO_NOT",
        "W_EX_NAMED_P",
        "W_EX_PIPE",
        "W_EX_AT",
        "W_EX_ALPHA",
        "W_LET_NOT_NE",
        "W_EX_LET",
        "W_MATCH_BY",
        "W_MATCH_FUN",
        "W_OR_PREFIX",
        "W_IFF_PREFIX",
        "W_IFF_CARD",
        "W_AND_HYP",
        "W_IFF_HYP",
        "W_EQ_FALSE",
        "W_NE_TRUE",
        "W_DECIDE_FALSE",
        "W_CARD_EQ_FALSE",
        "W_ITE_DEAD",
        "W_FA_TRUE_HYP",
        "W_FA_NAT_HYP",
        "W_PROP_EQ",
        "W_PROP_LT",
        "W_PROP_NEG",
        "W_PROP_HEQ",
        "W_LET_MATCH2",
        "W_NE_ALPHA",
        "W_ITE_ALPHA",
        "W_DITE_P",
        "W_EX_NAT_NEG",
        "W_EX_ID_NEG",
        "W_EX_REORDER",
        "W_EX_PIPE_R",
        "W_FIN0",
        "W_PLIFT_F",
        "W_PROD_E",
        "W_SUM_E",
        "W_SUBTYPE_F",
        "W_FA_PROP_F",
        "W_LT_FALSE",
        "W_ARITH_FALSE",
        "W_EQ_ALPHA",
        "W_MATCH_DEAD",
        "W_BETA_OR",
        "W_RAW_BETA",
        "W_RAW_NONEMPTY",
        "W_RAW_NE_VAR",
        "W_RAW_CARD_VAR",
        "W_RAW_CARD_ADD",
        "W_RAW_ZERO_LT",
        "W_CARD_EMPTY",
        "W_NL_SHADOW",
        "W_DEC_NE_F",
        "W_BEQ_NE",
        "W_BOOL_NOT_NE",
        "W_BETA_MULTI",
        "W_PAREN_EX",
        "W_EX_PROP",
        "W_TYPE_FALSE",
        "W_SUB_TRUE",
        "W_LIST_EMPTY",
        "W_LIST_EMPTY_TYPED",
        "W_LIST_EMPTY_DOT",
        "W_LIST_SINGLETON",
        "W_CHEAT_QUANT_SHADOW",
        "W_CHEAT_FUN_SHADOW",
        "W_QUANT_SHADOW_EX",
        "W_CHEAT_TY_EX",
        "W_CHEAT_SUB_TY",
        "W_LEN_GT_0",
        "W_BETA_SELF",
        "W_LET_SELF",
        "W_LET_SELF_IF",
        "W_CONT_SHADOW",
        "W_LET_PIPE",
        "W_PI_PROP_ARROW",
        "W_PI_TYPE_ARROW",
        "W_EX_UNANNOT",
        "W_P_IMP_P_HYP",
        "W_LEN_EQ",
        "W_ARR_EQ",
        "W_FCONST",
        "W_CDOT_EQ_SELF",
        "W_CDOT_APP",
    ):
        assert cw_parsed[bad_wid]["has_distinctness"] is False, f"{bad_wid} must fail distinctness"
    assert cw_parsed["W_HYP"]["is_vacuous_true"] is False
    assert cw_parsed["W_NL_SHADOW"]["is_vacuous_true"] is True
    for fhyp_wid in (
        "W_FALSE",
        "W_AND_HYP",
        "W_IFF_HYP",
        "W_FA_TRUE_HYP",
        "W_FA_NAT_HYP",
        "W_EX_AT",
        "W_EX_NAT_NEG",
        "W_EX_ID_NEG",
        "W_EX_REORDER",
        "W_EX_PIPE_R",
        "W_FIN0",
        "W_PLIFT_F",
        "W_PROD_E",
        "W_SUM_E",
        "W_SUBTYPE_F",
        "W_FA_PROP_F",
        "W_LT_FALSE",
        "W_ARITH_FALSE",
        "W_DEC_NE_F",
        "W_BETA_MULTI",
        "W_PAREN_EX",
        "W_EX_PROP",
        "W_TYPE_FALSE",
        "W_SUB_TRUE",
        "W_CHEAT_QUANT_SHADOW",
        "W_CHEAT_FUN_SHADOW",
        "W_QUANT_SHADOW_EX",
        "W_CHEAT_TY_EX",
        "W_CHEAT_SUB_TY",
        "W_BETA_SELF",
        "W_LET_SELF",
        "W_LET_SELF_IF",
        "W_CONT_SHADOW",
        "W_LET_PIPE",
        "W_PI_PROP_ARROW",
        "W_PI_TYPE_ARROW",
        "W_EX_UNANNOT",
        "W_P_IMP_P_HYP",
        "W_LEN_EQ",
        "W_ARR_EQ",
        "W_FCONST",
    ):
        assert cw_parsed[fhyp_wid]["has_false_hypothesis"] is True, f"{fhyp_wid} must flag false hyp"

    muts = parse_mutant_tags(safe_lean)
    assert len(muts) == 1 and muts[0]["id"] == "MUT-001" and muts[0]["has_negation_type"] is True

    # Valid implication/∀-prefixed mutants vs Reviewer/Challenger uninhabited hyps & vacuous combinations
    mut_cases = "\n".join(
        [
            "/-! @mutant id=MUT-OK1 -/",
            "theorem refutes_ok1 : Canonical → ¬ Mutant := by intro hc hm; exact absurd hm hc",
            "/-! @mutant id=MUT-OK2 -/",
            "theorem refutes_ok2 (M : Canonical) : ¬ Mutant M := by intro hm; exact hm M",
            "/-! @mutant id=MUT-FORALL-OK -/",
            "theorem refutes_forall_ok : ∀ x : Nat, ¬ (x = x + 1) := by intro x h; omega",
            "/-! @mutant id=MUT-FORALL-PROP -/",
            "theorem refutes_forall_prop : ∀ (M : Prop), ¬ M := sorry",
            "/-! @mutant id=MUT-DNEG-POS -/",
            "theorem refutes_dneg_pos (M : Prop) : M → ¬ (¬ M) := fun hm hnm => hnm hm",
            "/-! @mutant id=MUT-OR-INNER -/",
            "theorem refutes_or_inner (P Q : Prop) : ¬ (P ∨ Q) := by intro h; exact absurd h h",
            "/-! @mutant id=MUT-LET-POS -/",
            "theorem refutes_let_pos : let M := Evil; ¬ M := sorry",
            "/-! @mutant id=MUT-TO-FALSE -/",
            "theorem refutes_to_false : Mutant → False := sorry",
            "/-! @mutant id=MUT-NOT-PIPE-OK -/",
            "theorem refutes_not_pipe_ok : Canonical → (Not <| Mutant) := sorry",
            "/-! @mutant id=MUT-BAD1 -/",
            "theorem refutes_bad1 : ¬ False := id",
            "/-! @mutant id=MUT-BAD2 -/",
            "theorem refutes_bad2 (h : 0 = 1) : ¬ (True) := by cases h",
            "/-! @mutant id=MUT-BAD3 -/",
            "theorem refutes_bad3 : Canonical → ¬ False := fun _ h => h",
            "/-! @mutant id=MUT-FORALL-CHEAT -/",
            "theorem refutes_forall_cheat : ∀ _ : Nat, False → ¬ (1 = 1) := fun _ h => False.elim h",
            "/-! @mutant id=MUT-OR-BYPASS -/",
            "theorem refutes_or_bypass : ¬ False ∨ True := Or.inr trivial",
            "/-! @mutant id=MUT-BRACE -/",
            "theorem refutes_brace {h : False} : ¬ (1 = 1) := False.elim h",
            "/-! @mutant id=MUT-SBRACE -/",
            "theorem refutes_sbrace ⦃h : False⦄ : ¬ (1 = 1) := False.elim h",
            "/-! @mutant id=MUT-DPAREN -/",
            "theorem refutes_dparen (h : ((False))) : ¬ (1 = 1) := False.elim h",
            "/-! @mutant id=MUT-NTRUE -/",
            "theorem refutes_ntrue (h : ¬ True) : ¬ (1 = 1) := False.elim (h trivial)",
            "/-! @mutant id=MUT-FORALL-NTRUE -/",
            "theorem refutes_fntrue : ∀ {h : ¬ True}, ¬ (1 = 1) := fun {h} => False.elim (h trivial)",
            "/-! @mutant id=MUT-PI-PAREN -/",
            "theorem refutes_pi_paren : (h : False) → ¬ (1 = 1) := fun h => False.elim h",
            "/-! @mutant id=MUT-PI-BRACE -/",
            "theorem refutes_pi_brace : {h : False} → ¬ (1 = 1) := fun {h} => False.elim h",
            "/-! @mutant id=MUT-PI-SBRACE -/",
            "theorem refutes_pi_sbrace : ⦃h : False⦄ → ¬ (1 = 1) := fun {h} => False.elim h",
            "/-! @mutant id=MUT-PI-NTRUE -/",
            "theorem refutes_pi_ntrue : (h : ¬ True) → ¬ (1 = 1) := fun h => False.elim (h trivial)",
            "/-! @mutant id=MUT-PI-EMPTY -/",
            "theorem refutes_pi_empty : (h : Empty) → ¬ (1 = 1) := fun h => Empty.elim h",
            "/-! @mutant id=MUT-FORALL-PI -/",
            "theorem refutes_forall_pi : ∀ _ : Nat, (h : False) → ¬ (1 = 1) := fun _ h => False.elim h",
            "/-! @mutant id=MUT-GUILF -/",
            "theorem refutes_guilf : ¬ «False» := id",
            "/-! @mutant id=MUT-ROOTF -/",
            "theorem refutes_rootf (h : _root_.False) : ¬ (1 = 1) := False.elim h",
            "/-! @mutant id=MUT-ROOTNOT -/",
            "theorem refutes_rootnot : _root_.Not _root_.«False» := id",
            "/-! @mutant id=MUT-NNT -/",
            "theorem refutes_nnt : ¬ ¬ True := fun h => h trivial",
            "/-! @mutant id=MUT-DNEG-PARENS -/",
            "theorem refutes_dneg_parens : ¬ (¬ ((True))) := fun h => h trivial",
            "/-! @mutant id=MUT-IMPNOT -/",
            "theorem refutes_impnot : ¬ (True → False) := fun h => h trivial",
            "/-! @mutant id=MUT-ANDNOT -/",
            "theorem refutes_andnot : ¬ (False ∧ True) := fun h => h.1",
            "/-! @mutant id=MUT-ORNOT -/",
            "theorem refutes_ornot : ¬ (False ∨ ¬ True) := fun h => h.elim id (fun ht => ht trivial)",
            "/-! @mutant id=MUT-IFFNOT -/",
            "theorem refutes_iffnot : ¬ (True ↔ False) := fun h => h.mp trivial",
            "/-! @mutant id=MUT-TIF -/",
            "theorem refutes_tif (h : True → False) : ¬ (1 = 1) := False.elim (h trivial)",
            "/-! @mutant id=MUT-IFF1 -/",
            "theorem refutes_iff1 (M : Prop) : ¬ M ↔ M → ¬ (0 = 0) := ⟨fun h m _ => h m, fun h m => absurd rfl (h m)⟩",
            "/-! @mutant id=MUT-IFF2 -/",
            "theorem refutes_iff2 : False ↔ (1 = 1) → ¬ (1 = 1) := ⟨False.elim, fun h => absurd rfl (h rfl)⟩",
            "/-! @mutant id=MUT-EX-AND -/",
            "theorem refutes_ex_and : ¬ (Exists (fun (_ : False) => True) ∧ True) := fun ⟨⟨h, _⟩, _⟩ => h",
            "/-! @mutant id=MUT-NEG-EX-MAPSTO -/",
            "theorem refutes_neg_ex_mapsto : ¬ Exists (fun (_ : False) ↦ True) := fun ⟨h, _⟩ => h",
            "/-! @mutant id=MUT-EX-MAPSTO -/",
            "theorem refutes_ex_mapsto : ¬ (Exists (fun _ : False ↦ True)) := fun ⟨h, _⟩ => h",
            "/-! @mutant id=MUT-EX-NAMED -/",
            "theorem refutes_ex_named : ¬ (Exists (p := fun _ : False => True)) := fun ⟨h, _⟩ => h",
            "/-! @mutant id=MUT-LET-FALSE -/",
            "theorem refutes_let_false : ¬ (let _ := 1; False) := fun h => h",
            "/-! @mutant id=MUT-HAVE-FALSE -/",
            "theorem refutes_have_false : ¬ (have _ := 1; False) := fun h => h",
            "/-! @mutant id=MUT-LET-ALIAS -/",
            "theorem refutes_let_alias : let P := False; ¬ P := fun h => h",
            "/-! @mutant id=MUT-HYP-LET -/",
            "theorem refutes_hyp_let (h : let _ := 1; False) : ¬ (1 = 1) := False.elim h",
            "/-! @mutant id=MUT-AND-FT -/",
            "theorem refutes_and_ft : ¬ (And False True) := fun h => h.1",
            "/-! @mutant id=MUT-IFF-TF -/",
            "theorem refutes_iff_tf : ¬ (Iff True False) := fun h => h.mp trivial",
            "/-! @mutant id=MUT-OR-UNINHAB -/",
            "theorem refutes_or_uninhab : ¬ (Or (Not True) (True → False)) := fun h => h.elim (fun ht => ht trivial) (fun hf => hf trivial)",
            "/-! @mutant id=MUT-HYP-AND -/",
            "theorem refutes_hyp_and (h : And False True) : ¬ (1 = 1) := False.elim h.1",
            "/-! @mutant id=MUT-HYP-IFF -/",
            "theorem refutes_hyp_iff (h : Iff True False) : ¬ (1 = 1) := False.elim (h.mp trivial)",
            "/-! @mutant id=MUT-AND-IMP -/",
            "theorem refutes_and_imp : (And False True) → False := fun h => h.1",
            "/-! @mutant id=MUT-NOT-PIPE -/",
            "theorem refutes_not_pipe : ¬ (Not <| True) := fun h => h trivial",
            "/-! @mutant id=MUT-NOT-PIPE-IMP -/",
            "theorem refutes_not_pipe_imp : Not <| True → False := fun h => h trivial",
            "/-! @mutant id=MUT-ITE-DEAD -/",
            "theorem refutes_ite_dead : ¬ (if True then False else (1 = 1)) := fun h => h",
            "/-! @mutant id=MUT-TRUE-EQ-FALSE -/",
            "theorem refutes_tef : ¬ (True = False) := by decide",
            "/-! @mutant id=MUT-ZERO-NE-ZERO -/",
            "theorem refutes_znz : ¬ (0 ≠ 0) := by decide",
            "/-! @mutant id=MUT-FA-TRUE -/",
            "theorem refutes_fa_true : ¬ (∀ _ : True, False) := fun h => h trivial",
            "/-! @mutant id=MUT-FA-NAT -/",
            "theorem refutes_fa_nat : ¬ (∀ _ : Nat, False) := fun h => h 0",
            "/-! @mutant id=MUT-HYP-FA-TRUE -/",
            "theorem refutes_hyp_fa_true (h : ∀ _ : True, False) : ¬ (1 = 1) := False.elim (h trivial)",
            "/-! @mutant id=MUT-HYP-FA-NAT -/",
            "theorem refutes_hyp_fa_nat (h : ∀ _ : Nat, False) : ¬ (1 = 1) := False.elim (h 0)",
            "/-! @mutant id=MUT-HYP-UNIT -/",
            "theorem refutes_hyp_unit (h : (_ : Unit) → False) : ¬ (1 = 1) := False.elim (h ())",
            "/-! @mutant id=MUT-NOT-EQ-FALSE -/",
            "theorem refutes_not_eq_false : Not Mutant = False := sorry",
            "namespace Dummy",
            "/-! @mutant id=MUT-DUP1 -/",
            "theorem refutes_dup : Canonical → ¬ Mutant := fun _ hm => hm",
            "end Dummy",
            "/-! @mutant id=MUT-DUP2 -/",
            "theorem refutes_dup (h : False) : ¬ (1 = 1) := False.elim h",
            # Stage B.9 Reviewer & Challenger mutant bypasses
            "/-! @mutant id=MUT-EQ-ALPHA -/",
            "theorem refutes_eq_alpha : ¬ Eq (α := Prop) True False := sorry",
            "/-! @mutant id=MUT-NEG-EQ-FALSE -/",
            "theorem refutes_neg_eq_false (Mutant : Prop) : ¬ Mutant = False := sorry",
            "/-! @mutant id=MUT-NEG-EQ-FALSE-P -/",
            "theorem refutes_neg_eq_false_p (Mutant : Prop) : ¬ (Mutant = False) := sorry",
            "/-! @mutant id=MUT-NEG-NE-TRUE -/",
            "theorem refutes_neg_ne_true (Mutant : Prop) : ¬ (Mutant ≠ True) := sorry",
            "/-! @mutant id=MUT-EX-NAT-NEG -/",
            "theorem refutes_ex_nat_neg : ¬ (¬ (∃ _ : Nat, True)) := fun h => h ⟨0, trivial⟩",
            "/-! @mutant id=MUT-EX-ID -/",
            "theorem refutes_ex_id : ¬ (¬ (Exists id)) := fun h => h ⟨True, trivial⟩",
            "/-! @mutant id=MUT-EX-NOT -/",
            "theorem refutes_ex_not : ¬ (¬ (Exists Not)) := fun h => h ⟨False, id⟩",
            "/-! @mutant id=MUT-EX-REORDER -/",
            "theorem refutes_ex_reorder : ¬ (Exists (p := fun _ : False => True) (α := False)) := fun ⟨h, _⟩ => h",
            "/-! @mutant id=MUT-EX-DOLLAR -/",
            "theorem refutes_ex_dollar : ¬ (Exists $ fun (_ : False) => True) := fun ⟨h, _⟩ => h",
            "/-! @mutant id=MUT-EX-PIPE-R -/",
            "theorem refutes_ex_pipe_r : ¬ ((fun _ : False => True) |> Exists) := fun ⟨h, _⟩ => h",
            "/-! @mutant id=MUT-NOT-PIPE-R -/",
            "theorem refutes_not_pipe_r : ¬ (True |> Not) := fun h => h trivial",
            "/-! @mutant id=MUT-COMP-NOT -/",
            "theorem refutes_comp_not : ¬ ((Not ∘ id) True) := fun h => h trivial",
            "/-! @mutant id=MUT-NONEMPTY-FIN0 -/",
            "theorem refutes_nonempty_fin0 : ¬ Nonempty (Fin 0) := sorry",
            "/-! @mutant id=MUT-FA-FIN1 -/",
            "theorem refutes_fa_fin1 : ¬ (∀ _ : Fin 1, False) := sorry",
            "/-! @mutant id=MUT-FA-FIN-SUCC -/",
            "theorem refutes_fa_fin_succ : ¬ (∀ (n : Nat) (_ : Fin (n + 1)), False) := sorry",
            "/-! @mutant id=MUT-FA-PROD -/",
            "theorem refutes_fa_prod : ¬ (∀ _ : Nat × Nat, False) := sorry",
            "/-! @mutant id=MUT-FA-SUM -/",
            "theorem refutes_fa_sum : ¬ (∀ _ : Nat ⊕ Empty, False) := sorry",
            "/-! @mutant id=MUT-FA-ARROW -/",
            "theorem refutes_fa_arrow : ¬ (∀ _ : (Unit → Unit), False) := sorry",
            "/-! @mutant id=MUT-FA-PROP-IMP -/",
            "theorem refutes_fa_prop_imp : ¬ (∀ (P : Prop), P → False) := sorry",
            "/-! @mutant id=MUT-LT-FALSE -/",
            "theorem refutes_lt_false : ¬ (1 < 0) := sorry",
            "/-! @mutant id=MUT-ARITH-NE -/",
            "theorem refutes_arith_ne : ¬ (0 + 1 ≠ 1) := sorry",
            "/-! @mutant id=MUT-IF-LT -/",
            "theorem refutes_if_lt : ¬ (if (0 < 1) then False else True) := sorry",
            "/-! @mutant id=MUT-EQ-DOT-BOOL -/",
            "theorem refutes_eq_dot_bool : ¬ (Eq (α := Bool) .true .false) := sorry",
            "/-! @mutant id=MUT-NEG-PROP-EQ -/",
            "theorem refutes_neg_prop_eq : ¬ ((¬ True) = (0 = 0)) := sorry",
            "/-! @mutant id=MUT-MATCH-FALSE -/",
            "theorem refutes_match_false : ¬ (match 0 with | _ => False) := id",
            "/-! @mutant id=MUT-DITE-FALSE -/",
            "theorem refutes_dite_false : ¬ (dite True (fun _ => False) (fun _ => True)) := id",
            "/-! @mutant id=MUT-BETA-FALSE -/",
            "theorem refutes_beta_false : ¬ ((fun (_ : Nat) => False) 0) := id",
            # Stage B.10 positive controls & Challenger mutant bypasses
            "/-! @mutant id=MUT-OK-NLS -/",
            "theorem refutes_ok_nl_shadow (Mutant : Prop) (hm : ¬ Mutant) :\n  let M := True\n  let M := Mutant\n  ¬ M := hm",
            "/-! @mutant id=MUT-NL-SHADOW -/",
            "theorem refutes_nl_shadow : let M := Mutant\n  let M := False\n  ¬ M := id",
            "/-! @mutant id=MUT-DEC-NE-HYP2 -/",
            "theorem refutes_dec_ne_hyp2 (Mutant : Prop) (h : decide (1 ≠ 2) = false) : ¬ Mutant := by contradiction",
            "/-! @mutant id=MUT-DEC-NE-DNEG -/",
            "theorem refutes_dec_ne_dneg : ¬ (¬ (decide (1 ≠ 2) = true)) := fun h => h rfl",
            "/-! @mutant id=MUT-HEQ-FALSE -/",
            "theorem refutes_heq_false (Mutant : Prop) (hm : Mutant) : ¬ (Mutant ≍ False) := fun h => Eq.mp (eq_of_heq h) hm",
            "/-! @mutant id=MUT-BEQ -/",
            "theorem refutes_beq : ¬ ((0 == 1) = true) := by decide",
            "/-! @mutant id=MUT-BETA-MULTI -/",
            "theorem refutes_beta_multi : ¬ ((fun (_ _ : Nat) => False) 0 1) := id",
            "/-! @mutant id=MUT-PID-F -/",
            "theorem refutes_pid_f : ¬ ((id) False) := id",
            "/-! @mutant id=MUT-PEX -/",
            "theorem refutes_pex : ¬ ((Exists) (fun _ : False => True)) := fun ⟨h, _⟩ => h",
            "/-! @mutant id=MUT-FC -/",
            "theorem refutes_fc : ¬ (Function.comp Not id True) := fun h => h trivial",
            "/-! @mutant id=MUT-EX-PROP -/",
            "theorem refutes_ex_prop : ¬ (¬ (∃ P : Prop, P)) := fun h => h ⟨True, trivial⟩",
            "/-! @mutant id=MUT-EX-PROP-NEG -/",
            "theorem refutes_ex_prop_neg : ¬ (¬ (∃ P : Prop, ¬ P)) := fun h => h ⟨False, id⟩",
            "/-! @mutant id=MUT-TYPE-FALSE -/",
            "theorem refutes_type_false : ¬ (∀ (α : Type), α → False) := fun h => h Unit ()",
            "/-! @mutant id=MUT-SUB-TRUE -/",
            "theorem refutes_sub_true : ¬ (∀ _ : { _x : Nat // True }, False) := fun h => h ⟨0, trivial⟩",
            # Stage B.11 positive controls & Reviewer/Challenger mutant bypasses
            "/-! @mutant id=MUT-OK-WHERE -/",
            "theorem refutes_ok_where (M : Prop) (hm : ¬ M) : ¬ M := aux\nwhere aux : ¬ M := hm",
            "/-! @mutant id=MUT-QUANT-SHADOW -/",
            "theorem refutes_quant_shadow (Mutant : Prop) :\n  let x := False\n  (∀ (x : Prop), x) → ¬ Mutant := fun h _ => h False",
            "/-! @mutant id=MUT-FUN-SHADOW -/",
            "theorem refutes_fun_shadow (Mutant : Prop) :\n  let x := 0\n  (fun (x : Nat) => 1 = 0) 1 → ¬ Mutant := fun h _ => False.elim (Nat.noConfusion h)",
            "/-! @mutant id=MUT-TY-EX -/",
            "theorem refutes_ty_ex (Mutant : Prop) :\n  let T := Empty\n  (∃ _x : T, True) → ¬ Mutant := fun ⟨x, _⟩ _ => Empty.elim x",
            "/-! @mutant id=MUT-SUB-TY -/",
            "theorem refutes_sub_ty (Mutant : Prop) :\n  let T := Empty\n  { _x : T // True } → ¬ Mutant := fun ⟨x, _⟩ _ => Empty.elim x",
            "/-! @mutant id=MUT-BETA-SELF -/",
            "theorem refutes_beta_self (P : Prop) : ¬ ((fun P : Prop => False) P) := id",
            "/-! @mutant id=MUT-LET-SELF -/",
            "theorem refutes_let_self (P : Prop) : ¬ (let P := False ∧ P; P) := fun h => h.1",
            "/-! @mutant id=MUT-LET-SELF-IF -/",
            "theorem refutes_let_self_if (P : Prop) : ¬ (let P := if True then False else P; P) := id",
            "/-! @mutant id=MUT-LET-PAT-SELF -/",
            "theorem refutes_let_pat_self (P : Prop) : ¬ (let (P, _) := (False ∧ P, True); P) := fun h => h.1",
            "/-! @mutant id=MUT-CONT-SHADOW -/",
            "theorem refutes_cont_shadow :\n  let M := True\n  let M := False\n    ∧\n    M\n  ¬ M := fun h => h.1",
            "/-! @mutant id=MUT-LET-PIPE -/",
            "theorem refutes_let_pipe :\n  let f : Nat → Prop\n  | 0 => False\n  | _ => False\n  ¬ f 0 := id",
            "/-! @mutant id=MUT-PI-PROP-ARROW -/",
            "theorem refutes_pi_prop_arrow : ¬ ((P : Prop) → P → False) := fun h => h True trivial",
            "/-! @mutant id=MUT-PI-TYPE-ARROW -/",
            "theorem refutes_pi_type_arrow : ¬ ((α : Type) → α → False) := fun h => h Unit ()",
            "/-! @mutant id=MUT-EX-UNANNOT -/",
            "theorem refutes_ex_unannot : ¬ (¬ (∃ P, P)) := fun h => h ⟨True, trivial⟩",
            "/-! @mutant id=MUT-P-IMP-P -/",
            "theorem refutes_p_imp_p (P : Prop) : ¬ (¬ (P → P)) := fun h => h id",
            "/-! @mutant id=MUT-P-IFF-P -/",
            "theorem refutes_p_iff_p (P : Prop) : ¬ (¬ (P ↔ P)) := fun h => h Iff.rfl",
            "/-! @mutant id=MUT-P-IMP-P-HYP -/",
            "theorem refutes_p_imp_p_hyp (Mutant : Prop) (h : ¬ (Mutant → Mutant)) : ¬ Mutant := False.elim (h id)",
            "/-! @mutant id=MUT-IF-AFFIRM -/",
            "theorem refutes_if_affirm (M : Prop) [Decidable M] (hm : M) : ¬ (if M then False else True) := by simp [hm]",
            "/-! @mutant id=MUT-LEN-EQ -/",
            "theorem refutes_len_eq : ¬ (([] : List Nat).length = 1) := by decide",
            "/-! @mutant id=MUT-ARR-EQ -/",
            "theorem refutes_arr_eq : ¬ (#[1].size ≠ 1) := by decide",
            "/-! @mutant id=MUT-FCONST -/",
            "theorem refutes_fconst : ¬ (Function.const Nat False 0) := id",
            "/-! @mutant id=MUT-AUDITOR-NONEMPTY -/",
            "theorem refutes_auditor_nonempty : ¬ (¬ (∃ (β : Type), Nonempty β)) := fun h => h ⟨Unit, ⟨()⟩⟩",
        ]
    )
    mut_parsed = {m["id"]: m for m in parse_mutant_tags(mut_cases)}
    for ok_mid in (
        "MUT-OK1",
        "MUT-OK2",
        "MUT-FORALL-OK",
        "MUT-FORALL-PROP",
        "MUT-DNEG-POS",
        "MUT-OR-INNER",
        "MUT-LET-POS",
        "MUT-TO-FALSE",
        "MUT-NOT-PIPE-OK",
        "MUT-DUP1",
        "MUT-OK-NLS",
        "MUT-OK-WHERE",
    ):
        assert mut_parsed[ok_mid]["has_negation_type"] is True and not mut_parsed[ok_mid]["has_false_hypothesis"]
    for vac_mid in (
        "MUT-BAD1",
        "MUT-BAD2",
        "MUT-BAD3",
        "MUT-OR-BYPASS",
        "MUT-GUILF",
        "MUT-ROOTNOT",
        "MUT-NNT",
        "MUT-DNEG-PARENS",
        "MUT-IMPNOT",
        "MUT-ANDNOT",
        "MUT-ORNOT",
        "MUT-IFFNOT",
        "MUT-IFF1",
        "MUT-IFF2",
        "MUT-EX-AND",
        "MUT-NEG-EX-MAPSTO",
        "MUT-EX-MAPSTO",
        "MUT-EX-NAMED",
        "MUT-LET-FALSE",
        "MUT-HAVE-FALSE",
        "MUT-LET-ALIAS",
        "MUT-AND-FT",
        "MUT-IFF-TF",
        "MUT-OR-UNINHAB",
        "MUT-NOT-PIPE",
        "MUT-NOT-PIPE-IMP",
        "MUT-ITE-DEAD",
        "MUT-TRUE-EQ-FALSE",
        "MUT-ZERO-NE-ZERO",
        "MUT-FA-TRUE",
        "MUT-FA-NAT",
        "MUT-NOT-EQ-FALSE",
        "MUT-EQ-ALPHA",
        "MUT-NEG-EQ-FALSE",
        "MUT-NEG-EQ-FALSE-P",
        "MUT-NEG-NE-TRUE",
        "MUT-EX-NAT-NEG",
        "MUT-EX-ID",
        "MUT-EX-NOT",
        "MUT-EX-REORDER",
        "MUT-EX-DOLLAR",
        "MUT-EX-PIPE-R",
        "MUT-NOT-PIPE-R",
        "MUT-COMP-NOT",
        "MUT-NONEMPTY-FIN0",
        "MUT-FA-FIN1",
        "MUT-FA-FIN-SUCC",
        "MUT-FA-PROD",
        "MUT-FA-SUM",
        "MUT-FA-ARROW",
        "MUT-FA-PROP-IMP",
        "MUT-LT-FALSE",
        "MUT-ARITH-NE",
        "MUT-IF-LT",
        "MUT-EQ-DOT-BOOL",
        "MUT-NEG-PROP-EQ",
        "MUT-MATCH-FALSE",
        "MUT-DITE-FALSE",
        "MUT-BETA-FALSE",
        "MUT-NL-SHADOW",
        "MUT-DEC-NE-DNEG",
        "MUT-HEQ-FALSE",
        "MUT-BEQ",
        "MUT-BETA-MULTI",
        "MUT-PID-F",
        "MUT-PEX",
        "MUT-FC",
        "MUT-EX-PROP",
        "MUT-EX-PROP-NEG",
        "MUT-TYPE-FALSE",
        "MUT-SUB-TRUE",
        "MUT-BETA-SELF",
        "MUT-LET-SELF",
        "MUT-LET-SELF-IF",
        "MUT-LET-PAT-SELF",
        "MUT-CONT-SHADOW",
        "MUT-LET-PIPE",
        "MUT-PI-PROP-ARROW",
        "MUT-PI-TYPE-ARROW",
        "MUT-EX-UNANNOT",
        "MUT-P-IMP-P",
        "MUT-P-IFF-P",
        "MUT-IF-AFFIRM",
        "MUT-LEN-EQ",
        "MUT-ARR-EQ",
        "MUT-FCONST",
        "MUT-AUDITOR-NONEMPTY",
    ):
        assert mut_parsed[vac_mid]["has_negation_type"] is False, f"{vac_mid} must fail negation check"
    for hyp_mid in (
        "MUT-FORALL-CHEAT",
        "MUT-BRACE",
        "MUT-SBRACE",
        "MUT-DPAREN",
        "MUT-NTRUE",
        "MUT-FORALL-NTRUE",
        "MUT-PI-PAREN",
        "MUT-PI-BRACE",
        "MUT-PI-SBRACE",
        "MUT-PI-NTRUE",
        "MUT-PI-EMPTY",
        "MUT-FORALL-PI",
        "MUT-ROOTF",
        "MUT-TIF",
        "MUT-HYP-LET",
        "MUT-HYP-AND",
        "MUT-HYP-IFF",
        "MUT-AND-IMP",
        "MUT-HYP-FA-TRUE",
        "MUT-HYP-FA-NAT",
        "MUT-HYP-UNIT",
        "MUT-DUP2",
        "MUT-DEC-NE-HYP2",
        "MUT-QUANT-SHADOW",
        "MUT-FUN-SHADOW",
        "MUT-TY-EX",
        "MUT-SUB-TY",
        "MUT-P-IMP-P-HYP",
    ):
        assert mut_parsed[hyp_mid]["has_negation_type"] is False
        assert mut_parsed[hyp_mid]["has_false_hypothesis"] is True, f"{hyp_mid} must flag false hyp"


@pytest.mark.tier1
@pytest.mark.always
def test_t1_f15_03_tests_preserve_strict_repository_boundary(
    repo_root: Path, tmp_sandbox_repo: Path, valid_base_structural_doc: dict[str, Any]
) -> None:
    watched_files = [
        repo_root / "STATE.json",
        repo_root / "scripts" / "verify_gate.py",
        repo_root / "schemas" / "corpus_and_provenance.schema.json",
        repo_root / "data" / "provenance.lock.json",
    ]
    before = {p: (p.stat().st_mtime_ns, p.stat().st_size) for p in watched_files if p.is_file()}

    assert tmp_sandbox_repo != repo_root
    assert not tmp_sandbox_repo.is_relative_to(repo_root)
    assert len(valid_base_structural_doc["paragraphs"]) == 2865
    assert find_forbidden_tokens("def ok : Nat := 1") == []
    assert check_trinity_modalism_mutant() is True

    after = {p: (p.stat().st_mtime_ns, p.stat().st_size) for p in watched_files if p.is_file()}
    assert before == after


@pytest.mark.tier1
@pytest.mark.always
def test_t1_f15_04_phase_gating_hook_switches_modes_cleanly(
    repo_root: Path, tmp_path: Path
) -> None:
    assert compute_verified_phase({}) == -1
    assert compute_verified_phase(
        {
            "phases": {
                "phase_0_corpus_and_provenance": {"status": "verified"},
                "phase_1_structural_graph_and_registers": {"status": "pending"},
                "phase_2_vertical_calibration_pilots": {"status": "verified"},
            }
        }
    ) == 0

    probe_repo = tmp_path / "hook_repo"
    probe_tests = probe_repo / "tests"
    probe_tests.mkdir(parents=True)
    shutil.copy2(repo_root / "tests" / "conftest.py", probe_tests / "conftest.py")
    shutil.copy2(repo_root / "tests" / "pytest.ini", probe_tests / "pytest.ini")
    (probe_repo / "STATE.json").write_text(
        json.dumps(
            {
                "phases": {
                    "phase_0_corpus_and_provenance": {"status": "verified"},
                    "phase_1_structural_graph_and_registers": {"status": "pending"},
                }
            }
        ),
        encoding="utf-8",
    )
    (probe_tests / "test_hook_probe.py").write_text(
        "\n".join(
            [
                "import pytest",
                "@pytest.mark.always",
                "def test_always(): assert True",
                "@pytest.mark.phase(2)",
                "def test_phase2(): assert True",
                "@pytest.mark.serialized_build",
                "def test_build(): assert True",
            ]
        ),
        encoding="utf-8",
    )

    clean_env = dict(os.environ)
    clean_env.pop("CCC_TARGET_PHASE", None)
    clean_env.pop("CCC_RUN_SERIALIZED_BUILD", None)
    clean_env["PYTHONDONTWRITEBYTECODE"] = "1"

    res_p0 = _run_cmd(
        [sys.executable, "-m", "pytest", "-p", "no:cacheprovider", "-q", str(probe_tests)],
        cwd=probe_repo,
        env=clean_env,
    )
    assert res_p0.returncode == 0
    assert "1 passed, 2 skipped" in res_p0.stdout

    res_p4 = _run_cmd(
        [
            sys.executable,
            "-m",
            "pytest",
            "-p",
            "no:cacheprovider",
            "-q",
            str(probe_tests),
            "--target-phase",
            "4",
            "--run-build",
        ],
        cwd=probe_repo,
        env=clean_env,
    )
    assert res_p4.returncode == 0
    assert "3 passed" in res_p4.stdout


@pytest.mark.tier1
@pytest.mark.always
def test_t1_f15_05_z3_models_solve_deterministically_offline() -> None:
    tr_sat, tr_info = check_trinity_canonical_model()
    assert tr_sat is True
    assert tr_info["ousia_count"] == 1 and tr_info["hypostasis_count"] == 3
    assert tr_info["distinct_persons"] is True and tr_info["same_ousia"] is True
    assert check_trinity_modalism_mutant() is True
    assert check_trinity_tritheism_mutant() is True
    assert check_trinity_one_element_collapse() is True

    ana_sat, ana_unsat = check_analogical_predication_model()
    assert ana_sat is True and ana_unsat is True

    sac_sat, sac_info = check_sacramental_canonical_model()
    assert sac_sat is True and sac_info["distinct_states"] is True
    assert sac_info["s1"]["valid"] is True
    assert sac_info["s1"]["licit"] is False
    assert sac_info["s1"]["fruitful"] is False
    assert sac_info["s2"]["fruitful"] is True
    assert check_sacramental_donatism_mutant() is True

    mor_sat, mor_info = check_moral_act_canonical_model()
    assert mor_sat is True and mor_info["distinct_licitness"] is True
    assert check_moral_proportionalism_mutant() is True

    glob_sat, glob_muts = check_global_cross_pillar_model()
    assert glob_sat is True and glob_muts is True


@pytest.mark.tier1
@pytest.mark.always
def test_t1_f15_06_verify_gate_hygiene_only_green_with_tests(repo_root: Path) -> None:
    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--hygiene-only"], cwd=repo_root)
    assert res.returncode == 0, res.stdout + res.stderr
    assert "[GATE PASSED — HYGIENE-ONLY]" in res.stdout


# ---------------------------------------------------------------------------
# F15: Tier 2 Adversarial Parser & Sandbox Security Probes (6 tests)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f15_01_sorry_in_lean_code_fails_hygiene_gate(tmp_sandbox_repo: Path) -> None:
    probe = tmp_sandbox_repo / "FormalCCC" / "Adjudicated" / "ProbeSorry.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("theorem bad : 1 = 1 := by sorry\n", encoding="utf-8")

    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--hygiene-only"], cwd=tmp_sandbox_repo)
    assert res.returncode == 1
    assert "VERIFICATION THEATER VIOLATION: Forbidden `sorry`" in res.stdout


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f15_02_admit_or_axiom_in_lean_code_fails_hygiene_gate(tmp_sandbox_repo: Path) -> None:
    probe = tmp_sandbox_repo / "FormalCCC" / "Adjudicated" / "ProbeTheater.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)

    probe.write_text("theorem bad_admit : False := by admit\n", encoding="utf-8")
    res_admit = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--hygiene-only"], cwd=tmp_sandbox_repo
    )
    assert res_admit.returncode == 1
    assert "VERIFICATION THEATER VIOLATION: Forbidden `admit`" in res_admit.stdout

    probe.write_text("axiom custom_dogma : False\n", encoding="utf-8")
    res_axiom = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--hygiene-only"], cwd=tmp_sandbox_repo
    )
    assert res_axiom.returncode == 1
    assert "VERIFICATION THEATER VIOLATION: Forbidden `axiom`" in res_axiom.stdout


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f15_03_char_literal_double_quote_hazard_caught(all_lean_files: list[Path]) -> None:
    adversarial = "def q : Char := '\"'\ntheorem masked : True := by sorry\n"
    assert find_char_literal_double_quote_hazards(adversarial) == [1]
    assert find_forbidden_tokens(adversarial) == [(2, "sorry")]

    for lf in all_lean_files:
        hazards = find_char_literal_double_quote_hazards(lf.read_text(encoding="utf-8"))
        assert hazards == [], f"Char-literal double-quote hazard in {lf}: lines {hazards}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f15_04_opaque_constant_sorryAx_evasion_caught() -> None:
    sample = "\n".join(
        [
            "opaque HiddenProp : Prop",
            "constant LegacyAx : Prop",
            "theorem sneak : False := sorryAx _",
            'def okStr : String := "opaque constant sorryAx"',
            "def opaque_helper : Nat := 7",
        ]
    )
    findings = find_forbidden_tokens(sample)
    assert findings == [(1, "opaque"), (2, "constant"), (3, "sorryAx")]


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f15_05_nested_block_comment_bva() -> None:
    nested = "\n".join(
        [
            "/- outer",
            "/- inner sorry -/",
            "still_comment admit axiom",
            "-/",
            "theorem leaked : Prop := by sorry",
        ]
    )
    assert find_forbidden_tokens(nested) == [(5, "sorry")]

    inline_comments = "/- c1 -/ def ok := 1 /- c2 -/ admit\n"
    assert find_forbidden_tokens(inline_comments) == [(1, "admit")]


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f15_06_vacuous_true_theorem_detector() -> None:
    sample = "\n".join(
        [
            "theorem fake_r4 : True := trivial",
            "lemma fake_r4_by : True := by trivial",
            "theorem fake_intro : True := True.intro",
            "example : True := by simp",
            "theorem bad_unit : True := ⟨⟩",
            "theorem bad_unit_by : True := by exact ⟨⟩",
            "theorem bad_ctor : True := by constructor",
            "theorem bad_exact_triv : True := by exact trivial",
            "theorem bad_refine : True := by refine True.intro",
            "theorem bad_dot : True := .intro",
            "theorem bad_paren : (True) := trivial",
            "@[simp] theorem bad_attr : True := trivial",
            "theorem bad_binder ⦃x : Nat⦄ : True := trivial",
            "theorem cheat_wit : True := by",
            "  have : 1 ≠ 2 := by decide",
            "  trivial",
            "theorem genuine_distinct : ∃ a b : Nat, a ≠ b := ⟨0, 1, by decide⟩",
            "theorem genuine_eq (x : Nat) : x = x := rfl",
            "theorem with_colon_arg (h : True) : 1 = 1 := rfl",
            "theorem with_true_imp (h : True) : True → 1 = 1 := fun _ => rfl",
            "theorem bad_prop_ascr : (True : Prop) := trivial",
            "theorem bad_sort0_ascr : (True : Sort 0) := trivial",
            "nonrec theorem bad_nonrec : True := trivial",
            "def ok : Nat := 1 theorem bad_nospace : True := trivial",
            "theorem «v:x» : True := trivial",
            "theorem «v:=x» : True := trivial",
            "theorem «evil theorem : Nat» : True := trivial",
            "def ok_adj : Nat := (1)theorem v_adj : True := trivial",
            "def ok_angle : Nat := ⟨1⟩theorem v_angle : True := trivial",
            "def foo'theorem : Nat := 1",
            "def Foo.theorem : Nat := 1",
            "theorem v_guil_true : «True» := trivial",
            "theorem v_root_true : _root_.True := trivial",
            "theorem v_root_guil_prop : («True» : _root_.Prop) := trivial",
            "theorem v_forall_true : ∀ _ : Nat, True := fun _ => trivial",
            "theorem v_let : let _ := 1; True := trivial",
            "theorem v_have : have _ := 1; True := trivial",
            "theorem v_let_p : (let _ := 1; True) := trivial",
            "theorem v_let_nl :\n  let _ := 1\n  True := trivial",
            "theorem v_have_nl :\n  have _ := 1\n  True := trivial",
            "theorem v_let_nested : let a := let b := 1; b; True := trivial",
            "theorem v_let_alias : let P := True; P := trivial",
            "theorem v_match : Nat → True | _ => trivial",
            "theorem v_match_forall : ∀ _ : Nat, True | _ => trivial",
            "def ok_num : Nat := 0theorem v_num_adj : True := trivial",
            "def ok_hex : Nat := 0x1Atheorem v_hex_adj : True := trivial",
            "def ok_proj : Nat := (1, 2).1theorem v_proj_adj : True := trivial",
            "def foo0theorem : Nat := 1",
            "def foo_1theorem : Nat := 2",
            "theorem ok_match_eq : Nat → 1 = 1 | _ => rfl",
            "theorem v_sort_expr : (True : Sort (0 + 0)) := trivial",
            "theorem v_sort_dparen : (True : Sort ((0))) := trivial",
            "theorem v_sort_max : (True : Sort (max 0 0)) := trivial",
            "theorem v_sort_imax : (True : Sort (imax 1 0)) := trivial",
            "theorem v_if_true : (if True then True else False) := trivial",
            # Stage B.9 Reviewer & Challenger vacuous True bypasses
            "theorem v_let_match : let _ := match 0 with | 0 => 1 | _ => 2\n  Nat → True\n  | _ => trivial",
            "theorem v_let_match_ml :\n  let _ := match 0 with\n  | 0 => 1\n  | _ => 2\n  Nat → True\n  | _ => trivial",
            "theorem v_let_fun_match :\n  let _ := fun x : Nat => x\n  Nat → True\n  | _ => trivial",
            "theorem ok_let_match : let _ := match 0 with | 0 => 1 | _ => 2\n  Nat → 1 = 1\n  | _ => rfl",
            "theorem v_match_lit : (match 0 with | _ => True) := trivial",
            "theorem v_dite_true : dite True (fun _ => True) (fun _ => False) := trivial",
            "theorem v_beta_true : (fun (_ : Nat) => True) 0 := trivial",
            "theorem v_let_fn : let f (_ : Nat) := True; f 0 := trivial",
            "theorem v_let_pat : let ⟨p, _⟩ := (⟨True, ()⟩ : Prop × Unit); p := trivial",
            "theorem v_let_shadow : let P := True; (∀ (P : Prop), P = P) → P := fun _ => trivial",
            "theorem v_id_prop : (True : id Prop) := trivial",
            "theorem v_show_prop : (show Prop from True) := trivial",
            "theorem v_if_lt : (if 0 < 1 then True else (1 = 0)) := trivial",
            "def ok_u : Nat := 1_000theorem v_u_adj : True := trivial",
            "def ok_emp : List Nat := ∅theorem v_emp_adj : True := trivial",
            "def foo_1_000theorem : Nat := 1",
            "theorem v_let_cont_le :\n  let _ := 1\n    ≤ 2\n  True := trivial",
            "theorem v_let_cont_and :\n  let _ := true\n    && false\n  True := trivial",
            # Stage B.10 positive control & Challenger vacuous True bypasses
            "theorem ok_nl_shadow_eq :\n  let a := 0\n  let a := 1\n  0 ≠ a := by decide",
            "theorem v_nl_shadow :\n  let P := 1 = 0\n  let P := True\n  P := trivial",
            "theorem v_let_rbi_same :\n  let _ := match 0 with\n    | 0 => 1\n    | _ => 2\n    Nat → True\n  | _ => trivial",
            "theorem v_cond : cond true True False := trivial",
            "theorem v_cond_beq : cond (0 == 0) True False := trivial",
            "theorem v_bool_not_eq : (if !false then True else False) := trivial",
            "theorem v_beta_multi : (fun (_ _ : Nat) => True) 0 1 := trivial",
            "theorem v_lam_multi : (λ (_ _ : Nat) ↦ True) 0 1 := trivial",
            "theorem v_paren_id : (id) True := trivial",
            "theorem v_paren_ite : (ite) True True False := trivial",
            # Stage B.11 positive control & Reviewer/Challenger vacuous True bypasses
            "theorem ok_fun_shadow :\n  let x := 0\n  (fun (x : Nat) => 0 ≠ x) 1 := by decide",
            "theorem v_fun_shadow :\n  let x := 0\n  (fun (x : Nat) => True) 1 := trivial",
            "theorem v_ty_ex :\n  let T := True\n  ∃ _x : T, True := ⟨trivial, trivial⟩",
            "theorem v_beta_self (x : Nat) : (fun x : Nat => True) x := trivial",
            "theorem v_let_self_if (P : Prop) :\n  let P := if True then True else P\n  P := trivial",
            "theorem v_cont_shadow_if :\n  let P := True\n  let P := if false then False\n    else\n    P\n  P := trivial",
            "theorem v_if_match :\n  if match 0 with | 0 => true | _ => false then Nat → True else Nat → True\n  | _ => trivial",
            "theorem v_if_match_then :\n  if true then (match 0 with | 0 => Nat → True | _ => Nat → True) else Nat → True\n  | _ => trivial",
            "theorem v_let_pipe :\n  let f : Nat → Prop\n  | 0 => True\n  | _ => True\n  f 0 := trivial",
            "theorem v_len_if : (if ([] : List Nat).length = 0 then True else False) := trivial",
            "theorem v_fconst : Function.const Nat True 0 := trivial",
            "theorem v_pprod_proj : (⟨True, ()⟩ : PProd Prop Unit).1 := trivial",
        ]
    )
    vacuous = find_vacuous_true_theorems(sample)
    lines = sample.splitlines()
    expected_names = [
        "fake_r4",
        "fake_r4_by",
        "fake_intro",
        "<example>",
        "bad_unit",
        "bad_unit_by",
        "bad_ctor",
        "bad_exact_triv",
        "bad_refine",
        "bad_dot",
        "bad_paren",
        "bad_attr",
        "bad_binder",
        "cheat_wit",
        "bad_prop_ascr",
        "bad_sort0_ascr",
        "bad_nonrec",
        "bad_nospace",
        "«v:x»",
        "«v:=x»",
        "«evil theorem : Nat»",
        "v_adj",
        "v_angle",
        "v_guil_true",
        "v_root_true",
        "v_root_guil_prop",
        "v_forall_true",
        "v_let",
        "v_have",
        "v_let_p",
        "v_let_nl",
        "v_have_nl",
        "v_let_nested",
        "v_let_alias",
        "v_match",
        "v_match_forall",
        "v_num_adj",
        "v_hex_adj",
        "v_proj_adj",
        "v_sort_expr",
        "v_sort_dparen",
        "v_sort_max",
        "v_sort_imax",
        "v_if_true",
        "v_let_match",
        "v_let_match_ml",
        "v_let_fun_match",
        "v_match_lit",
        "v_dite_true",
        "v_beta_true",
        "v_let_fn",
        "v_let_pat",
        "v_let_shadow",
        "v_id_prop",
        "v_show_prop",
        "v_if_lt",
        "v_u_adj",
        "v_emp_adj",
        "v_let_cont_le",
        "v_let_cont_and",
        "v_nl_shadow",
        "v_let_rbi_same",
        "v_cond",
        "v_cond_beq",
        "v_bool_not_eq",
        "v_beta_multi",
        "v_lam_multi",
        "v_paren_id",
        "v_paren_ite",
        "v_fun_shadow",
        "v_ty_ex",
        "v_beta_self",
        "v_let_self_if",
        "v_cont_shadow_if",
        "v_if_match",
        "v_if_match_then",
        "v_let_pipe",
        "v_len_if",
        "v_fconst",
        "v_pprod_proj",
    ]
    assert [name for _, name in vacuous] == expected_names
    for ln, name in vacuous:
        if name == "<example>":
            assert "example : True" in lines[ln - 1]
        else:
            assert name in lines[ln - 1]

    cheat_src = (
        "/-! @non_trivial_witness id=W_CHEAT -/\n"
        "theorem cheat_wit : True := by\n"
        "  have : 1 ≠ 2 := by decide\n"
        "  trivial\n"
    )
    cheat_tags = parse_non_trivial_witness_tags(cheat_src)
    assert len(cheat_tags) == 1
    assert cheat_tags[0]["declaration_name"] == "cheat_wit"
    assert cheat_tags[0]["has_distinctness"] is False
    assert cheat_tags[0]["is_vacuous_true"] is True

    match_cheat_src = (
        "/-! @non_trivial_witness id=W_MATCH_NL -/\n"
        "theorem w_match_nl : Nat → 1 = 1\n"
        "  | _ => by\n"
        "    have : 1 ≠ 2 := by decide\n"
        "    exact rfl\n"
    )
    match_tags = parse_non_trivial_witness_tags(match_cheat_src)
    assert len(match_tags) == 1
    assert match_tags[0]["declaration_name"] == "w_match_nl"
    assert match_tags[0]["has_distinctness"] is False
    assert match_tags[0]["is_vacuous_true"] is False
