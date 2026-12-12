"""Tier 5 White-Box Adversarial Hardening Suite (T5-ADV-01..T5-ADV-06, Phase 4)."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from helpers.lean_inspector import (
    _is_uninhabited_type,
    _is_vacuous_true_prop,
    _normalize_ret_prop,
    _peel_forall_and_implications,
    extract_imports,
    find_char_literal_double_quote_hazards,
    find_forbidden_tokens,
    find_vacuous_true_theorems,
    parse_implicit_premise_tags,
    parse_mutant_tags,
    parse_non_trivial_witness_tags,
)

ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)


def _lean_files_under(subdir: Path) -> list[Path]:
    if not subdir.is_dir():
        return []
    return sorted(subdir.rglob("*.lean"), key=lambda p: p.as_posix())


def _module_name(repo_root: Path, lf: Path) -> str:
    return ".".join(lf.relative_to(repo_root).with_suffix("").parts)


@pytest.mark.tier5
@pytest.mark.phase(4)
@pytest.mark.serialized_build
def test_t5_adv_01_live_print_axioms_clean(repo_root: Path, tmp_path: Path) -> None:
    """T5-ADV-01: Inspect Lean kernel axioms across GlobalCoherence and Adjudicated/Models/Mutants via /tmp probe."""
    gc_file = repo_root / "FormalCCC" / "GlobalCoherence.lean"
    assert gc_file.is_file(), f"Missing {gc_file}"

    imports: list[str] = ["Lean", "FormalCCC.GlobalCoherence"]
    for sub in ("Adjudicated", "Models", "Mutants", "ImplicitPremises"):
        for lf in _lean_files_under(repo_root / "FormalCCC" / sub):
            mod = _module_name(repo_root, lf)
            if mod not in imports:
                imports.append(mod)

    probe_lines = [f"import {mod}" for mod in imports]
    probe_lines.extend(
        [
            "",
            "open Lean in",
            "#eval show MetaM Unit from do",
            "  let env ← getEnv",
            "  let mods := env.header.moduleNames",
            "  for (name, cinfo) in env.constants do",
            "    if let some modIdx := env.getModuleIdxFor? name then",
            "      let modName := mods[modIdx]!",
            "      if modName == `FormalCCC || (`FormalCCC).isPrefixOf modName then",
            "        match cinfo with",
            '        | .axiomInfo _ => IO.println s!"CONST|{modName}|{name}|AXIOM|[]"',
            '        | .opaqueInfo _ => IO.println s!"CONST|{modName}|{name}|OPAQUE|[]"',
            "        | .thmInfo _ =>",
            "          let axs ← collectAxioms name",
            '          let axStr := String.intercalate "," (axs.toList.map toString)',
            '          IO.println s!"CONST|{modName}|{name}|THM|{axStr}"',
            "        | .defnInfo _ =>",
            "          let axs ← collectAxioms name",
            '          let axStr := String.intercalate "," (axs.toList.map toString)',
            '          IO.println s!"CONST|{modName}|{name}|DEF|{axStr}"',
            "        | _ => pure ()",
        ]
    )

    probe_file = tmp_path / "axiom_probe.lean"
    probe_file.write_text("\n".join(probe_lines) + "\n", encoding="utf-8")

    res = subprocess.run(
        ["lake", "env", "lean", str(probe_file)],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, f"Lean axiom probe failed:\n{res.stdout}\n{res.stderr}"

    checked_global = 0
    checked_adj = 0
    custom_axioms: list[str] = []
    opaques: list[str] = []
    bad_axiom_deps: list[tuple[str, str, list[str]]] = []

    for line in res.stdout.splitlines():
        if not line.startswith("CONST|"):
            continue
        _, mod_name, const_name, kind, ax_csv = line.split("|", 4)
        if kind == "AXIOM":
            custom_axioms.append(f"{mod_name}:{const_name}")
        elif kind == "OPAQUE":
            opaques.append(f"{mod_name}:{const_name}")
        elif kind in ("THM", "DEF"):
            if mod_name == "FormalCCC.GlobalCoherence":
                checked_global += 1
            elif mod_name.startswith("FormalCCC.Adjudicated"):
                checked_adj += 1
            used = [a.strip() for a in ax_csv.split(",") if a.strip()]
            disallowed = [a for a in used if a not in ALLOWED_LEAN_AXIOMS]
            if disallowed:
                bad_axiom_deps.append((mod_name, const_name, disallowed))

    assert not custom_axioms, f"Custom Lean axioms declared in FormalCCC: {custom_axioms[:10]}"
    assert not opaques, f"Opaque declarations found in FormalCCC: {opaques[:10]}"
    assert not bad_axiom_deps, (
        f"Disallowed axioms (e.g. sorryAx/ofReduceBool/custom) in FormalCCC: {bad_axiom_deps[:10]}"
    )
    assert checked_global >= 1, "Zero constants inspected in FormalCCC.GlobalCoherence"
    assert checked_adj >= 1, "Zero constants inspected in FormalCCC.Adjudicated.*"


@pytest.mark.tier5
@pytest.mark.phase(4)
def test_t5_adv_02_ast_models_all_non_trivial_distinctness(repo_root: Path) -> None:
    """T5-ADV-02: Every FormalCCC/Models/**/*.lean exports >= 1 non-vacuous @non_trivial_witness with ≠ or card > 1."""
    model_files = _lean_files_under(repo_root / "FormalCCC" / "Models")
    assert model_files, "No .lean files found under FormalCCC/Models/"

    total_witnesses = 0
    for mf in model_files:
        rel = mf.relative_to(repo_root).as_posix()
        src = mf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {rel}"
        assert find_vacuous_true_theorems(src) == [], f"Vacuous True theorem in {rel}"
        tags = parse_non_trivial_witness_tags(src)
        assert tags, f"Model file {rel} must export >= 1 @non_trivial_witness theorem"
        for w in tags:
            total_witnesses += 1
            assert w["declaration_name"], f"Witness without declaration in {rel}:{w['line']}"
            assert not w["has_false_hypothesis"], (
                f"Witness {w['declaration_name']} in {rel}:{w['line']} assumes an uninhabited hypothesis: "
                f"{w.get('header_sig')!r}"
            )
            assert not w["is_vacuous_true"], f"Vacuous True witness in {rel}:{w['line']}"
            assert w["has_distinctness"], (
                f"Witness {w['declaration_name']} in {rel}:{w['line']} lacks ≠ / cardinality > 1 proof"
            )
            assert w["ret_type"] is not None, (
                f"Witness {w['declaration_name']} in {rel}:{w['line']} lacks explicit return type"
            )
            ret_type_text = _normalize_ret_prop(w["ret_type"])
            assert not _is_vacuous_true_prop(ret_type_text), (
                f"Witness {w['declaration_name']} return type in {rel} is vacuously true: {ret_type_text!r}"
            )
            assert not _is_uninhabited_type(ret_type_text), (
                f"Witness {w['declaration_name']} return type in {rel} is uninhabited: {ret_type_text!r}"
            )

    assert total_witnesses >= 3


@pytest.mark.tier5
@pytest.mark.phase(4)
def test_t5_adv_03_ast_mutants_all_non_vacuous_negations(repo_root: Path) -> None:
    """T5-ADV-03: Every FormalCCC/Mutants/**/*.lean @mutant proves ¬ Mutant (no vacuous True or False -> shortcuts)."""
    mutant_files = _lean_files_under(repo_root / "FormalCCC" / "Mutants")
    assert mutant_files, "No .lean files found under FormalCCC/Mutants/"

    total_mutants = 0
    for muf in mutant_files:
        rel = muf.relative_to(repo_root).as_posix()
        src = muf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {rel}"
        assert find_vacuous_true_theorems(src) == [], f"Vacuous True theorem in {rel}"
        tags = parse_mutant_tags(src)
        assert tags, f"Mutant file {rel} must export >= 1 @mutant refutation theorem"

        for m in tags:
            total_mutants += 1
            assert m["id"].startswith("MUT-"), f"Invalid mutant ID in {rel}: {m}"
            assert m["theorem_name"], f"Mutant {m['id']} lacks nearby theorem in {rel}"
            assert m["has_refutes_prefix"], f"Mutant {m['id']} must be named `refutes_...` in {rel}"
            assert not m["has_false_hypothesis"], (
                f"Mutant {m['id']} header in {rel}:{m['line']} assumes an uninhabited hypothesis: "
                f"{m['header_sig']!r}"
            )
            assert m["has_negation_type"], f"Mutant {m['id']} lacks negation type in {rel}"
            assert not m["is_vacuous_true"], f"Mutant {m['id']} is vacuous True in {rel}"
            assert m["ret_type"] is not None, f"Mutant {m['id']} lacks return type in {rel}"

            ret_type_text = _normalize_ret_prop(m["ret_type"])
            assert not _is_vacuous_true_prop(ret_type_text), (
                f"Mutant {m['id']} return type in {rel} is vacuously true: {ret_type_text!r}"
            )
            assert not _is_uninhabited_type(ret_type_text), (
                f"Mutant {m['id']} return type in {rel} is uninhabited: {ret_type_text!r}"
            )
            saw_uninhab, saw_imp, peeled_conclusion = _peel_forall_and_implications(ret_type_text)
            assert not saw_uninhab, (
                f"Mutant {m['id']} in {rel} assumes uninhabited premise: {ret_type_text!r}"
            )
            assert not _is_vacuous_true_prop(peeled_conclusion), (
                f"Mutant {m['id']} conclusion in {rel} is vacuously true: {peeled_conclusion!r}"
            )
            if not (saw_imp and peeled_conclusion == "False"):
                assert not _is_uninhabited_type(peeled_conclusion), (
                    f"Mutant {m['id']} conclusion in {rel} is uninhabited: {peeled_conclusion!r}"
                )
            assert not re.search(
                r"(?:(?:«_root_»|_root_)\s*\.\s*)?(?:¬|«Not»|Not(?![A-Za-z0-9_']))"
                r"[\s(]*(?:(?:«_root_»|_root_)\s*\.\s*)?(?:«(?:False|True|Empty|PEmpty)»|"
                r"(?:False|True|Empty|PEmpty)(?![A-Za-z0-9_']))[\s)]*$",
                ret_type_text,
            ), (
                f"Mutant {m['id']} return type in {rel} is a vacuous negation: {ret_type_text!r}"
            )

    assert total_mutants >= 3


@pytest.mark.tier5
@pytest.mark.phase(4)
def test_t5_adv_04_implicit_premises_cross_verified(repo_root: Path) -> None:
    """T5-ADV-04: FormalCCC/ImplicitPremises/ IP-... IDs reconcile with Adjudicated/GlobalCoherence and AUDIT_REPORT.md."""
    ip_files = _lean_files_under(repo_root / "FormalCCC" / "ImplicitPremises")
    assert ip_files, "No .lean files found under FormalCCC/ImplicitPremises/"

    ip_modules_by_id: dict[str, str] = {}
    for ipf in ip_files:
        src = ipf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == []
        mod = _module_name(repo_root, ipf)
        for tag in parse_implicit_premise_tags(src):
            ip_id = tag["id"]
            assert re.match(r"^IP-[A-Za-z0-9_-]+$", ip_id), f"Malformed IP ID {ip_id!r} in {ipf}"
            assert ip_id not in ip_modules_by_id, f"Duplicate implicit premise ID {ip_id}"
            ip_modules_by_id[ip_id] = mod

    assert ip_modules_by_id, "Zero @implicit_premise tags declared under FormalCCC/ImplicitPremises/"

    consumer_files = [
        *_lean_files_under(repo_root / "FormalCCC" / "Adjudicated"),
        repo_root / "FormalCCC" / "GlobalCoherence.lean",
    ]
    all_formal_imports: dict[str, list[str]] = {}
    for lf in [repo_root / "FormalCCC.lean", *_lean_files_under(repo_root / "FormalCCC")]:
        if lf.is_file():
            all_formal_imports[_module_name(repo_root, lf)] = extract_imports(
                lf.read_text(encoding="utf-8")
            )

    def _expand_imports(direct: list[str]) -> set[str]:
        seen: set[str] = set()
        stack = list(direct)
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            for nxt in all_formal_imports.get(m, ()):
                if nxt not in seen:
                    stack.append(nxt)
        return seen

    consumer_texts: list[tuple[str, set[str]]] = []
    for cf in consumer_files:
        if cf.is_file():
            text = cf.read_text(encoding="utf-8")
            consumer_texts.append((text, _expand_imports(extract_imports(text))))

    audit_text = (repo_root / "AUDIT_REPORT.md").read_text(encoding="utf-8")

    for ip_id, ip_mod in ip_modules_by_id.items():
        used_in_lean = any(
            ip_id in text or ip_mod in imps for text, imps in consumer_texts
        )
        assert used_in_lean, (
            f"Implicit premise {ip_id} ({ip_mod}) is never referenced or imported in Adjudicated/ or GlobalCoherence.lean"
        )
        assert ip_id in audit_text, f"Implicit premise {ip_id} missing from AUDIT_REPORT.md"


@pytest.mark.tier5
@pytest.mark.phase(4)
def test_t5_adv_05_full_tree_char_literal_and_identifier_audit(
    all_lean_files: list[Path],
    repo_root: Path,
) -> None:
    """T5-ADV-05: Zero '\"' char-literal traps, zero forbidden tokens, and zero vacuous True across 100% of Lean files."""
    assert len(all_lean_files) >= 2
    for lf in all_lean_files:
        rel = lf.relative_to(repo_root).as_posix()
        src = lf.read_text(encoding="utf-8")
        assert find_char_literal_double_quote_hazards(src) == [], (
            f"Double-quote char-literal hazard in {rel}"
        )
        assert find_forbidden_tokens(src) == [], f"Forbidden token/identifier in {rel}"
        assert find_vacuous_true_theorems(src) == [], f"Vacuous True theorem in {rel}"


@pytest.mark.tier5
@pytest.mark.phase(4)
def test_t5_adv_06_lakefile_coverage_and_no_orphaned_modules(
    all_lean_files: list[Path],
    repo_root: Path,
) -> None:
    """T5-ADV-06: lakefile/FormalCCC.lean covers all FormalCCC modules with 100% .olean parity (zero orphans)."""
    lakefile = repo_root / "lakefile.lean"
    assert lakefile.is_file(), "Expected lakefile.lean at repo root"
    lake_src = lakefile.read_text(encoding="utf-8")
    assert "lean_lib FormalCCC" in lake_src
    assert ".submodules `FormalCCC" in lake_src or "FormalCCC.lean" in lake_src

    required_dirs = (
        "Kernel",
        "Structure",
        "BlindA",
        "BlindB",
        "Adjudicated",
        "ImplicitPremises",
        "Models",
        "Mutants",
    )
    for d in required_dirs:
        assert _lean_files_under(repo_root / "FormalCCC" / d), f"Empty/missing FormalCCC/{d}/"
    assert (repo_root / "FormalCCC" / "GlobalCoherence.lean").is_file()
    assert (repo_root / "FormalCCC.lean").is_file()

    # Every FormalCCC.* import across all Lean files must resolve to a real file, and every .lean file must have an .olean
    olean_root = repo_root / ".lake" / "build" / "lib" / "lean"
    missing_imports: list[tuple[str, str]] = []
    missing_oleans: list[str] = []

    for lf in all_lean_files:
        rel_no_ext = lf.relative_to(repo_root).with_suffix("")
        src = lf.read_text(encoding="utf-8")
        for imp in extract_imports(src):
            if imp == "FormalCCC" or imp.startswith("FormalCCC."):
                target = repo_root / Path(*imp.split(".")).with_suffix(".lean")
                if not target.is_file():
                    missing_imports.append((lf.relative_to(repo_root).as_posix(), imp))

        olean_path = olean_root / rel_no_ext.with_suffix(".olean")
        if not olean_path.is_file():
            missing_oleans.append(lf.relative_to(repo_root).as_posix())

    assert not missing_imports, f"Broken FormalCCC imports found: {missing_imports}"
    assert not missing_oleans, (
        f"Orphaned .lean module(s) lacking compiled .olean under .lake/build/: {missing_oleans}"
    )
