"""Phase 2 verification tests: F7 (Shared Core Kernel) and F8 (3 Vertical Calibration Pilots)."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import z3

from conftest import VALID_REGISTERS
from helpers.lean_inspector import (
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
from helpers.z3_models import (
    check_analogical_predication_model,
    check_moral_act_canonical_model,
    check_moral_proportionalism_mutant,
    check_sacramental_canonical_model,
    check_sacramental_donatism_mutant,
    check_trinity_canonical_model,
    check_trinity_modalism_mutant,
    check_trinity_one_element_collapse,
    check_trinity_tritheism_mutant,
)


def _lean_files_under(subdir: Path) -> list[Path]:
    if not subdir.is_dir():
        return []
    return sorted(subdir.rglob("*.lean"), key=lambda p: p.as_posix())


def _write_minimal_phase0_phase1_sandbox(sandbox: Path) -> None:
    """Populate minimal Phase 0 and Phase 1 artifacts in tmp_sandbox_repo without lakefile.*."""
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        (sandbox / doc).write_text(f"# {doc}\nPlaceholder spec.\n", encoding="utf-8")

    data_dir = sandbox / "data"
    (data_dir / "normalized").mkdir(parents=True, exist_ok=True)
    (data_dir / "graph").mkdir(parents=True, exist_ok=True)

    (data_dir / "provenance.lock.json").write_text(
        json.dumps({"schema_version": "1.0.0", "sources": []}), encoding="utf-8"
    )
    (data_dir / "normalized" / "paragraphs.jsonl").write_text(
        json.dumps({"ccc_id": 1}) + "\n", encoding="utf-8"
    )

    nodes = [
        {
            "ccc_id": cid,
            "pillar": 1 if cid <= 1065 else (2 if cid <= 1690 else (3 if cid <= 2557 else 4)),
            "primary_register": "R1_ONTOLOGY",
            "margin_cross_refs": [],
        }
        for cid in range(1, 2866)
    ]
    (data_dir / "graph" / "structural_index.json").write_text(
        json.dumps({"schema_version": "1.0.0", "paragraph_count": 2865, "paragraphs": nodes}),
        encoding="utf-8",
    )


def _run_gate(sandbox: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(sandbox / "scripts" / "verify_gate.py"), *args],
        cwd=sandbox,
        capture_output=True,
        text=True,
        check=False,
    )


def _combined_stripped_kernel(repo_root: Path) -> str:
    kernel_files = _lean_files_under(repo_root / "FormalCCC" / "Kernel")
    assert kernel_files, "Expected >= 1 .lean module under FormalCCC/Kernel/"
    chunks = [
        strip_lean_comments_and_strings_safe(kf.read_text(encoding="utf-8"))
        for kf in kernel_files
    ]
    return "\n".join(chunks)


# =============================================================================
# F7: Shared Core Kernel (FormalCCC/Kernel/) — Tier 1 (5 tests)
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f07_01_kernel_exists_and_clean(repo_root: Path) -> None:
    """T1-F07-01: FormalCCC/Kernel/ contains .lean modules with zero forbidden tokens."""
    kernel_dir = repo_root / "FormalCCC" / "Kernel"
    assert kernel_dir.is_dir(), "Missing FormalCCC/Kernel directory"
    kernel_files = _lean_files_under(kernel_dir)
    assert len(kernel_files) >= 1, "No .lean files found under FormalCCC/Kernel/"

    substantive_decl_re = re.compile(r"\b(structure|class|inductive|def|theorem|lemma)\b")
    has_substantive_decl = False
    for kf in kernel_files:
        src = kf.read_text(encoding="utf-8")
        findings = find_forbidden_tokens(src)
        assert findings == [], f"Forbidden token(s) in {kf.relative_to(repo_root)}: {findings}"
        stripped = strip_lean_comments_and_strings_safe(src)
        if substantive_decl_re.search(stripped):
            has_substantive_decl = True

    assert has_substantive_decl, "FormalCCC/Kernel/ contains no substantive Lean declarations"


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f07_02_kernel_ousia_vs_hypostasis(repo_root: Path) -> None:
    """T1-F07-02: FormalCCC/Kernel/ declares Essence (Ousia) vs. Person (Hypostasis) types."""
    stripped = _combined_stripped_kernel(repo_root)
    assert re.search(r"\b[A-Za-z0-9_]*(?:Ousia|Essence)[A-Za-z0-9_]*\b", stripped, re.IGNORECASE), (
        "Kernel lacks Essence/Ousia type declaration (CCC 253-255)"
    )
    assert re.search(
        r"\b[A-Za-z0-9_]*(?:Hypostas|Person|Subsistent)[A-Za-z0-9_]*\b",
        stripped,
        re.IGNORECASE,
    ), "Kernel lacks Person/Hypostasis type declaration (CCC 253-255)"
    assert re.search(r"\b(structure|class|inductive)\b", stripped), (
        "Expected structured/inductive carrier separation in Kernel"
    )


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f07_03_kernel_analogical_predication(repo_root: Path) -> None:
    """T1-F07-03: FormalCCC/Kernel/ declares Analogical Predication interface separating domains."""
    stripped = _combined_stripped_kernel(repo_root)
    assert re.search(r"\b[A-Za-z0-9_]*Analog[A-Za-z0-9_]*\b", stripped, re.IGNORECASE), (
        "Kernel lacks Analogical Predication interface/typeclass (CCC 41-43 / Lateran IV)"
    )
    has_domain_sep = bool(
        re.search(
            r"\b[A-Za-z0-9_]*(?:Creator|Divine|God|Creature|Finite|Created)[A-Za-z0-9_]*\b",
            stripped,
            re.IGNORECASE,
        )
    )
    assert has_domain_sep, "Analogical predication lacks Creator/Creature domain separation markers"


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f07_04_kernel_sacramental_state_machine(repo_root: Path) -> None:
    """T1-F07-04: FormalCCC/Kernel/ declares Sacramental State Transition abstractions."""
    stripped = _combined_stripped_kernel(repo_root)
    required_concepts = [
        ("matter", r"\b[A-Za-z0-9_]*matter[A-Za-z0-9_]*\b"),
        ("form", r"\b[A-Za-z0-9_]*form[A-Za-z0-9_]*\b"),
        ("minister", r"\b[A-Za-z0-9_]*minister[A-Za-z0-9_]*\b"),
        ("intention", r"\b[A-Za-z0-9_]*intent[A-Za-z0-9_]*\b"),
        ("recipient/disposition", r"\b[A-Za-z0-9_]*(?:recipient|dispos)[A-Za-z0-9_]*\b"),
        ("valid", r"\b[A-Za-z0-9_]*valid[A-Za-z0-9_]*\b"),
        ("licit", r"\b[A-Za-z0-9_]*licit[A-Za-z0-9_]*\b"),
        ("fruitful", r"\b[A-Za-z0-9_]*fruitful[A-Za-z0-9_]*\b"),
    ]
    missing = [
        label
        for label, pat in required_concepts
        if not re.search(pat, stripped, re.IGNORECASE)
    ]
    assert not missing, f"Kernel sacramental abstraction missing fields/concepts: {missing}"


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f07_05_kernel_moral_act_triad(repo_root: Path) -> None:
    """T1-F07-05: FormalCCC/Kernel/ declares Moral-Act Triad & culpability abstractions."""
    stripped = _combined_stripped_kernel(repo_root)
    required_concepts = [
        ("object", r"\b[A-Za-z0-9_]*object[A-Za-z0-9_]*\b"),
        ("intention", r"\b[A-Za-z0-9_]*intent[A-Za-z0-9_]*\b"),
        ("circumstances", r"\b[A-Za-z0-9_]*circumstanc[A-Za-z0-9_]*\b"),
        ("intrinsic evil", r"\b[A-Za-z0-9_]*intrinsic[A-Za-z0-9_]*\b"),
        ("objective/subjective culpability", r"\b[A-Za-z0-9_]*(?:culpab|imputab|subjective|objective)[A-Za-z0-9_]*\b"),
    ]
    missing = [
        label
        for label, pat in required_concepts
        if not re.search(pat, stripped, re.IGNORECASE)
    ]
    assert not missing, f"Kernel moral-act triad missing fields/concepts: {missing}"


# =============================================================================
# F7: Shared Core Kernel — Tier 2 (5 tests)
# =============================================================================


@pytest.mark.tier2
@pytest.mark.phase(2)
def test_t2_f07_01_kernel_zero_bare_axioms_or_opaque(repo_root: Path) -> None:
    """T2-F07-01: Zero bare axiom, opaque, constant, or sorryAx declarations in Kernel."""
    kernel_files = _lean_files_under(repo_root / "FormalCCC" / "Kernel")
    assert kernel_files, "No .lean files found under FormalCCC/Kernel/"
    for kf in kernel_files:
        src = kf.read_text(encoding="utf-8")
        findings = find_forbidden_tokens(src)
        assert findings == [], f"Forbidden axiom/opaque/sorry in {kf.relative_to(repo_root)}: {findings}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f07_02_z3_ousia_hypostasis_anti_collapse() -> None:
    """T2-F07-02: Z3 proves Ousia/Hypostasis admits 1 Essence + 3 distinct Persons while flat equality collapses."""
    is_sat, info = check_trinity_canonical_model()
    assert is_sat is True, f"Canonical Trinity Z3 model unexpectedly unsat: {info}"
    assert info["ousia_count"] == 1
    assert info["hypostasis_count"] == 3
    assert info["distinct_persons"] is True
    assert info["same_ousia"] is True

    assert check_trinity_modalism_mutant() is True, "Modalism failed to return unsat"
    assert check_trinity_tritheism_mutant() is True, "Tritheism failed to return unsat"
    assert check_trinity_one_element_collapse() is True, "1-element collapse failed to return unsat"

    # Independent proof that naive flat equality (Father == God /\ Son == God /\ Father != Son) collapses
    entity = z3.DeclareSort("NaiveEntity")
    god, father, son = z3.Consts("god father son", entity)
    naive = z3.Solver()
    naive.add(father == god, son == god, father != son)
    assert naive.check() == z3.unsat, "Naive flat equality transitivity trap must be unsat"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f07_03_z3_analogical_univocity_boundary() -> None:
    """T2-F07-03: Z3 separates analogical Good(God) from creaturely finitude and rejects univocal leak."""
    canonical_sat, univocal_unsat = check_analogical_predication_model()
    assert canonical_sat is True, "Analogical predication domain-separated model must be sat"
    assert univocal_unsat is True, "Univocal leak (Good(x) -> Finite(x)) must yield unsat"


@pytest.mark.tier2
@pytest.mark.phase(2)
def test_t2_f07_04_kernel_identifier_and_char_literal_traps(repo_root: Path) -> None:
    """T2-F07-04: Zero identifier collisions with forbidden tokens and zero '\"' char-literal traps in Kernel."""
    kernel_files = _lean_files_under(repo_root / "FormalCCC" / "Kernel")
    assert kernel_files, "No .lean files found under FormalCCC/Kernel/"
    for kf in kernel_files:
        src = kf.read_text(encoding="utf-8")
        char_hazards = find_char_literal_double_quote_hazards(src)
        assert char_hazards == [], (
            f"Char-literal double-quote hazard in {kf.relative_to(repo_root)} at lines {char_hazards}"
        )
        forbidden = find_forbidden_tokens(src)
        assert forbidden == [], (
            f"Forbidden token/identifier collision in {kf.relative_to(repo_root)}: {forbidden}"
        )


@pytest.mark.tier2
@pytest.mark.phase(2)
def test_t2_f07_05_kernel_leaf_isolation_and_compilation(
    repo_root: Path,
    run_serialized_build: bool,
    tmp_path: Path,
) -> None:
    """T2-F07-05: Kernel files do not cross-import BlindA/BlindB/Adjudicated and possess compiled .olean artifacts."""
    kernel_files = _lean_files_under(repo_root / "FormalCCC" / "Kernel")
    assert kernel_files, "No .lean files found under FormalCCC/Kernel/"

    forbidden_import_prefixes = (
        "FormalCCC.BlindA",
        "FormalCCC.BlindB",
        "FormalCCC.Adjudicated",
        "FormalCCC.Models",
        "FormalCCC.Mutants",
        "FormalCCC.GlobalCoherence",
    )
    kernel_modules: list[str] = []
    for kf in kernel_files:
        src = kf.read_text(encoding="utf-8")
        imports = extract_imports(src)
        bad = [imp for imp in imports if imp.startswith(forbidden_import_prefixes)]
        assert not bad, f"Kernel module {kf.relative_to(repo_root)} imports downstream module(s): {bad}"

        rel = kf.relative_to(repo_root).with_suffix("")
        mod_name = ".".join(rel.parts)
        kernel_modules.append(mod_name)
        olean_path = repo_root / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
        assert olean_path.is_file(), (
            f"Missing compiled .olean for Kernel module {mod_name} at {olean_path}"
        )

    if run_serialized_build:
        probe = tmp_path / "kernel_import_probe.lean"
        probe.write_text(
            "\n".join(f"import {m}" for m in kernel_modules) + "\n",
            encoding="utf-8",
        )
        res = subprocess.run(
            ["lake", "env", "lean", str(probe)],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        assert res.returncode == 0, f"lake env lean Kernel probe failed:\n{res.stdout}\n{res.stderr}"


# =============================================================================
# F8: 3 Vertical Calibration Pilots — Tier 1 (6 tests)
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f08_01_three_pilots_across_all_tracks(repo_root: Path) -> None:
    """T1-F08-01: Trinity (232-267), Baptism (1213-1284), Moral Acts (1749-1761) span BlindA/BlindB/Adjudicated/Models/Mutants."""
    formal = repo_root / "FormalCCC"
    required_dirs = ("BlindA", "BlindB", "Adjudicated", "Models", "Mutants")
    dir_tags: dict[str, list[dict[str, Any]]] = {}

    for dname in required_dirs:
        files = _lean_files_under(formal / dname)
        assert files, f"Missing .lean files in FormalCCC/{dname}/"
        tags: list[dict[str, Any]] = []
        for lf in files:
            tags.extend(parse_provenance_tags(lf.read_text(encoding="utf-8")))
        dir_tags[dname] = tags

    pilots = [
        ("Trinity", 232, 267),
        ("Baptism/Sacramental", 1213, 1284),
        ("Moral Acts", 1749, 1761),
    ]
    for track in ("BlindA", "BlindB", "Adjudicated"):
        cids = {t["ccc_id"] for t in dir_tags[track]}
        for label, lo, hi in pilots:
            assert any(lo <= cid <= hi for cid in cids), (
                f"FormalCCC/{track}/ lacks @provenance coverage for pilot {label} ({lo}..{hi})"
            )

    model_tags: list[dict[str, Any]] = []
    for mf in _lean_files_under(formal / "Models"):
        model_tags.extend(parse_non_trivial_witness_tags(mf.read_text(encoding="utf-8")))
    assert len(model_tags) >= 3, f"Expected >= 3 @non_trivial_witness tags in Models/, got {len(model_tags)}"

    mutant_tags: list[dict[str, Any]] = []
    for muf in _lean_files_under(formal / "Mutants"):
        mutant_tags.extend(parse_mutant_tags(muf.read_text(encoding="utf-8")))
    assert len(mutant_tags) >= 3, f"Expected >= 3 @mutant tags in Mutants/, got {len(mutant_tags)}"


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f08_02_epistemic_isolation_blinda_vs_blindb(repo_root: Path) -> None:
    """T1-F08-02: Zero BlindA <-> BlindB/Adjudicated cross-imports or references and zero forbidden tokens."""
    formal = repo_root / "FormalCCC"
    for track in ("BlindA", "BlindB"):
        files = _lean_files_under(formal / track)
        assert files, f"No .lean files in FormalCCC/{track}/"
        for lf in files:
            rel = lf.relative_to(repo_root).as_posix()
            src = lf.read_text(encoding="utf-8")
            iso_violations = find_epistemic_isolation_violations(rel, src)
            assert iso_violations == [], f"Epistemic isolation violation in {rel}: {iso_violations}"
            forbidden = find_forbidden_tokens(src)
            assert forbidden == [], f"Forbidden token in {rel}: {forbidden}"


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f08_03_divergences_jsonl_valid(repo_root: Path) -> None:
    """T1-F08-03: data/graph/divergences.jsonl exists and every line parses as valid divergence/comparison metadata JSON."""
    div_path = repo_root / "data" / "graph" / "divergences.jsonl"
    assert div_path.is_file(), f"Missing dual-blind log {div_path}"
    lines = [ln.strip() for ln in div_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    metadata_keys = {
        "cluster",
        "cluster_id",
        "pilot",
        "ccc_ids",
        "ccc_range",
        "divergence",
        "divergence_id",
        "divergence_type",
        "status",
        "resolution",
        "summary",
        "notes",
        "blind_a",
        "blind_b",
        "aligned",
        "alignment",
    }
    for idx, line in enumerate(lines, start=1):
        obj = json.loads(line)
        assert isinstance(obj, dict) and len(obj) >= 1, (
            f"divergences.jsonl line {idx} must be a non-empty JSON object"
        )
        lowered = {str(k).lower() for k in obj.keys()}
        assert lowered & metadata_keys or any(
            sub in k for k in lowered for sub in ("cluster", "diverg", "blind", "ccc", "status", "pilot")
        ), f"divergences.jsonl line {idx} lacks cluster/divergence metadata keys: {list(obj.keys())}"


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f08_04_implicit_premises_tagged(repo_root: Path) -> None:
    """T1-F08-04: FormalCCC/ImplicitPremises/ declares @implicit_premise id=IP-... with unified metadata."""
    ip_dir = repo_root / "FormalCCC" / "ImplicitPremises"
    ip_files = _lean_files_under(ip_dir)
    assert ip_files, "Expected >= 1 .lean module under FormalCCC/ImplicitPremises/"

    all_tags: list[dict[str, Any]] = []
    for ipf in ip_files:
        src = ipf.read_text(encoding="utf-8")
        forbidden = find_forbidden_tokens(src)
        assert forbidden == [], f"Forbidden token in {ipf.relative_to(repo_root)}: {forbidden}"
        all_tags.extend(parse_implicit_premise_tags(src))

    assert len(all_tags) >= 1, "Expected >= 1 @implicit_premise tag in FormalCCC/ImplicitPremises/"
    for tag in all_tags:
        assert tag["id"].startswith("IP-"), f"Invalid implicit premise ID: {tag}"
        assert tag["tradition"], f"Implicit premise {tag['id']} missing tradition= metadata"
        assert tag["bridges_ccc"], f"Implicit premise {tag['id']} missing bridges_ccc=[...] metadata"
        assert tag["required_by"] or tag["rationale"], (
            f"Implicit premise {tag['id']} missing required_by= / rationale= metadata"
        )


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f08_05_models_non_trivial_witnesses(repo_root: Path) -> None:
    """T1-F08-05: FormalCCC/Models/ exports >= 3 non-vacuous @non_trivial_witness proofs with distinctness."""
    model_files = _lean_files_under(repo_root / "FormalCCC" / "Models")
    assert model_files, "Missing .lean files under FormalCCC/Models/"

    witnesses: list[dict[str, Any]] = []
    combined_stripped_parts: list[str] = []
    for mf in model_files:
        src = mf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {mf.relative_to(repo_root)}"
        assert find_vacuous_true_theorems(src) == [], f"Vacuous True theorem in {mf.relative_to(repo_root)}"
        witnesses.extend(parse_non_trivial_witness_tags(src))
        combined_stripped_parts.append(mf.relative_to(repo_root).as_posix() + "\n" + strip_lean_comments_and_strings_safe(src))

    assert len(witnesses) >= 3, f"Expected >= 3 @non_trivial_witness proofs, found {len(witnesses)}"
    for w in witnesses:
        assert not w["is_vacuous_true"], f"Witness {w} is vacuous True"
        assert w["has_distinctness"], f"Witness {w} lacks explicit ≠ / cardinality > 1 proof"

    combined = "\n".join(combined_stripped_parts).lower()
    assert re.search(r"trinit|ousia|hypostas", combined), "Models/ lacks Trinitarian witness coverage"
    assert re.search(r"sacrament|baptis|ex.?opere", combined), "Models/ lacks Sacramental/Baptism witness coverage"
    assert re.search(r"moral|deontic|act", combined), "Models/ lacks Moral Act witness coverage"


@pytest.mark.tier1
@pytest.mark.phase(2)
def test_t1_f08_06_mutants_positive_refutations(repo_root: Path) -> None:
    """T1-F08-06: FormalCCC/Mutants/ exports >= 3 positive @mutant id=MUT-... refutation theorems."""
    mutant_files = _lean_files_under(repo_root / "FormalCCC" / "Mutants")
    assert mutant_files, "Missing .lean files under FormalCCC/Mutants/"

    mutants: list[dict[str, Any]] = []
    combined_parts: list[str] = []
    for mf in mutant_files:
        src = mf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {mf.relative_to(repo_root)}"
        assert find_vacuous_true_theorems(src) == [], f"Vacuous True theorem in {mf.relative_to(repo_root)}"
        mutants.extend(parse_mutant_tags(src))
        combined_parts.append(mf.relative_to(repo_root).as_posix() + "\n" + strip_lean_comments_and_strings_safe(src))

    assert len(mutants) >= 3, f"Expected >= 3 @mutant refutations, found {len(mutants)}"
    for m in mutants:
        assert m["id"].startswith("MUT-"), f"Mutant tag must use id=MUT-...: {m}"
        assert not m["is_vacuous_true"], f"Mutant refutation {m['id']} is vacuous True"
        assert m["has_refutes_prefix"], f"Mutant {m['id']} must use `theorem refutes_...`: {m}"
        assert m["has_negation_type"], f"Mutant {m['id']} must prove negation (¬ ... / -> False): {m}"

    combined = "\n".join(combined_parts).lower()
    assert re.search(r"modalis|tritheis|arian|trinit", combined), "Mutants/ lacks Trinitarian heresy refutation"
    assert re.search(r"donat|operantis|sacrament|baptis", combined), "Mutants/ lacks Sacramental heresy refutation"
    assert re.search(r"proportion|conseq|moral", combined), "Mutants/ lacks Moral heresy refutation"


# =============================================================================
# F8: 3 Vertical Calibration Pilots — Tier 2 (6 tests)
# =============================================================================


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f08_01_bva_phase2_gate_thresholds_sandbox(tmp_sandbox_repo: Path) -> None:
    """T2-F08-01: Sandbox BVA on Phase 2 thresholds (provenance>=10, witness>=3, mutant>=3) without lakefile."""
    _write_minimal_phase0_phase1_sandbox(tmp_sandbox_repo)
    formal = tmp_sandbox_repo / "FormalCCC"
    for sub in ("Adjudicated", "Models", "Mutants"):
        (formal / sub).mkdir(parents=True, exist_ok=True)

    def _write_tags(n_prov: int, n_wit: int, n_mut: int) -> None:
        prov_lines = [
            f"-- @provenance ccc_id={(i % 10) + 1} span=0..10 register=R1_ONTOLOGY"
            for i in range(n_prov)
        ]
        (formal / "Adjudicated" / "Pilot.lean").write_text(
            "\n".join(prov_lines) + "\ndef p : Nat := 1\n", encoding="utf-8"
        )
        wit_lines = [f"-- @non_trivial_witness id=W{i}\ntheorem w{i} : 1 ≠ 2 := by decide" for i in range(n_wit)]
        (formal / "Models" / "Pilot.lean").write_text("\n".join(wit_lines) + "\n", encoding="utf-8")
        mut_lines = [
            f"-- @mutant id=MUT-00{i+1}\ntheorem refutes_m{i} : ¬ False := by intro h; exact h"
            for i in range(n_mut)
        ]
        (formal / "Mutants" / "Pilot.lean").write_text("\n".join(mut_lines) + "\n", encoding="utf-8")

    # 9 provenance tags -> fails threshold
    _write_tags(9, 3, 3)
    res_prov = _run_gate(tmp_sandbox_repo, "--phase", "2")
    assert res_prov.returncode == 1
    assert "Phase 2 expects substantive @provenance tags across pilot clusters (found 9)" in (
        res_prov.stdout + res_prov.stderr
    )

    # 2 witnesses -> fails threshold
    _write_tags(10, 2, 3)
    res_wit = _run_gate(tmp_sandbox_repo, "--phase", "2")
    assert res_wit.returncode == 1
    assert "Phase 2 requires >= 3 @non_trivial_witness models across the 3 cross-register pilots (found 2)" in (
        res_wit.stdout + res_wit.stderr
    )

    # 2 mutants -> fails threshold
    _write_tags(10, 3, 2)
    res_mut = _run_gate(tmp_sandbox_repo, "--phase", "2")
    assert res_mut.returncode == 1
    assert "Phase 2 requires >= 3 @mutant refutation theorems across the 3 pilots (found 2)" in (
        res_mut.stdout + res_mut.stderr
    )

    # Exact threshold 10 / 3 / 3 -> clears all three Phase 2 tag errors (only missing lakefile remains)
    _write_tags(10, 3, 3)
    res_ok = _run_gate(tmp_sandbox_repo, "--phase", "2")
    out_ok = res_ok.stdout + res_ok.stderr
    assert "Phase 2 expects substantive @provenance" not in out_ok
    assert "Phase 2 requires >= 3 @non_trivial_witness" not in out_ok
    assert "Phase 2 requires >= 3 @mutant" not in out_ok
    assert "Missing lakefile.lean or lakefile.toml" in out_ok


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f08_02_sandbox_blinda_import_blindb_fails(tmp_sandbox_repo: Path) -> None:
    """T2-F08-02: BlindA importing FormalCCC.BlindB fails verify_gate --hygiene-only."""
    blind_a = tmp_sandbox_repo / "FormalCCC" / "BlindA"
    blind_a.mkdir(parents=True, exist_ok=True)
    (blind_a / "Test.lean").write_text("import FormalCCC.BlindB.Foo\ndef x : Nat := 1\n", encoding="utf-8")

    res = _run_gate(tmp_sandbox_repo, "--hygiene-only")
    assert res.returncode == 1
    assert "EPISTEMIC ISOLATION VIOLATION" in (res.stdout + res.stderr)


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f08_03_sandbox_blindb_import_adjudicated_fails(tmp_sandbox_repo: Path) -> None:
    """T2-F08-03: BlindB importing FormalCCC.Adjudicated fails verify_gate --hygiene-only."""
    blind_b = tmp_sandbox_repo / "FormalCCC" / "BlindB"
    blind_b.mkdir(parents=True, exist_ok=True)
    (blind_b / "Test.lean").write_text("import FormalCCC.Adjudicated.Foo\ndef y : Nat := 2\n", encoding="utf-8")

    res = _run_gate(tmp_sandbox_repo, "--hygiene-only")
    assert res.returncode == 1
    assert "EPISTEMIC ISOLATION VIOLATION" in (res.stdout + res.stderr)


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f08_04_z3_sacramental_and_donatism_unsat() -> None:
    """T2-F08-04: Z3 sacramental state machine distinguishes valid/licit/fruitful and refutes Donatism."""
    is_sat, info = check_sacramental_canonical_model()
    assert is_sat is True, f"Canonical Sacramental Z3 model unexpectedly unsat: {info}"
    assert info["distinct_states"] is True
    assert info["s1"]["valid"] is True
    assert info["s1"]["licit"] is False
    assert info["s1"]["fruitful"] is False
    assert info["s2"]["valid"] is True
    assert info["s2"]["licit"] is True
    assert info["s2"]["fruitful"] is True

    assert check_sacramental_donatism_mutant() is True, "Donatism mutant must be unsat under ex opere operato"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f08_05_z3_moral_act_and_proportionalism_unsat() -> None:
    """T2-F08-05: Z3 moral triad proves intrinsic evil remains illicit despite good intent and refutes Proportionalism."""
    is_sat, info = check_moral_act_canonical_model()
    assert is_sat is True, f"Canonical Moral Act Z3 model unexpectedly unsat: {info}"
    assert info["distinct_licitness"] is True
    assert info["acts"]["act_licit"]["objectively_licit"] is True
    assert info["acts"]["act_intrinsic_evil"]["intent_good"] is True
    assert info["acts"]["act_intrinsic_evil"]["good_conseq"] is True
    assert info["acts"]["act_intrinsic_evil"]["objectively_licit"] is False

    assert check_moral_proportionalism_mutant() is True, "Proportionalism mutant must be unsat"


@pytest.mark.tier2
@pytest.mark.phase(2)
def test_t2_f08_06_pilot_provenance_tags_valid_bounds(
    formal_tree_lean_files: list[Path],
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F08-06: Every @provenance tag across pilot Lean files has valid ID, register, and char span."""
    assert formal_tree_lean_files, "No .lean files found under FormalCCC/"
    all_tags: list[tuple[Path, dict[str, Any]]] = []
    for lf in formal_tree_lean_files:
        for tag in parse_provenance_tags(lf.read_text(encoding="utf-8")):
            all_tags.append((lf, tag))

    assert len(all_tags) >= 10, f"Expected >= 10 @provenance tags in Phase 2, found {len(all_tags)}"
    for lf, tag in all_tags:
        cid = tag["ccc_id"]
        assert 1 <= cid <= 2865, f"Out-of-range ccc_id={cid} in {lf}"
        assert tag["register"] in VALID_REGISTERS, f"Invalid register {tag['register']!r} in {lf}"
        char_len = normalized_by_id[cid]["char_length"]
        assert 0 <= tag["span_start"] <= tag["span_end"] <= char_len, (
            f"Invalid span {tag['span_start']}..{tag['span_end']} for ccc_id={cid} "
            f"(char_length={char_len}) in {lf}:{tag['line']}"
        )
