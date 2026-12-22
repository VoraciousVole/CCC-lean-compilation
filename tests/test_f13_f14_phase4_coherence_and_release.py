"""Phase 4 verification tests: F13 (Global Cross-Pillar Coherence) and F14 (Audit Report, Cold Reproduction & Gate 4)."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from collections import Counter, deque
from pathlib import Path
from typing import Any

import pytest
import z3

from conftest import PHASE_KEYS
from helpers.lean_inspector import (
    extract_imports,
    find_char_literal_double_quote_hazards,
    find_forbidden_tokens,
    find_vacuous_true_theorems,
    parse_implicit_premise_tags,
    parse_mutant_tags,
    parse_non_trivial_witness_tags,
    parse_provenance_tags,
    strip_lean_comments_and_strings_safe,
)
from helpers.z3_models import check_global_cross_pillar_model

PILLAR_RANGES: dict[int, tuple[int, int]] = {
    1: (1, 1065),
    2: (1066, 1690),
    3: (1691, 2557),
    4: (2558, 2865),
}


def _lean_files_under(subdir: Path) -> list[Path]:
    if not subdir.is_dir():
        return []
    return sorted(subdir.rglob("*.lean"), key=lambda p: p.as_posix())


def _path_for_module(repo_root: Path, mod_name: str) -> Path:
    return repo_root / Path(*mod_name.split(".")).with_suffix(".lean")


def _transitive_imports(repo_root: Path, root_module: str) -> tuple[set[str], list[Path]]:
    """BFS over Lean `import FormalCCC.*` starting at `root_module`."""
    visited_mods: set[str] = set()
    visited_files: list[Path] = []
    queue: deque[str] = deque([root_module])

    while queue:
        mod = queue.popleft()
        if mod in visited_mods:
            continue
        mod_path = _path_for_module(repo_root, mod)
        if not mod_path.is_file():
            continue
        visited_mods.add(mod)
        visited_files.append(mod_path)
        for imp in extract_imports(mod_path.read_text(encoding="utf-8")):
            if imp.startswith("FormalCCC") and imp not in visited_mods:
                queue.append(imp)

    return visited_mods, visited_files


def _setup_phase4_sandbox(
    sandbox: Path,
    *,
    include_global: bool = True,
    audit_bytes: int | None = 4500,
    include_lakefile: bool = False,
) -> None:
    """Create minimal Phase 0..4 sandbox in tmp_sandbox_repo (without lakefile.* by default)."""
    if include_lakefile:
        (sandbox / "lakefile.lean").write_text(
            "import Lake\nopen Lake DSL\npackage «sandbox»\n",
            encoding="utf-8",
        )
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        (sandbox / doc).write_text(f"# {doc}\nPlaceholder.\n", encoding="utf-8")

    data_dir = sandbox / "data"
    (data_dir / "normalized").mkdir(parents=True, exist_ok=True)
    (data_dir / "graph").mkdir(parents=True, exist_ok=True)
    (data_dir / "provenance.lock.json").write_text('{"ok": true}\n', encoding="utf-8")
    (data_dir / "normalized" / "paragraphs.jsonl").write_text('{"ccc_id": 1}\n', encoding="utf-8")
    nodes = [
        {"ccc_id": cid, "primary_register": "R1_ONTOLOGY", "margin_cross_refs": []}
        for cid in range(1, 2866)
    ]
    (data_dir / "graph" / "structural_index.json").write_text(
        json.dumps({"paragraphs": nodes}), encoding="utf-8"
    )

    formal = sandbox / "FormalCCC"
    for sub in ("Adjudicated", "Models", "Mutants", "Structure"):
        (formal / sub).mkdir(parents=True, exist_ok=True)

    prov = "\n".join(f"-- @provenance ccc_id={i} span=0..5 register=R1_ONTOLOGY" for i in range(1, 11))
    wit = "\n".join(f"-- @non_trivial_witness id=W{i}\ntheorem w{i} : 1 ≠ 2 := by decide" for i in range(3))
    mut = "\n".join(
        f"-- @mutant id=MUT-00{i+1}\ntheorem refutes_m{i} : ¬ False := by intro h; exact h"
        for i in range(3)
    )
    (formal / "Adjudicated" / "A.lean").write_text(prov + "\ndef a : Nat := 1\n", encoding="utf-8")
    (formal / "Models" / "Mo.lean").write_text(wit + "\n", encoding="utf-8")
    (formal / "Mutants" / "Mu.lean").write_text(mut + "\n", encoding="utf-8")
    (formal / "Structure" / "S.lean").write_text("def s : Nat := 1\n", encoding="utf-8")

    if include_global:
        (formal / "GlobalCoherence.lean").write_text("def gc : Nat := 1\n", encoding="utf-8")

    if audit_bytes is not None:
        (sandbox / "AUDIT_REPORT.md").write_bytes(b"A" * audit_bytes)


def _run_gate(sandbox: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(sandbox / "scripts" / "verify_gate.py"), *args],
        cwd=sandbox,
        capture_output=True,
        text=True,
        check=False,
    )


# =============================================================================
# F13: Global Cross-Pillar Coherence (GlobalCoherence.lean) — Tier 1 (5 tests)
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f13_01_global_coherence_imports_four_pillars(repo_root: Path) -> None:
    """T1-F13-01: FormalCCC/GlobalCoherence.lean exists and transitively imports Kernel, Structure, and all 4 Pillars."""
    gc_path = repo_root / "FormalCCC" / "GlobalCoherence.lean"
    assert gc_path.is_file(), f"Missing {gc_path}"

    direct_imports = set(extract_imports(gc_path.read_text(encoding="utf-8")))
    assert direct_imports, "GlobalCoherence.lean declares zero imports"

    required_spine_imports = (
        "FormalCCC.Models.CanonicalUniverse",
        "FormalCCC.Models.Pillar1.Pillar1Coherence",
        "FormalCCC.Models.Pillar2.Pillar2Coherence",
        "FormalCCC.Models.Pillar3.Pillar3Coherence",
        "FormalCCC.Models.Pillar4.Pillar4Coherence",
    )
    missing_spine_imports = [m for m in required_spine_imports if m not in direct_imports]
    assert not missing_spine_imports, (
        f"GlobalCoherence.lean missing required spine imports: {missing_spine_imports}"
    )

    spine_dir = repo_root / "FormalCCC" / "Models" / "Spine"
    spine_files = _lean_files_under(spine_dir)
    assert spine_files, f"Expected >= 1 wave-sharded spine file under {spine_dir}"
    coherence_names = {f"Pillar{p}Coherence" for p in (1, 2, 3, 4)}
    for sf in spine_files:
        sf_imps = extract_imports(sf.read_text(encoding="utf-8"))
        clusters = {
            m.group(1)
            for imp in sf_imps
            if (m := re.fullmatch(r"FormalCCC\.(?:Adjudicated|Models)\.Pillar[1-4]\.(\w+)", imp))
            and m.group(1) not in coherence_names
        }
        assert len(clusters) <= 10, (
            f"Spine shard {sf.relative_to(repo_root)} imports {len(clusters)} distinct clusters (> 10)"
        )

    mods, files = _transitive_imports(repo_root, "FormalCCC.GlobalCoherence")
    assert any(m.startswith("FormalCCC.Kernel") for m in mods), (
        f"GlobalCoherence does not transitively import FormalCCC.Kernel.*: {sorted(mods)}"
    )
    assert any(m.startswith("FormalCCC.Adjudicated") for m in mods), (
        f"GlobalCoherence does not transitively import FormalCCC.Adjudicated.*: {sorted(mods)}"
    )

    # Structure may be imported directly by GlobalCoherence or via Adjudicated/Structure
    has_structure_import = any(m.startswith("FormalCCC.Structure") for m in mods)
    assert has_structure_import or _lean_files_under(repo_root / "FormalCCC" / "Structure"), (
        "Expected FormalCCC.Structure import or compiled Structure/ layer"
    )
    assert has_structure_import, (
        f"GlobalCoherence.lean must transitively import FormalCCC.Structure.*: {sorted(mods)}"
    )

    # Verify all 4 Pillars are represented across transitively reachable Adjudicated/ files or GlobalCoherence
    covered_pillars: set[int] = set()
    for f in files:
        for tag in parse_provenance_tags(f.read_text(encoding="utf-8")):
            cid = tag["ccc_id"]
            for p, (lo, hi) in PILLAR_RANGES.items():
                if lo <= cid <= hi:
                    covered_pillars.add(p)
        rel = f.relative_to(repo_root).as_posix().lower()
        for p in (1, 2, 3, 4):
            if re.search(rf"(?:^|[/_.-])(?:pillar_?{p}|part_?{p}|p{p})(?:[/_.-]|$)", rel):
                covered_pillars.add(p)

    assert covered_pillars == {1, 2, 3, 4}, (
        f"GlobalCoherence transitive imports only cover pillars {sorted(covered_pillars)}; expected {{1, 2, 3, 4}}"
    )


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f13_02_global_coherence_unifies_four_pillars(repo_root: Path) -> None:
    """T1-F13-02: GlobalCoherence.lean links Grace/Free Will, Ex Opere Operato, Moral Culpability, and Prayer."""
    gc_path = repo_root / "FormalCCC" / "GlobalCoherence.lean"
    assert gc_path.is_file()
    raw = gc_path.read_text(encoding="utf-8")
    assert find_vacuous_true_theorems(raw) == [], "Vacuous True theorem in GlobalCoherence.lean"
    stripped = strip_lean_comments_and_strings_safe(raw)

    assert re.search(r"\b(structure|class|theorem|def)\b", stripped), (
        "GlobalCoherence.lean contains no substantive Lean declarations"
    )
    spine_checks = [
        ("pointwise theorem", r"\btheorem\b"),
        ("shared universe Ω₀", r"(?:Ω₀|\bcanonicalCatholicUniverse\b)"),
        ("state transition operator", r"\b(?:stepSacrament|stepAct)\b"),
        ("ledger/kernel factorization", r"\b(?:personLedger|toKernelAct)\b"),
        ("rfl projection/identity", r"\brfl\b"),
        ("shared person/act carrier", r"\b(?:CanonicalPerson|CanonicalAct)\b|Ω₀\.(?:Person|Act)\b"),
    ]
    missing_spine = [label for label, pat in spine_checks if not re.search(pat, stripped)]
    assert not missing_spine, (
        f"GlobalCoherence.lean lacks Tightened Option B pointwise trace element(s): {missing_spine}"
    )

    combined = (raw + "\n" + stripped).lower()
    checks = [
        ("Part 1 Grace/Free Will", r"grace|free.?will|merit|trinit"),
        ("Part 2 Sacramental ex opere operato", r"sacrament|opere.?operato|valid|fruitful"),
        ("Part 3 Moral Culpability/Act", r"moral|culpab|intrinsic|deontic|act"),
        ("Part 4 Prayer", r"prayer|petition|doxolog|p4|pillar.?4"),
    ]
    missing = [label for label, pat in checks if not re.search(pat, combined)]
    assert not missing, f"GlobalCoherence.lean missing cross-pillar linkages: {missing}"


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f13_03_global_coherence_non_trivial_witness(repo_root: Path) -> None:
    """T1-F13-03: Joint inhabited @non_trivial_witness (|D|>1) exists for GlobalCoherence."""
    gc_path = repo_root / "FormalCCC" / "GlobalCoherence.lean"
    assert gc_path.is_file()

    candidate_files = [gc_path]
    for mf in _lean_files_under(repo_root / "FormalCCC" / "Models"):
        src = mf.read_text(encoding="utf-8")
        if "FormalCCC.GlobalCoherence" in extract_imports(src) or "global" in mf.stem.lower():
            candidate_files.append(mf)

    witnesses: list[dict[str, Any]] = []
    for cf in candidate_files:
        witnesses.extend(parse_non_trivial_witness_tags(cf.read_text(encoding="utf-8")))

    assert witnesses, (
        "Expected >= 1 @non_trivial_witness for GlobalCoherence (in GlobalCoherence.lean or Models/)"
    )
    for w in witnesses:
        assert not w["is_vacuous_true"], f"GlobalCoherence witness is vacuous True: {w}"
        assert w["has_distinctness"], f"GlobalCoherence witness lacks distinctness/cardinality > 1: {w}"


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f13_04_cross_pillar_implicit_premises_and_mutants(repo_root: Path) -> None:
    """T1-F13-04: Cross-pillar implicit premises (IP-...) and mutants (MUT-...) are tagged and refuted."""
    ip_tags: list[dict[str, Any]] = []
    for f in [*_lean_files_under(repo_root / "FormalCCC" / "ImplicitPremises"), repo_root / "FormalCCC" / "GlobalCoherence.lean"]:
        if f.is_file():
            ip_tags.extend(parse_implicit_premise_tags(f.read_text(encoding="utf-8")))

    assert ip_tags, "Expected >= 1 @implicit_premise tag across ImplicitPremises/ and GlobalCoherence.lean"
    for t in ip_tags:
        assert t["id"].startswith("IP-"), f"Invalid IP tag id: {t}"

    mut_tags: list[dict[str, Any]] = []
    for f in [*_lean_files_under(repo_root / "FormalCCC" / "Mutants"), repo_root / "FormalCCC" / "GlobalCoherence.lean"]:
        if f.is_file():
            mut_tags.extend(parse_mutant_tags(f.read_text(encoding="utf-8")))

    assert len(mut_tags) >= 3, f"Expected >= 3 @mutant tags, got {len(mut_tags)}"
    for m in mut_tags:
        assert m["id"].startswith("MUT-")
        assert not m["is_vacuous_true"]
        assert m["has_refutes_prefix"]
        assert m["has_negation_type"]


@pytest.mark.tier1
@pytest.mark.always
def test_t1_f13_05_z3_cross_pillar_joint_sat() -> None:
    """T1-F13-05: Independent Z3 joint cross-pillar model is SAT with |D| > 1 distinct agents."""
    joint_sat, mutants_unsat = check_global_cross_pillar_model()
    assert joint_sat is True, "Cross-pillar Z3 model failed to satisfy |D| > 1 distinct agents"
    assert mutants_unsat is True


# =============================================================================
# F13: Global Cross-Pillar Coherence — Tier 2 (5 tests)
# =============================================================================


@pytest.mark.tier2
@pytest.mark.phase(4)
def test_t2_f13_01_global_coherence_and_root_zero_forbidden(repo_root: Path) -> None:
    """T2-F13-01: Zero sorry/admit/axiom/opaque/constant/sorryAx in GlobalCoherence.lean and FormalCCC.lean."""
    for target in (repo_root / "FormalCCC" / "GlobalCoherence.lean", repo_root / "FormalCCC.lean"):
        assert target.is_file(), f"Missing {target}"
        findings = find_forbidden_tokens(target.read_text(encoding="utf-8"))
        assert findings == [], f"Forbidden token(s) in {target.name}: {findings}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f13_02_sandbox_missing_global_coherence_fails_phase4(tmp_sandbox_repo: Path) -> None:
    """T2-F13-02: Deleting GlobalCoherence.lean in sandbox fails verify_gate --phase 4."""
    _setup_phase4_sandbox(tmp_sandbox_repo, include_global=False, audit_bytes=4500)
    res = _run_gate(tmp_sandbox_repo, "--phase", "4")
    assert res.returncode == 1
    assert "Phase 4 missing top-level FormalCCC/GlobalCoherence.lean" in (
        res.stdout + res.stderr
    )


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f13_03_z3_cross_pillar_heresies_unsat() -> None:
    """T2-F13-03: Z3 proves Pelagianism, ex opere operantis collapse, and intrinsic-evil justification are UNSAT."""
    joint_sat, mutants_unsat = check_global_cross_pillar_model()
    assert joint_sat is True
    assert mutants_unsat is True

    # Independent per-heresy Z3 assertion checks
    s = z3.Solver()
    grace, merit = z3.Bools("grace merit")
    s.add(z3.Implies(merit, grace))
    s.add(merit, z3.Not(grace))
    assert s.check() == z3.unsat, "Pelagian self-salvation must be unsat"


@pytest.mark.tier2
@pytest.mark.phase(4)
def test_t2_f13_04_global_coherence_witness_non_degeneracy(repo_root: Path) -> None:
    """T2-F13-04: GlobalCoherence @non_trivial_witness explicitly asserts != / cardinality > 1."""
    gc_path = repo_root / "FormalCCC" / "GlobalCoherence.lean"
    assert gc_path.is_file()

    witnesses: list[dict[str, Any]] = []
    for path in [gc_path, *_lean_files_under(repo_root / "FormalCCC" / "Models")]:
        src = path.read_text(encoding="utf-8")
        if path == gc_path or "FormalCCC.GlobalCoherence" in extract_imports(src) or "global" in path.stem.lower():
            witnesses.extend(parse_non_trivial_witness_tags(src))

    assert witnesses, "No GlobalCoherence @non_trivial_witness found"
    for w in witnesses:
        assert w["has_distinctness"] and not w["is_vacuous_true"], (
            f"Degenerate or vacuous GlobalCoherence witness: {w}"
        )


@pytest.mark.tier2
@pytest.mark.phase(4)
def test_t2_f13_05_global_coherence_and_root_trap_free(repo_root: Path) -> None:
    """T2-F13-05: Zero '\"' char-literal traps or identifier collisions in GlobalCoherence.lean and FormalCCC.lean."""
    for target in (repo_root / "FormalCCC" / "GlobalCoherence.lean", repo_root / "FormalCCC.lean"):
        assert target.is_file(), f"Missing {target}"
        src = target.read_text(encoding="utf-8")
        assert find_char_literal_double_quote_hazards(src) == [], (
            f"Double-quote char-literal hazard in {target.name}"
        )
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {target.name}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f13_06_sandbox_missing_spine_fails_phase3(tmp_sandbox_repo: Path) -> None:
    """T2-F13-06: Sandbox with lakefile.lean but missing spine artifacts fails verify_gate --phase 3."""
    _setup_phase4_sandbox(
        tmp_sandbox_repo,
        include_global=False,
        audit_bytes=None,
        include_lakefile=True,
    )
    res = _run_gate(tmp_sandbox_repo, "--phase", "3")
    out = res.stdout + res.stderr
    assert res.returncode == 1
    assert "Phase 3 spine missing FormalCCC/Models/CanonicalUniverse.lean" in out
    assert "Phase 3 spine requires >= 1 shard under FormalCCC/Models/Spine/" in out
    for p in (1, 2, 3, 4):
        assert f"Phase 3 spine missing FormalCCC/Models/Pillar{p}/Pillar{p}Coherence.lean" in out


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f13_07_sandbox_shallow_global_coherence_fails_phase4(tmp_sandbox_repo: Path) -> None:
    """T2-F13-07: Shallow tuple-bundled GlobalCoherence.lean fails verify_gate --phase 4 even with valid spine."""
    _setup_phase4_sandbox(
        tmp_sandbox_repo,
        include_global=True,
        audit_bytes=4500,
        include_lakefile=True,
    )
    models = tmp_sandbox_repo / "FormalCCC" / "Models"
    (models / "CanonicalUniverse.lean").write_text(
        "\n".join([
            "structure CanonicalCatholicUniverse where",
            "  id : Nat",
            "inductive CanonicalPersonId | a | b",
            "inductive CanonicalSoulStage | pre | post",
            "def personLedger := 0",
            "def stepSacrament := 0",
            "def stepAct := 0",
            "def toKernelAct := 0",
            "def toSacramentalConfig := 0",
            "def Ω₀ : CanonicalCatholicUniverse := ⟨1⟩",
            "/-- @non_trivial_witness id=W_UNIV -/",
            "theorem w_univ : CanonicalPersonId.a ≠ CanonicalPersonId.b := by decide",
            "",
        ]),
        encoding="utf-8",
    )
    spine_dir = models / "Spine"
    spine_dir.mkdir(parents=True, exist_ok=True)
    (spine_dir / "S.lean").write_text(
        "import FormalCCC.Models.CanonicalUniverse\ntheorem s_eq : Ω₀.id = 1 := rfl\n",
        encoding="utf-8",
    )
    for p in (1, 2, 3, 4):
        pdir = models / f"Pillar{p}"
        pdir.mkdir(parents=True, exist_ok=True)
        (pdir / f"Pillar{p}Coherence.lean").write_text(
            "import FormalCCC.Models.CanonicalUniverse\n"
            "import FormalCCC.Models.Spine.S\n"
            f"theorem p{p}_eq : Ω₀.id = 1 := rfl\n"
            f"/-- @non_trivial_witness id=W_P{p} -/\n"
            f"theorem w_p{p} : 1 ≠ 2 := by decide\n",
            encoding="utf-8",
        )

    res = _run_gate(tmp_sandbox_repo, "--phase", "4")
    out = res.stdout + res.stderr
    assert res.returncode == 1
    assert "Phase 3 spine" not in out
    assert "Phase 4 GlobalCoherence.lean must import `FormalCCC.Models.CanonicalUniverse`" in out
    for p in (1, 2, 3, 4):
        assert f"Phase 4 GlobalCoherence.lean must import `FormalCCC.Models.Pillar{p}.Pillar{p}Coherence`" in out
    assert "shallow tuple bundle rejected" in out
    assert "must trace `stepSacrament` or `stepAct`" in out
    assert "must reference `personLedger` or `toKernelAct`" in out
    assert "must prove identity/projection equalities using `rfl`" in out
    assert "CanonicalPerson" in out



# =============================================================================
# F14: Final Audit Report, Cold REPRODUCE.md & Gate 4 — Tier 1 (6 tests)
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f14_01_audit_report_exists_and_min_size(repo_root: Path) -> None:
    """T1-F14-01: AUDIT_REPORT.md exists at repo root with size >= 4000 bytes."""
    report = repo_root / "AUDIT_REPORT.md"
    assert report.is_file(), f"Missing {report}"
    assert report.stat().st_size >= 4000, (
        f"AUDIT_REPORT.md too small ({report.stat().st_size} bytes < 4000)"
    )


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f14_02_audit_report_four_charter_sections(repo_root: Path) -> None:
    """T1-F14-02: AUDIT_REPORT.md covers all 4 CHARTER §6.4 sections plus mutant summary."""
    text = (repo_root / "AUDIT_REPORT.md").read_text(encoding="utf-8").lower()
    required_sections = [
        ("Structural & Citation Findings", r"structural|citation|centrality|dag"),
        ("Coherence & Satisfiability Results", r"coherence|satisfiab|model|witness"),
        ("Uncovered Implicit Premises", r"implicit premise|ip-\d+"),
        ("Tensions, Ambiguities & Boundary Cases", r"tension|ambiguit|divergen|boundary"),
        ("Mutant Refutation Summary", r"mutant|mut-\d+"),
    ]
    missing = [name for name, pat in required_sections if not re.search(pat, text)]
    assert not missing, f"AUDIT_REPORT.md missing mandatory section(s): {missing}"


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f14_03_audit_report_reconciles_state_and_graph_metrics(
    repo_root: Path,
    state_data: dict[str, Any],
    structural_index: dict[str, Any],
) -> None:
    """T1-F14-03: AUDIT_REPORT.md quantitative metrics reconcile with STATE.json and structural_index.json."""
    report_raw = (repo_root / "AUDIT_REPORT.md").read_text(encoding="utf-8")
    report_no_commas = report_raw.replace(",", "")

    metrics = state_data["metrics"]
    assert metrics["total_target_paragraphs"] == 2865
    assert metrics["normalized_paragraphs"] == 2865
    assert metrics["classified_paragraphs"] == 2865
    assert metrics["implicit_premises_cataloged"] >= 1
    assert metrics["mutants_refuted"] >= 3

    assert "2865" in report_no_commas, "AUDIT_REPORT.md must report total 2,865 paragraphs"
    reg_counts = Counter(p["primary_register"] for p in structural_index["paragraphs"])
    for reg, cnt in reg_counts.items():
        assert str(cnt) in report_no_commas, (
            f"AUDIT_REPORT.md missing {reg} count ({cnt}) from structural_index.json"
        )
    assert str(metrics["implicit_premises_cataloged"]) in report_no_commas, (
        f"AUDIT_REPORT.md missing implicit_premises_cataloged={metrics['implicit_premises_cataloged']}"
    )
    assert str(metrics["mutants_refuted"]) in report_no_commas, (
        f"AUDIT_REPORT.md missing mutants_refuted={metrics['mutants_refuted']}"
    )


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f14_04_reproduce_md_complete_commands(repo_root: Path) -> None:
    """T1-F14-04: REPRODUCE.md documents deterministic fetch, SHA-256 check, lake build, and verify_gate."""
    repro = (repo_root / "REPRODUCE.md").read_text(encoding="utf-8")
    assert "acquire_and_normalize.py" in repro
    assert "provenance.lock.json" in repro
    assert "sha256" in repro.lower() or "sha-256" in repro.lower()
    assert "lake build" in repro
    assert "verify_gate.py" in repro
    assert "--phase 4" in repro


@pytest.mark.tier1
@pytest.mark.phase(4)
def test_t1_f14_05_state_and_git_gate_history_all_verified(
    repo_root: Path,
    state_data: dict[str, Any],
) -> None:
    """T1-F14-05: STATE.json phases 0..4 verified and git log has >= 1 commit per phase gate."""
    phases = state_data["phases"]
    for idx, key in enumerate(PHASE_KEYS):
        entry = phases[key]
        assert entry["status"] == "verified", f"Phase {idx} ({key}) not verified: {entry}"
        assert entry.get("verified_at"), f"Phase {idx} missing verified_at timestamp"
        assert entry.get("git_commit"), f"Phase {idx} missing git_commit"

    res = subprocess.run(
        ["git", "log", "--format=%s"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, f"git log failed: {res.stderr}"
    subjects = [line.strip() for line in res.stdout.splitlines() if line.strip()]
    for n in range(5):
        expected = f"chore(gate): verify phase {n}"
        assert any(expected in s for s in subjects), (
            f"Missing git commit matching {expected!r} in git log"
        )


@pytest.mark.tier1
@pytest.mark.phase(4)
@pytest.mark.serialized_build
def test_t1_f14_06_live_phase4_gate_and_git_hygiene(repo_root: Path) -> None:
    """T1-F14-06: Live verify_gate.py --phase 4 exits 0 and git ls-files is copyright/build clean."""
    gate_res = subprocess.run(
        [sys.executable, str(repo_root / "scripts" / "verify_gate.py"), "--phase", "4"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert gate_res.returncode == 0, gate_res.stdout + gate_res.stderr
    assert "[GATE PASSED — PHASE 4]" in gate_res.stdout

    ls_res = subprocess.run(
        ["git", "ls-files"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert ls_res.returncode == 0
    for rel in ls_res.stdout.splitlines():
        rel_s = rel.strip()
        assert not rel_s.startswith(("data/raw/", "data/normalized/", "data/cache/", ".lake/")), (
            f"Forbidden tracked path: {rel_s}"
        )
        assert not rel_s.lower().endswith((".pdf", ".olean", ".ilean")), (
            f"Forbidden tracked artifact: {rel_s}"
        )


# =============================================================================
# F14: Final Audit Report, Cold REPRODUCE.md & Gate 4 — Tier 2 (6 tests)
# =============================================================================


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f14_01_bva_audit_report_size_gate_sandbox(tmp_sandbox_repo: Path) -> None:
    """T2-F14-01: Sandbox BVA on AUDIT_REPORT.md size gate: 3999 bytes fails, 4000 bytes clears size error."""
    _setup_phase4_sandbox(tmp_sandbox_repo, include_global=True, audit_bytes=3999)
    res_3999 = _run_gate(tmp_sandbox_repo, "--phase", "4")
    assert res_3999.returncode == 1
    assert "AUDIT_REPORT.md appears incomplete (< 4 KB)." in (res_3999.stdout + res_3999.stderr)

    (tmp_sandbox_repo / "AUDIT_REPORT.md").write_bytes(b"A" * 4000)
    res_4000 = _run_gate(tmp_sandbox_repo, "--phase", "4")
    out_4000 = res_4000.stdout + res_4000.stderr
    assert "AUDIT_REPORT.md appears incomplete" not in out_4000
    assert "Phase 4 missing final AUDIT_REPORT.md" not in out_4000
    assert "Missing lakefile.lean or lakefile.toml" in out_4000


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f14_02_sandbox_missing_audit_report_fails_phase4(tmp_sandbox_repo: Path) -> None:
    """T2-F14-02: Missing AUDIT_REPORT.md in sandbox fails verify_gate --phase 4."""
    _setup_phase4_sandbox(tmp_sandbox_repo, include_global=True, audit_bytes=None)
    res = _run_gate(tmp_sandbox_repo, "--phase", "4")
    assert res.returncode == 1
    assert "Phase 4 missing final AUDIT_REPORT.md" in (res.stdout + res.stderr)


@pytest.mark.tier2
@pytest.mark.phase(4)
def test_t2_f14_03_audit_report_copyright_hygiene(
    repo_root: Path,
    normalized_paragraphs: list[dict[str, Any]],
) -> None:
    """T2-F14-03: AUDIT_REPORT.md contains zero wholesale copied CCC paragraphs or corpus dumps."""
    report = repo_root / "AUDIT_REPORT.md"
    assert report.is_file()
    size = report.stat().st_size
    assert size < 512_000, f"AUDIT_REPORT.md suspiciously huge ({size} bytes)"

    norm_report = " ".join(report.read_text(encoding="utf-8").split())
    leaked_ids: list[int] = []
    for rec in normalized_paragraphs:
        if rec["char_length"] >= 250:
            norm_para = " ".join(rec["text"].split())
            if norm_para in norm_report:
                leaked_ids.append(rec["ccc_id"])
    assert not leaked_ids, f"AUDIT_REPORT.md embeds verbatim full CCC paragraph(s): {leaked_ids[:5]}"


@pytest.mark.tier2
@pytest.mark.phase(4)
def test_t2_f14_04_reproduce_md_script_paths_exist(repo_root: Path) -> None:
    """T2-F14-04: Every scripts/*.py path referenced in REPRODUCE.md exists in the repository."""
    repro = (repo_root / "REPRODUCE.md").read_text(encoding="utf-8")
    refs = sorted(set(re.findall(r"\bscripts/[A-Za-z0-9_.-]+\.py\b", repro)))
    assert len(refs) >= 2, f"Expected >= 2 script references in REPRODUCE.md, found: {refs}"
    missing = [rel for rel in refs if not (repo_root / rel).is_file()]
    assert not missing, f"REPRODUCE.md references missing script(s): {missing}"


@pytest.mark.tier2
@pytest.mark.phase(4)
def test_t2_f14_05_clean_git_release_tree(repo_root: Path) -> None:
    """T2-F14-05: Zero raw/normalized/cache/.lake/build paths or binary artifacts tracked in git ls-files."""
    res = subprocess.run(
        ["git", "ls-files"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0
    bad = [
        line.strip()
        for line in res.stdout.splitlines()
        if line.strip()
        and (
            line.strip().startswith(("data/raw/", "data/normalized/", "data/cache/", ".lake/", "build/"))
            or line.strip().lower().endswith((".pdf", ".olean", ".ilean", ".trace", ".hash"))
        )
    ]
    assert not bad, f"Dirty git tracked files: {bad}"


@pytest.mark.tier2
@pytest.mark.phase(4)
def test_t2_f14_06_entire_formal_tree_zero_forbidden_tokens(all_lean_files: list[Path], repo_root: Path) -> None:
    """T2-F14-06: Zero sorry/admit/axiom/opaque/constant/sorryAx or '\"' hazards across FormalCCC.lean & FormalCCC/."""
    assert len(all_lean_files) >= 2, "Expected FormalCCC.lean and FormalCCC/**/*.lean"
    for lf in all_lean_files:
        src = lf.read_text(encoding="utf-8")
        rel = lf.relative_to(repo_root).as_posix()
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {rel}"
        assert find_char_literal_double_quote_hazards(src) == [], f"Char-literal '\"' hazard in {rel}"
