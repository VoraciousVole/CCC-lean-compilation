"""Opaque-box E2E tests for Phase 0 (Features F1-F4: Toolchain, Sources, Corpus, Gate 0)."""

from __future__ import annotations

import ast
import hashlib
import importlib
import importlib.metadata
import json
import os
import re
import shutil
import subprocess
import sys
import unicodedata
from pathlib import Path
from typing import Any

import pytest
import z3

from conftest import is_strict_bool, is_strict_int
from helpers import find_forbidden_tokens

SHA256_RE = re.compile(r"^[a-f0-9]{64}$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v(\d+\.\d+\.\d+(?:-rc\d+)?)$")
EXPECTED_SOURCES_COUNT = 383
EXPECTED_PARAGRAPH_COUNT = 2865

CDF_2018_EN_SHA256 = "fa5cea2c6e6ca13bb5a292abcb10598388963a8e1a0aaa7e46cbf93676df932c"
CDF_2018_LA_SHA256 = "6078b43bd1024ce7b2d51789ccfdcee3b028402c8a4470f6347d79f93f5a058e"
HJORTHJORT_SHA256 = "387f6f0674011b89365b328e78d659bc8b68519494251cd845cff2f433e28594"
NOSSBIGG_2267_1997_SHA256 = "5f54edf39527ca1a2a3bac076af7c386db995056cd7027cbd200b3456d1b85b9"

REQUIRED_PACKAGES: dict[str, str] = {
    "z3-solver": "z3",
    "jsonschema": "jsonschema",
    "beautifulsoup4": "bs4",
    "lxml": "lxml",
    "requests": "requests",
    "httpx": "httpx",
    "pypdf": "pypdf",
    "networkx": "networkx",
    "pytest": "pytest",
}


def _run_cmd(
    args: list[str],
    cwd: Path,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        args,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def _seed_sandbox_phase0(sandbox: Path) -> None:
    """Populate minimal Phase 0 files inside a tmp_sandbox_repo without touching repo_root."""
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        (sandbox / doc).write_text(f"# {doc}\n", encoding="utf-8")
    data_dir = sandbox / "data"
    norm_dir = data_dir / "normalized"
    data_dir.mkdir(parents=True, exist_ok=True)
    norm_dir.mkdir(parents=True, exist_ok=True)
    (data_dir / "provenance.lock.json").write_text('{"schema_version": "1.0.0"}\n', encoding="utf-8")
    (norm_dir / "paragraphs.jsonl").write_text('{"ccc_id": 1}\n', encoding="utf-8")


# ---------------------------------------------------------------------------
# F1: Environment & Toolchain Bootstrap (5 Tier 1 + 5 Tier 2)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f01_01_lean_toolchain_matches_lean_version(repo_root: Path) -> None:
    tc_path = repo_root / "lean-toolchain"
    assert tc_path.is_file(), "Missing lean-toolchain at repo root"
    raw = tc_path.read_text(encoding="utf-8")
    lines = raw.splitlines()
    assert len(lines) == 1, f"Expected single line in lean-toolchain, got {len(lines)}"
    m = TOOLCHAIN_RE.fullmatch(lines[0])
    assert m is not None, f"Invalid lean-toolchain format: {lines[0]!r}"
    pinned_ver = m.group(1)

    res = _run_cmd(["lean", "--version"], cwd=repo_root)
    assert res.returncode == 0, f"lean --version failed: {res.stderr}"
    ver_match = re.search(r"version\s+(\d+\.\d+\.\d+(?:-rc\d+)?)", res.stdout)
    assert ver_match is not None, f"Unparsed lean --version output: {res.stdout!r}"
    assert ver_match.group(1) == pinned_ver


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f01_02_lakefile_and_root_formal_ccc_module(repo_root: Path) -> None:
    lakefile_lean = repo_root / "lakefile.lean"
    lakefile_toml = repo_root / "lakefile.toml"
    assert lakefile_lean.is_file() or lakefile_toml.is_file()

    if lakefile_lean.is_file():
        lake_src = lakefile_lean.read_text(encoding="utf-8")
        assert "lean_lib FormalCCC" in lake_src
        assert ".submodules `FormalCCC" in lake_src
    else:
        toml_src = lakefile_toml.read_text(encoding="utf-8")
        assert "FormalCCC" in toml_src

    root_lean = repo_root / "FormalCCC.lean"
    assert root_lean.is_file(), "Missing root FormalCCC.lean"
    root_src = root_lean.read_text(encoding="utf-8")
    assert "namespace FormalCCC" in root_src
    assert "2865" in root_src
    assert '"1.0.0"' in root_src
    assert find_forbidden_tokens(root_src) == []


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f01_03_elan_lean_lake_on_noninteractive_path(repo_root: Path) -> None:
    elan_bin = Path.home() / ".elan" / "bin"
    clean_path = f"/usr/local/bin:{elan_bin}:/usr/bin:/bin"
    clean_env = {"PATH": clean_path, "HOME": str(Path.home())}

    for tool in ("elan", "lean", "lake"):
        resolved = shutil.which(tool, path=clean_path)
        assert resolved is not None, f"{tool} not found on PATH={clean_path}"
        res = _run_cmd([tool, "--version"], cwd=repo_root, env=clean_env)
        assert res.returncode == 0, f"{tool} --version failed: {res.stderr}"
        assert res.stdout.strip() != ""


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f01_04_pinned_python_packages_and_z3_sat(repo_root: Path) -> None:
    req_path = repo_root / "requirements.txt"
    assert req_path.is_file(), "Missing requirements.txt"

    pinned: dict[str, str] = {}
    for line in req_path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        assert "==" in stripped, f"Expected exact == pin in requirements.txt: {stripped!r}"
        pkg, ver = stripped.split("==", 1)
        pinned[pkg.strip().lower()] = ver.strip()

    for dist_name, mod_name in REQUIRED_PACKAGES.items():
        assert dist_name in pinned, f"Missing {dist_name} in requirements.txt"
        mod = importlib.import_module(mod_name)
        assert mod is not None
        actual_ver = importlib.metadata.version(dist_name)
        assert actual_ver == pinned[dist_name], (
            f"{dist_name} version mismatch: installed {actual_ver} != pinned {pinned[dist_name]}"
        )

    x, y = z3.Ints("x y")
    solver = z3.Solver()
    solver.add(x + y == 5, x > 1, y > 1)
    assert solver.check() == z3.sat
    model = solver.model()
    xv = model.eval(x).as_long()
    yv = model.eval(y).as_long()
    assert xv + yv == 5 and xv > 1 and yv > 1


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f01_05_state_json_records_toolchain_installed(state_data: dict[str, Any]) -> None:
    tc = state_data.get("toolchain", {})
    assert is_strict_bool(tc.get("lean4_installed")) and tc["lean4_installed"] is True
    assert is_strict_bool(tc.get("z3_installed")) and tc["z3_installed"] is True


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f01_01_lean_toolchain_format_bva(repo_root: Path) -> None:
    def _valid_toolchain_text(content: str) -> bool:
        if "\r" in content:
            return False
        lines = content.splitlines()
        if len(lines) != 1:
            return False
        return TOOLCHAIN_RE.fullmatch(lines[0]) is not None

    live_text = (repo_root / "lean-toolchain").read_text(encoding="utf-8")
    assert _valid_toolchain_text(live_text)

    invalid_samples = [
        "",
        "leanprover/lean4:stable\n",
        "leanprover/lean4:nightly\n",
        "leanprover/lean4:4.36.0\n",
        "leanprover/lean4:v4.36.0\nextra-line\n",
        " leanprover/lean4:v4.36.0\n",
    ]
    for sample in invalid_samples:
        assert not _valid_toolchain_text(sample), f"Accepted invalid toolchain: {sample!r}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f01_02_missing_lakefile_fails_phase2_gate(tmp_sandbox_repo: Path) -> None:
    _seed_sandbox_phase0(tmp_sandbox_repo)
    res = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--phase", "2"],
        cwd=tmp_sandbox_repo,
    )
    assert res.returncode == 1
    assert "Missing lakefile.lean or lakefile.toml" in res.stdout


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f01_03_missing_lake_on_path_surfaces_failure(tmp_sandbox_repo: Path) -> None:
    _seed_sandbox_phase0(tmp_sandbox_repo)
    (tmp_sandbox_repo / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    stripped_env = {"PATH": "/nonexistent_bin_dir"}
    res = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--phase", "2"],
        cwd=tmp_sandbox_repo,
        env=stripped_env,
    )
    assert res.returncode != 0
    combined = (res.stdout + "\n" + res.stderr).lower()
    assert "lake" in combined


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f01_04_requirements_txt_no_vcs_or_broken_specs(repo_root: Path) -> None:
    spec_re = re.compile(r"^[A-Za-z0-9_.-]+(?:==|>=)[0-9][A-Za-z0-9_.*+-]*$")
    lines = (repo_root / "requirements.txt").read_text(encoding="utf-8").splitlines()
    non_empty = [ln.strip() for ln in lines if ln.strip() and not ln.strip().startswith("#")]
    assert len(non_empty) >= len(REQUIRED_PACKAGES)
    for spec in non_empty:
        lower = spec.lower()
        assert not any(bad in lower for bad in ("git+", "http://", "https://", "file://", "-e "))
        assert spec_re.fullmatch(spec) is not None, f"Malformed requirement spec: {spec!r}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f01_05_z3_unsat_boundary_check() -> None:
    p = z3.Bool("p")
    s1 = z3.Solver()
    s1.add(z3.And(p, z3.Not(p)))
    assert s1.check() == z3.unsat

    n = z3.Int("n")
    s2 = z3.Solver()
    s2.add(n > 5, n < 5)
    assert s2.check() == z3.unsat
    assert z3.get_version_string().startswith("5.")


# ---------------------------------------------------------------------------
# F2: Autonomous Source Acquisition & Cross-Check (5 Tier 1 + 5 Tier 2)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f02_01_provenance_lock_exists_valid_and_tracked(
    repo_root: Path, provenance_lock: dict[str, Any]
) -> None:
    lock_path = repo_root / "data" / "provenance.lock.json"
    assert lock_path.is_file()
    assert isinstance(provenance_lock, dict)
    for key in (
        "schema_version",
        "edition",
        "generated_at_utc",
        "normalization_spec",
        "normalized_output",
        "sources",
        "verification_summary",
    ):
        assert key in provenance_lock, f"Missing key {key!r} in provenance.lock.json"

    git_res = _run_cmd(["git", "ls-files", "--error-unmatch", "data/provenance.lock.json"], cwd=repo_root)
    assert git_res.returncode == 0, "data/provenance.lock.json is not tracked by Git"


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f02_02_provenance_lock_records_383_expected_sources(
    provenance_lock: dict[str, Any],
) -> None:
    sources = provenance_lock["sources"]
    assert isinstance(sources, list)
    assert len(sources) == EXPECTED_SOURCES_COUNT

    by_path = {entry["rel_path"]: entry for entry in sources}
    assert len(by_path) == EXPECTED_SOURCES_COUNT

    primary = by_path["data/raw/hjorthjort/catechism-graph.json"]
    assert primary["sha256"] == HJORTHJORT_SHA256
    assert primary["role"] == "primary_structured_corpus"

    eng_pages = [p for p in by_path if p.startswith("data/raw/vatican_eng0015/")]
    assert len(eng_pages) == 375
    assert "data/raw/vatican_eng0015/_INDEX.HTM" in by_path

    lt_paths = [p for p in by_path if p.startswith("data/raw/vatican_lt/")]
    assert len(lt_paths) == 3
    for lt_path in lt_paths:
        assert by_path[lt_path]["verification_mode"] == "canonical_text_sha256"

    assert (
        "data/raw/vatican_2018/rc_con_cfaith_doc_20180801_catechismo-penadimorte_en.html"
        in by_path
    )
    assert (
        "data/raw/vatican_2018/rc_con_cfaith_doc_20180801_catechismo-penadimorte_la.html"
        in by_path
    )
    assert "data/raw/nossbigg/ccc.json" in by_path
    assert "data/raw/carteratate/catechism_corrections.json" in by_path


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f02_03_raw_files_match_locked_sha256_and_2865_nodes(
    repo_root: Path, provenance_lock: dict[str, Any]
) -> None:
    locked_paths: set[str] = set()
    for entry in provenance_lock["sources"]:
        rel = entry["rel_path"]
        locked_paths.add(rel)
        raw_file = repo_root / rel
        assert raw_file.is_file(), f"Missing raw source on disk: {rel}"
        raw_bytes = raw_file.read_bytes()
        assert len(raw_bytes) == entry["bytes"], f"Byte mismatch on {rel}"
        digest = hashlib.sha256(raw_bytes).hexdigest()
        assert digest == entry["sha256"], f"SHA-256 mismatch on {rel}"

    disk_raw = {
        p.relative_to(repo_root).as_posix()
        for p in (repo_root / "data" / "raw").rglob("*")
        if p.is_file()
    }
    assert disk_raw == locked_paths

    graph = json.loads(
        (repo_root / "data" / "raw" / "hjorthjort" / "catechism-graph.json").read_text(
            encoding="utf-8"
        )
    )
    assert len(graph["nodes"]) == EXPECTED_PARAGRAPH_COUNT


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f02_04_raw_dir_and_pdfs_gitignored_and_untracked(repo_root: Path) -> None:
    ign = _run_cmd(["git", "check-ignore", "-q", "data/raw/"], cwd=repo_root)
    assert ign.returncode == 0, "data/raw/ is not gitignored"

    ls_res = _run_cmd(["git", "ls-files"], cwd=repo_root)
    assert ls_res.returncode == 0
    tracked = [line.strip() for line in ls_res.stdout.splitlines() if line.strip()]
    assert not any(p.startswith("data/raw/") for p in tracked)
    assert not any(p.lower().endswith(".pdf") for p in tracked)


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f02_05_acquire_and_normalize_ast_and_help_cli(repo_root: Path) -> None:
    script = repo_root / "scripts" / "acquire_and_normalize.py"
    assert script.is_file()
    ast.parse(script.read_text(encoding="utf-8"), filename=str(script))

    res = _run_cmd([sys.executable, str(script), "--help"], cwd=repo_root)
    assert res.returncode == 0
    assert "--write-lock" in res.stdout
    assert "--force" in res.stdout


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f02_01_provenance_lock_sha256_format_bva(provenance_lock: dict[str, Any]) -> None:
    assert SHA256_RE.fullmatch(provenance_lock["normalized_output"]["sha256"]) is not None
    for entry in provenance_lock["sources"]:
        assert SHA256_RE.fullmatch(entry["sha256"]) is not None
        assert is_strict_int(entry["bytes"]) and entry["bytes"] > 0
        if "canonical_text_sha256" in entry:
            assert SHA256_RE.fullmatch(entry["canonical_text_sha256"]) is not None

    noss_hash = provenance_lock["verification_summary"]["latin_and_1997_witnesses"][
        "nossbigg_1997_2267_sha256"
    ]
    assert SHA256_RE.fullmatch(noss_hash) is not None

    for bad in ("a" * 63, "a" * 65, "A" * 64, "placeholder_hash_" + "0" * 47):
        assert SHA256_RE.fullmatch(bad) is None


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f02_02_staged_pdf_or_raw_fails_hygiene_gate(tmp_sandbox_repo: Path) -> None:
    (tmp_sandbox_repo / "dummy.pdf").write_bytes(b"%PDF-1.4\n")
    raw_dummy = tmp_sandbox_repo / "data" / "raw" / "dummy.json"
    raw_dummy.parent.mkdir(parents=True, exist_ok=True)
    raw_dummy.write_text("{}\n", encoding="utf-8")

    add_res = _run_cmd(["git", "add", "-f", "dummy.pdf", "data/raw/dummy.json"], cwd=tmp_sandbox_repo)
    assert add_res.returncode == 0, add_res.stderr

    res = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--hygiene-only"],
        cwd=tmp_sandbox_repo,
    )
    assert res.returncode == 1
    assert "COPYRIGHT/BUILD HYGIENE VIOLATION" in res.stdout
    assert "dummy.pdf" in res.stdout
    assert "data/raw/dummy.json" in res.stdout


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f02_03_provenance_lock_1997_and_2018_witness_metadata(
    provenance_lock: dict[str, Any],
) -> None:
    by_path = {s["rel_path"]: s for s in provenance_lock["sources"]}
    assert by_path["data/raw/nossbigg/ccc.json"]["role"] == "1997_editio_typica_baseline"
    assert (
        by_path["data/raw/vatican_2018/rc_con_cfaith_doc_20180801_catechismo-penadimorte_en.html"][
            "sha256"
        ]
        == CDF_2018_EN_SHA256
    )
    assert (
        by_path["data/raw/vatican_2018/rc_con_cfaith_doc_20180801_catechismo-penadimorte_la.html"][
            "sha256"
        ]
        == CDF_2018_LA_SHA256
    )

    witnesses = provenance_lock["verification_summary"]["latin_and_1997_witnesses"]
    assert witnesses["latin_2436_s1_verified"] is True
    assert witnesses["latin_2267_2018_verified"] is True
    assert witnesses["nossbigg_1997_2267_sha256"] == NOSSBIGG_2267_1997_SHA256


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f02_04_zero_copyright_dumps_in_scripts_or_tests(
    repo_root: Path, normalized_paragraphs: list[dict[str, Any]]
) -> None:
    norm_hashes = {rec["text_sha256"] for rec in normalized_paragraphs}
    joined_norm = "\x00".join(rec["text"] for rec in normalized_paragraphs)

    for folder in ("scripts", "tests"):
        for py_path in sorted((repo_root / folder).rglob("*.py")):
            raw = py_path.read_text(encoding="utf-8")
            assert not re.search(r'"ccc_id"\s*:\s*\d+.*"text"\s*:', raw), (
                f"Corpus JSONL dump pattern found in {py_path}"
            )
            tree = ast.parse(raw, filename=str(py_path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, str):
                    val = node.value.strip()
                    if not val:
                        continue
                    digest = hashlib.sha256(val.encode("utf-8")).hexdigest()
                    assert digest not in norm_hashes, (
                        f"Exact normalized paragraph hash match in {py_path}:{node.lineno}"
                    )
                    if len(val) >= 60:
                        assert val not in joined_norm, (
                            f"Verbatim normalized prose snippet in {py_path}:{node.lineno}"
                        )


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f02_05_empty_provenance_lock_fails_phase0_gate(tmp_sandbox_repo: Path) -> None:
    _seed_sandbox_phase0(tmp_sandbox_repo)
    (tmp_sandbox_repo / "data" / "provenance.lock.json").write_text("{}\n", encoding="utf-8")

    res = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--phase", "0"],
        cwd=tmp_sandbox_repo,
    )
    assert res.returncode == 1
    assert "data/provenance.lock.json is empty" in res.stdout


# ---------------------------------------------------------------------------
# F3: Deterministic Normalization & Provenance Lock (6 Tier 1 + 6 Tier 2)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f03_01_paragraphs_jsonl_gitignored_and_2865_bijection(
    repo_root: Path, normalized_paragraphs: list[dict[str, Any]]
) -> None:
    assert (repo_root / "data" / "normalized" / "paragraphs.jsonl").is_file()
    ign = _run_cmd(["git", "check-ignore", "-q", "data/normalized/"], cwd=repo_root)
    assert ign.returncode == 0

    assert len(normalized_paragraphs) == EXPECTED_PARAGRAPH_COUNT
    cids = [rec["ccc_id"] for rec in normalized_paragraphs]
    assert all(is_strict_int(cid) for cid in cids)
    assert set(cids) == set(range(1, EXPECTED_PARAGRAPH_COUNT + 1))


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f03_02_text_nfc_sha256_char_length_and_no_html(
    normalized_paragraphs: list[dict[str, Any]],
) -> None:
    html_artifact_re = re.compile(r"<(?:p|sup|a\s|br|li|span|/)|[<>]")
    curly_re = re.compile(r"[\u2018-\u201d]")

    for rec in normalized_paragraphs:
        text = rec["text"]
        assert isinstance(text, str)
        assert unicodedata.is_normalized("NFC", text), f"Non-NFC text at {rec['ccc_id']}"
        assert is_strict_int(rec["char_length"])
        assert rec["char_length"] == len(text) >= 1
        assert rec["text_sha256"] == hashlib.sha256(text.encode("utf-8")).hexdigest()
        assert html_artifact_re.search(text) is None, f"HTML artifact in {rec['ccc_id']}"
        assert curly_re.search(text) is None, f"Curly quote in {rec['ccc_id']}"
        assert "  " not in text, f"Double space in {rec['ccc_id']}"


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f03_03_prologue_and_four_pillar_monotonic_mapping(
    normalized_paragraphs: list[dict[str, Any]],
) -> None:
    prev_pillar = 1
    for rec in normalized_paragraphs:
        cid = rec["ccc_id"]
        pillar = rec["pillar"]
        h0 = rec["hierarchy_path"][0]
        assert pillar >= prev_pillar
        prev_pillar = pillar

        if cid <= 25:
            assert pillar == 1 and h0 == "Prologue"
        elif cid <= 1065:
            assert pillar == 1 and h0.startswith("Part 1")
        elif cid <= 1690:
            assert pillar == 2 and h0.startswith("Part 2")
        elif cid <= 2557:
            assert pillar == 3 and h0.startswith("Part 3")
        else:
            assert pillar == 4 and h0.startswith("Part 4")


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f03_04_in_brief_548_across_81_contiguous_blocks(
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    in_brief_ids = [
        cid for cid in range(1, EXPECTED_PARAGRAPH_COUNT + 1) if normalized_by_id[cid]["is_in_brief"]
    ]
    assert all(is_strict_bool(normalized_by_id[c]["is_in_brief"]) for c in range(1, 2866))
    assert len(in_brief_ids) == 548

    blocks: list[list[int]] = []
    for cid in in_brief_ids:
        if not blocks or cid != blocks[-1][1] + 1:
            blocks.append([cid, cid])
        else:
            blocks[-1][1] = cid

    assert len(blocks) == 81
    assert [261, 267] in blocks
    assert [2857, 2865] in blocks


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f03_05_cross_refs_and_4021_footnotes_integrity(
    normalized_paragraphs: list[dict[str, Any]], normalized_by_id: dict[int, dict[str, Any]]
) -> None:
    total_edges = 0
    paras_with_edges = 0
    total_footnotes = 0
    kind_counts = {"body": 0, "inline": 0, "heading": 0}

    for rec in normalized_paragraphs:
        cid = rec["ccc_id"]
        xrefs = rec["margin_cross_refs"]
        if xrefs:
            paras_with_edges += 1
        total_edges += len(xrefs)
        for target in xrefs:
            assert is_strict_int(target)
            assert 1 <= target <= EXPECTED_PARAGRAPH_COUNT
            assert target != cid

        for fn in rec["footnotes"]:
            assert tuple(sorted(fn.keys())) == ("footnote_num", "id", "kind", "raw_ref")
            assert is_strict_int(fn["footnote_num"]) and fn["footnote_num"] >= 1
            assert isinstance(fn["raw_ref"], str) and fn["raw_ref"].strip() != ""
            assert fn["kind"] in kind_counts
            kind_counts[fn["kind"]] += 1
            total_footnotes += 1

    assert total_edges == 3314
    assert paras_with_edges == 1841
    assert total_footnotes == 4021
    assert kind_counts == {"body": 3710, "inline": 215, "heading": 96}

    rec232 = normalized_by_id[232]
    assert "54Mt" not in rec232["text"]
    assert len(rec232["footnotes"]) == 2


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f03_06_known_textual_edge_cases_without_prose(
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    rec2267 = normalized_by_id[2267]
    assert "2018" in (rec2267["edition_note"] or "")
    assert rec2267["text"].count('"') == 2
    assert 2306 in rec2267["margin_cross_refs"]
    assert rec2267["char_length"] == 933

    rec2436 = normalized_by_id[2436]
    assert rec2436["char_length"] >= 250
    assert "\n\n" in rec2436["text"]

    rec2076 = normalized_by_id[2076]
    rec2077 = normalized_by_id[2077]
    assert rec2076["char_length"] == 91
    assert rec2077["char_length"] == 172
    assert not rec2076["text"].rstrip().endswith("2077")
    assert rec2076["text_sha256"] != rec2077["text_sha256"]

    rec1786 = normalized_by_id[1786]
    rec1799 = normalized_by_id[1799]
    assert rec1786["is_in_brief"] is False
    assert rec1799["is_in_brief"] is True
    assert rec1786["text_sha256"] == rec1799["text_sha256"]


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f03_01_ccc_id_pillar_and_hierarchy_boundaries(
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    expected = {
        1: (1, "Prologue"),
        25: (1, "Prologue"),
        26: (1, "Part 1"),
        1065: (1, "Part 1"),
        1066: (2, "Part 2"),
        1690: (2, "Part 2"),
        1691: (3, "Part 3"),
        2557: (3, "Part 3"),
        2558: (4, "Part 4"),
        2865: (4, "Part 4"),
    }
    for cid, (exp_pillar, exp_h0_prefix) in expected.items():
        rec = normalized_by_id[cid]
        assert rec["pillar"] == exp_pillar
        assert rec["hierarchy_path"][0].startswith(exp_h0_prefix)

    assert normalized_by_id[25]["hierarchy_path"][0] != normalized_by_id[26]["hierarchy_path"][0]
    assert normalized_by_id[1065]["pillar"] == 1 and normalized_by_id[1066]["pillar"] == 2
    assert normalized_by_id[1690]["pillar"] == 2 and normalized_by_id[1691]["pillar"] == 3
    assert normalized_by_id[2557]["pillar"] == 3 and normalized_by_id[2558]["pillar"] == 4


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f03_02_char_length_min_and_no_whitespace_only(
    normalized_paragraphs: list[dict[str, Any]],
) -> None:
    lengths = [rec["char_length"] for rec in normalized_paragraphs]
    assert min(lengths) == 42
    for rec in normalized_paragraphs:
        assert rec["text"].strip() != ""
        assert rec["text"] == rec["text"].strip()


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f03_03_provenance_lock_normalized_output_matches_disk(
    repo_root: Path,
    provenance_lock: dict[str, Any],
    normalized_paragraphs: list[dict[str, Any]],
) -> None:
    norm_path = repo_root / "data" / "normalized" / "paragraphs.jsonl"
    norm_bytes = norm_path.read_bytes()
    locked_out = provenance_lock["normalized_output"]

    assert locked_out["paragraph_count"] == len(normalized_paragraphs) == EXPECTED_PARAGRAPH_COUNT
    assert len(norm_bytes) == locked_out["bytes"]
    assert hashlib.sha256(norm_bytes).hexdigest() == locked_out["sha256"]


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f03_04_unicode_nfc_negative_nfd_probe(
    normalized_paragraphs: list[dict[str, Any]],
) -> None:
    assert all(unicodedata.is_normalized("NFC", rec["text"]) for rec in normalized_paragraphs)

    nfd_sample = unicodedata.normalize("NFD", "café")
    assert not unicodedata.is_normalized("NFC", nfd_sample)

    accented = [
        rec["text"]
        for rec in normalized_paragraphs
        if unicodedata.normalize("NFD", rec["text"]) != rec["text"]
    ]
    assert len(accented) >= 1
    assert all(
        not unicodedata.is_normalized("NFC", unicodedata.normalize("NFD", txt)) for txt in accented
    )


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f03_05_no_self_loops_or_out_of_range_refs(
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    out_edges = 0
    in_edges = 0
    for cid, rec in normalized_by_id.items():
        assert cid not in rec["margin_cross_refs"]
        assert cid not in rec["incoming_cross_refs"]
        for ref in rec["margin_cross_refs"]:
            assert is_strict_int(ref) and 1 <= ref <= EXPECTED_PARAGRAPH_COUNT
        for ref in rec["incoming_cross_refs"]:
            assert is_strict_int(ref) and 1 <= ref <= EXPECTED_PARAGRAPH_COUNT
        out_edges += len(rec["margin_cross_refs"])
        in_edges += len(rec["incoming_cross_refs"])

    assert out_edges == in_edges == 3314


@pytest.mark.tier2
@pytest.mark.phase(0)
def test_t2_f03_06_footnote_boundary_1061_to_1065(
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    assert normalized_by_id[1062]["footnotes"] == []
    expected_nums = {
        1061: [646],
        1063: [647, 648],
        1064: [649],
        1065: [650, 651, 652],
    }
    observed_seq: list[int] = []
    for cid, nums in expected_nums.items():
        fns = normalized_by_id[cid]["footnotes"]
        assert [fn["footnote_num"] for fn in fns] == nums
        for fn in fns:
            assert fn["kind"] == "body"
            assert isinstance(fn["raw_ref"], str) and fn["raw_ref"].strip() != ""
        observed_seq.extend(nums)
    assert observed_seq == [646, 647, 648, 649, 650, 651, 652]


# ---------------------------------------------------------------------------
# F4: Blueprint Docs & Gate 0 (5 Tier 1 + 5 Tier 2)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f04_01_blueprint_docs_exist_and_substantive(repo_root: Path) -> None:
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        doc_path = repo_root / doc
        assert doc_path.is_file(), f"Missing {doc}"
        assert doc_path.stat().st_size >= 1000, f"{doc} is too small"


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f04_02_architecture_documents_sources_toolchain_prologue(repo_root: Path) -> None:
    arch = (repo_root / "ARCHITECTURE.md").read_text(encoding="utf-8")
    assert "hjorthjort/catechism-graph.json" in arch
    assert "vatican" in arch.lower()
    assert "leanprover/lean4:v4.36.0" in arch
    assert "Prologue" in arch
    assert "pillar = 1" in arch


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f04_03_state_json_phase0_verified_and_metrics(state_data: dict[str, Any]) -> None:
    p0 = state_data["phases"]["phase_0_corpus_and_provenance"]
    assert p0["status"] == "verified"
    assert isinstance(p0["verified_at"], str) and p0["verified_at"].strip() != ""
    norm_metric = state_data["metrics"]["normalized_paragraphs"]
    assert is_strict_int(norm_metric) and norm_metric == EXPECTED_PARAGRAPH_COUNT


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f04_04_verify_gate_hygiene_only_passes(repo_root: Path) -> None:
    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--hygiene-only"], cwd=repo_root)
    assert res.returncode == 0, res.stdout + res.stderr
    assert "[GATE PASSED — HYGIENE-ONLY]" in res.stdout


@pytest.mark.tier1
@pytest.mark.phase(0)
def test_t1_f04_05_verify_gate_phase0_passes(repo_root: Path) -> None:
    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--phase", "0"], cwd=repo_root)
    assert res.returncode == 0, res.stdout + res.stderr
    assert "[GATE PASSED — PHASE 0]" in res.stdout


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f04_01_missing_reproduce_md_fails_phase0_gate(tmp_sandbox_repo: Path) -> None:
    _seed_sandbox_phase0(tmp_sandbox_repo)
    (tmp_sandbox_repo / "REPRODUCE.md").unlink()

    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--phase", "0"], cwd=tmp_sandbox_repo)
    assert res.returncode == 1
    assert "REPRODUCE.md" in res.stdout


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f04_02_empty_normalized_dir_fails_phase0_gate(tmp_sandbox_repo: Path) -> None:
    _seed_sandbox_phase0(tmp_sandbox_repo)
    (tmp_sandbox_repo / "data" / "normalized" / "paragraphs.jsonl").unlink()

    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--phase", "0"], cwd=tmp_sandbox_repo)
    assert res.returncode == 1
    assert "data/normalized/" in res.stdout


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f04_03_verify_gate_no_args_exits_2(repo_root: Path) -> None:
    res = _run_cmd([sys.executable, "scripts/verify_gate.py"], cwd=repo_root)
    assert res.returncode == 2
    assert "Specify either --phase <0..4> or --hygiene-only" in res.stderr


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f04_04_verify_gate_invalid_phase_exits_2(repo_root: Path) -> None:
    for bad_phase in ("5", "-1"):
        res = _run_cmd(
            [sys.executable, "scripts/verify_gate.py", "--phase", bad_phase],
            cwd=repo_root,
        )
        assert res.returncode == 2
        assert "invalid choice" in res.stderr


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f04_05_tracked_olean_or_normalized_fails_phase0_gate(tmp_sandbox_repo: Path) -> None:
    _seed_sandbox_phase0(tmp_sandbox_repo)
    olean_file = tmp_sandbox_repo / "FormalCCC" / "Test.olean"
    olean_file.parent.mkdir(parents=True, exist_ok=True)
    olean_file.write_bytes(b"OLEAN")

    add_res = _run_cmd(
        ["git", "add", "-f", "FormalCCC/Test.olean", "data/normalized/paragraphs.jsonl"],
        cwd=tmp_sandbox_repo,
    )
    assert add_res.returncode == 0, add_res.stderr

    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--phase", "0"], cwd=tmp_sandbox_repo)
    assert res.returncode == 1
    assert "COPYRIGHT/BUILD HYGIENE VIOLATION" in res.stdout
    assert "FormalCCC/Test.olean" in res.stdout
    assert "data/normalized/paragraphs.jsonl" in res.stdout
