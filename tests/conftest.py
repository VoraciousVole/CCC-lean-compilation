"""Shared pytest configuration, phase-gating hooks, and opaque-box fixtures."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest
from jsonschema import Draft202012Validator

REPO_ROOT = Path(__file__).resolve().parent.parent

PHASE_KEYS: tuple[str, ...] = (
    "phase_0_corpus_and_provenance",
    "phase_1_structural_graph_and_registers",
    "phase_2_vertical_calibration_pilots",
    "phase_3_full_corpus_pillar_formalization",
    "phase_4_global_coherence_and_audit_report",
)

VALID_REGISTERS: frozenset[str] = frozenset(
    {"R1_ONTOLOGY", "R2_SACRAMENTAL", "R3_DEONTIC", "R4_PASTORAL"}
)


def is_strict_int(value: Any) -> bool:
    """Return True iff value is an int and NOT a bool (avoids Python's bool-is-int trap)."""
    return type(value) is int


def is_strict_bool(value: Any) -> bool:
    """Return True iff value is strictly a bool."""
    return type(value) is bool


def compute_verified_phase(state: dict[str, Any]) -> int:
    """Return highest contiguous verified phase (0..4), or -1 if none is verified."""
    if not isinstance(state, dict):
        return -1
    phases = state.get("phases")
    if not isinstance(phases, dict):
        return -1

    highest = -1
    for idx, key in enumerate(PHASE_KEYS):
        entry = phases.get(key)
        if isinstance(entry, dict) and entry.get("status") == "verified":
            highest = idx
        else:
            break
    return highest


def load_state_dict(repo_path: Path = REPO_ROOT) -> dict[str, Any]:
    """Load STATE.json from disk, returning {} if absent."""
    state_path = repo_path / "STATE.json"
    if not state_path.is_file():
        return {}
    return json.loads(state_path.read_text(encoding="utf-8"))


def resolve_effective_phase(config: pytest.Config, state: dict[str, Any] | None = None) -> int:
    """Resolve effective phase from --target-phase > CCC_TARGET_PHASE > STATE.json."""
    cli_phase = config.getoption("--target-phase")
    if cli_phase is not None:
        return int(cli_phase)

    env_val = os.environ.get("CCC_TARGET_PHASE")
    if env_val is not None and env_val.strip() != "":
        try:
            parsed = int(env_val.strip())
        except ValueError as exc:
            raise pytest.UsageError(
                f"Invalid CCC_TARGET_PHASE={env_val!r}; expected integer in -1..4."
            ) from exc
        if parsed not in (-1, 0, 1, 2, 3, 4):
            raise pytest.UsageError(
                f"Invalid CCC_TARGET_PHASE={parsed}; expected integer in -1..4."
            )
        return parsed

    state_obj = state if state is not None else load_state_dict(REPO_ROOT)
    return compute_verified_phase(state_obj)


def _is_serialized_build_enabled(config: pytest.Config) -> bool:
    return bool(config.getoption("--run-build")) or os.environ.get("CCC_RUN_SERIALIZED_BUILD") == "1"


def pytest_addoption(parser: pytest.Parser) -> None:
    parser.addoption(
        "--target-phase",
        action="store",
        type=int,
        default=None,
        choices=[0, 1, 2, 3, 4],
        help="Override verified phase from STATE.json when evaluating @pytest.mark.phase(N).",
    )
    parser.addoption(
        "--run-build",
        action="store_true",
        default=False,
        help="Enable @pytest.mark.serialized_build tests (lake build / verify_gate --phase >= 2).",
    )


def pytest_runtest_setup(item: pytest.Item) -> None:
    own_marker_names = {m.name for m in item.own_markers}
    always_marker = item.get_closest_marker("always")
    phase_marker = item.get_closest_marker("phase")

    # Apply @pytest.mark.phase(N) unless an explicit @pytest.mark.always is on the item itself
    # without an explicit item-level phase marker.
    if phase_marker is not None and not (always_marker is not None and "phase" not in own_marker_names):
        if phase_marker.args:
            req_phase = phase_marker.args[0]
        elif "n" in phase_marker.kwargs:
            req_phase = phase_marker.kwargs["n"]
        else:
            raise pytest.UsageError("@pytest.mark.phase requires phase number argument (e.g. phase(0)).")

        if type(req_phase) is not int:
            raise pytest.UsageError(
                f"@pytest.mark.phase expects an int argument, got {req_phase!r}"
            )

        cached_phase = getattr(item.config, "_ccc_effective_phase", None)
        if cached_phase is None:
            cached_phase = resolve_effective_phase(item.config)
            setattr(item.config, "_ccc_effective_phase", cached_phase)

        if cached_phase < req_phase:
            pytest.skip(
                f"Requires phase >= {req_phase} (effective_phase={cached_phase}); "
                f"pass --target-phase {req_phase} to force execution."
            )

    if item.get_closest_marker("serialized_build") is not None:
        if not _is_serialized_build_enabled(item.config):
            pytest.skip(
                "Requires --run-build or CCC_RUN_SERIALIZED_BUILD=1 (serialized lake build guard)."
            )


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return REPO_ROOT


@pytest.fixture(scope="function")
def state_data(repo_root: Path) -> dict[str, Any]:
    state_path = repo_root / "STATE.json"
    if not state_path.is_file():
        pytest.fail(f"Missing STATE.json at {state_path}")
    return json.loads(state_path.read_text(encoding="utf-8"))


@pytest.fixture(scope="session")
def effective_phase(pytestconfig: pytest.Config) -> int:
    cached = getattr(pytestconfig, "_ccc_effective_phase", None)
    if cached is not None:
        return int(cached)
    val = resolve_effective_phase(pytestconfig)
    setattr(pytestconfig, "_ccc_effective_phase", val)
    return val


@pytest.fixture(scope="session")
def run_serialized_build(pytestconfig: pytest.Config) -> bool:
    return _is_serialized_build_enabled(pytestconfig)


@pytest.fixture(scope="session")
def provenance_lock(repo_root: Path) -> dict[str, Any]:
    lock_path = repo_root / "data" / "provenance.lock.json"
    if not lock_path.is_file():
        pytest.fail(f"Missing data/provenance.lock.json at {lock_path}")
    return json.loads(lock_path.read_text(encoding="utf-8"))


@pytest.fixture(scope="session")
def normalized_paragraphs(repo_root: Path) -> list[dict[str, Any]]:
    jsonl_path = repo_root / "data" / "normalized" / "paragraphs.jsonl"
    if not jsonl_path.is_file():
        pytest.fail(f"Missing normalized corpus at {jsonl_path}")
    records: list[dict[str, Any]] = []
    with jsonl_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            stripped = line.strip()
            if stripped:
                records.append(json.loads(stripped))
    return records


@pytest.fixture(scope="session")
def normalized_by_id(normalized_paragraphs: list[dict[str, Any]]) -> dict[int, dict[str, Any]]:
    mapping: dict[int, dict[str, Any]] = {}
    for rec in normalized_paragraphs:
        cid = rec.get("ccc_id")
        if is_strict_int(cid):
            mapping[cid] = rec
    return mapping


@pytest.fixture(scope="session")
def corpus_schema(repo_root: Path) -> dict[str, Any]:
    schema_path = repo_root / "schemas" / "corpus_and_provenance.schema.json"
    if not schema_path.is_file():
        pytest.fail(f"Missing schema at {schema_path}")
    return json.loads(schema_path.read_text(encoding="utf-8"))


@pytest.fixture(scope="session")
def corpus_validator(corpus_schema: dict[str, Any]) -> Draft202012Validator:
    Draft202012Validator.check_schema(corpus_schema)
    return Draft202012Validator(corpus_schema)


@pytest.fixture(scope="session")
def structural_index(repo_root: Path) -> dict[str, Any]:
    idx_path = repo_root / "data" / "graph" / "structural_index.json"
    if not idx_path.is_file():
        pytest.fail(f"Missing Phase 1 artifact data/graph/structural_index.json at {idx_path}")
    return json.loads(idx_path.read_text(encoding="utf-8"))


@pytest.fixture(scope="session")
def structural_by_id(structural_index: dict[str, Any]) -> dict[int, dict[str, Any]]:
    mapping: dict[int, dict[str, Any]] = {}
    for node in structural_index.get("paragraphs", []):
        cid = node.get("ccc_id")
        if is_strict_int(cid):
            mapping[cid] = node
    return mapping


@pytest.fixture(scope="function")
def all_lean_files(repo_root: Path) -> list[Path]:
    """Return sorted root FormalCCC.lean (if present) plus all FormalCCC/**/*.lean files."""
    files: list[Path] = []
    root_lean = repo_root / "FormalCCC.lean"
    if root_lean.is_file():
        files.append(root_lean)
    formal_dir = repo_root / "FormalCCC"
    if formal_dir.is_dir():
        files.extend(sorted(formal_dir.rglob("*.lean"), key=lambda p: p.as_posix()))
    return files


@pytest.fixture(scope="function")
def formal_tree_lean_files(repo_root: Path) -> list[Path]:
    """Return sorted FormalCCC/**/*.lean files (exact scope scanned by verify_gate.py)."""
    formal_dir = repo_root / "FormalCCC"
    if not formal_dir.is_dir():
        return []
    return sorted(formal_dir.rglob("*.lean"), key=lambda p: p.as_posix())


def _build_base_structural_doc() -> dict[str, Any]:
    """Construct a synthetic, copyright-free 2,865-node schema-valid structural_index doc."""
    paragraphs: list[dict[str, Any]] = []
    for cid in range(1, 2866):
        if cid <= 1065:
            pillar = 1
            register = "R1_ONTOLOGY"
        elif cid <= 1690:
            pillar = 2
            register = "R2_SACRAMENTAL"
        elif cid <= 2557:
            pillar = 3
            register = "R3_DEONTIC"
        else:
            pillar = 4
            register = "R4_PASTORAL"

        hpath = ["Prologue"] if cid <= 25 else [f"Part {pillar}"]
        node: dict[str, Any] = {
            "ccc_id": cid,
            "pillar": pillar,
            "hierarchy_path": hpath,
            "is_in_brief": False,
            "text_sha256": f"{cid:064x}",
            "char_length": 100,
            "margin_cross_refs": [2] if cid == 1 else [],
            "footnotes": (
                [{"footnote_num": 1, "raw_ref": "Synth Ref 1", "category": "SCRIPTURE"}]
                if cid == 1
                else []
            ),
            "primary_register": register,
        }
        paragraphs.append(node)

    return {
        "schema_version": "1.0.0",
        "edition": "Synthetic schema BVA fixture (no corpus text)",
        "paragraph_count": 2865,
        "paragraphs": paragraphs,
    }


def _clone_structural_doc(doc: dict[str, Any]) -> dict[str, Any]:
    """Fast structural clone of the cached 2,865-node document for isolated BVA mutations."""
    cloned_nodes: list[dict[str, Any]] = []
    for node in doc["paragraphs"]:
        cloned = dict(node)
        cloned["hierarchy_path"] = list(node["hierarchy_path"])
        cloned["margin_cross_refs"] = list(node["margin_cross_refs"])
        cloned["footnotes"] = [dict(fn) for fn in node["footnotes"]]
        if "secondary_registers" in node:
            cloned["secondary_registers"] = list(node["secondary_registers"])
        if "summarizes_body_ids" in node:
            cloned["summarizes_body_ids"] = list(node["summarizes_body_ids"])
        if "summarized_by_in_brief_ids" in node:
            cloned["summarized_by_in_brief_ids"] = list(node["summarized_by_in_brief_ids"])
        cloned_nodes.append(cloned)
    out = dict(doc)
    out["paragraphs"] = cloned_nodes
    return out


@pytest.fixture(scope="session")
def _cached_base_structural_doc() -> dict[str, Any]:
    return _build_base_structural_doc()


@pytest.fixture(scope="function")
def valid_base_structural_doc(_cached_base_structural_doc: dict[str, Any]) -> dict[str, Any]:
    """Return a fresh mutable copy of a valid 2,865-node schema document."""
    return _clone_structural_doc(_cached_base_structural_doc)


@pytest.fixture(scope="function")
def tmp_sandbox_repo(tmp_path: Path, repo_root: Path) -> Path:
    """Create an isolated temporary Git repo with verify_gate.py and .gitignore."""
    sandbox = tmp_path / "sandbox_repo"
    scripts_dir = sandbox / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)

    src_gate = repo_root / "scripts" / "verify_gate.py"
    src_gitignore = repo_root / ".gitignore"
    if not src_gate.is_file():
        pytest.fail(f"Missing verify_gate.py at {src_gate}")
    if not src_gitignore.is_file():
        pytest.fail(f"Missing .gitignore at {src_gitignore}")

    shutil.copy2(src_gate, scripts_dir / "verify_gate.py")
    shutil.copy2(src_gitignore, sandbox / ".gitignore")

    def _git(*args: str) -> None:
        res = subprocess.run(
            ["git", *args],
            cwd=sandbox,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            raise RuntimeError(f"git {' '.join(args)} failed: {res.stderr.strip()}")

    _git("init")
    _git("config", "user.name", "CCC Audit Test")
    _git("config", "user.email", "ccc-test@example.invalid")
    _git("config", "commit.gpgsign", "false")
    _git("add", ".gitignore", "scripts/verify_gate.py")
    _git("commit", "-m", "chore: init sandbox")

    return sandbox
