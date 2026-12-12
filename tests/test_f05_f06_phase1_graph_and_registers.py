"""Opaque-box E2E tests for Phase 1 (Features F5-F6: 4-Register Graph, Schema & Structure/)."""

from __future__ import annotations

import copy
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import networkx as nx
import pytest
from jsonschema import Draft202012Validator

from conftest import VALID_REGISTERS, is_strict_bool, is_strict_int
from helpers import (
    find_char_literal_double_quote_hazards,
    find_forbidden_tokens,
    parse_provenance_tags,
    strip_lean_comments_and_strings_safe,
)

VALID_FOOTNOTE_CATEGORIES = frozenset(
    {"SCRIPTURE", "COUNCIL", "PAPAL", "PATRISTIC", "CANON_LAW", "LITURGICAL", "OTHER"}
)
LEAN_NAMESPACE_RE = re.compile(r"^FormalCCC(\.[A-Za-z_][A-Za-z0-9_]*)+$")
EXPECTED_PARAGRAPH_COUNT = 2865


def _run_cmd(args: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=False)


def _seed_sandbox_phase0_for_phase1(sandbox: Path, structural_doc: dict[str, Any]) -> None:
    """Populate Phase 0 prerequisites and structural_index.json in tmp_sandbox_repo."""
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        (sandbox / doc).write_text(f"# {doc}\n", encoding="utf-8")
    data_dir = sandbox / "data"
    norm_dir = data_dir / "normalized"
    graph_dir = data_dir / "graph"
    norm_dir.mkdir(parents=True, exist_ok=True)
    graph_dir.mkdir(parents=True, exist_ok=True)
    (data_dir / "provenance.lock.json").write_text('{"schema_version": "1.0.0"}\n', encoding="utf-8")
    (norm_dir / "paragraphs.jsonl").write_text('{"ccc_id": 1}\n', encoding="utf-8")
    (graph_dir / "structural_index.json").write_text(
        json.dumps(structural_doc), encoding="utf-8"
    )


_ANALYTICS_SUMMARY_SUBDICTS = frozenset(
    {"summary", "metrics", "stats", "global", "global_summary", "integrity_checks", "dag", "graph"}
)
_ANALYTICS_BREAKDOWN_SKIP = frozenset(
    {
        "per_pillar",
        "pillars",
        "by_pillar",
        "per_register",
        "registers",
        "by_register",
        "sccs",
        "strongly_connected_components",
        "nontrivial_sccs",
        "clusters",
        "components",
    }
)


def _collect_analytics_scalars(obj: Any, out: list[tuple[str, Any]]) -> None:
    """Collect top-level and summary subdict (lowercase_key, value) pairs from sibling JSON analytics."""
    if not isinstance(obj, dict):
        return
    for raw_k, v in obj.items():
        lk = str(raw_k).lower()
        if lk in _ANALYTICS_BREAKDOWN_SKIP or lk.startswith("top_"):
            if lk in {"sccs", "strongly_connected_components", "nontrivial_sccs"} and isinstance(v, list):
                out.append((lk, v))
            continue
        out.append((lk, v))
        if isinstance(v, dict) and lk in _ANALYTICS_SUMMARY_SUBDICTS:
            _collect_analytics_scalars(v, out)


# ---------------------------------------------------------------------------
# F5: 2,865-Paragraph 4-Register & Footnote Classification (6 Tier 1 + 6 Tier 2)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f05_01_structural_index_classifies_all_2865_paragraphs(
    structural_index: dict[str, Any], structural_by_id: dict[int, dict[str, Any]]
) -> None:
    assert structural_index["paragraph_count"] == EXPECTED_PARAGRAPH_COUNT
    assert len(structural_index["paragraphs"]) == EXPECTED_PARAGRAPH_COUNT
    assert set(structural_by_id.keys()) == set(range(1, EXPECTED_PARAGRAPH_COUNT + 1))

    for cid, node in structural_by_id.items():
        assert node["primary_register"] in VALID_REGISTERS, f"Invalid register at {cid}"


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f05_02_all_four_registers_populated_and_pillar_correlated(
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    global_counts = Counter(n["primary_register"] for n in structural_by_id.values())
    for reg in VALID_REGISTERS:
        assert global_counts[reg] > 0, f"Register {reg} has zero global entries"

    p1 = Counter(structural_by_id[c]["primary_register"] for c in range(26, 1066))
    p2 = Counter(structural_by_id[c]["primary_register"] for c in range(1066, 1691))
    p3 = Counter(structural_by_id[c]["primary_register"] for c in range(1691, 2558))
    p4 = Counter(structural_by_id[c]["primary_register"] for c in range(2558, 2866))

    assert p1["R1_ONTOLOGY"] > p1["R2_SACRAMENTAL"] and p1["R1_ONTOLOGY"] > p1["R3_DEONTIC"]
    assert p2["R2_SACRAMENTAL"] == max(p2.values())
    assert p3["R3_DEONTIC"] == max(p3.values())
    assert p4["R4_PASTORAL"] == max(p4.values())


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f05_03_footnote_categories_valid_and_populated(
    structural_index: dict[str, Any],
) -> None:
    total_footnotes = 0
    seen_categories: set[str] = set()

    for node in structural_index["paragraphs"]:
        for fn in node["footnotes"]:
            assert is_strict_int(fn["footnote_num"]) and fn["footnote_num"] >= 1
            assert isinstance(fn["raw_ref"], str) and fn["raw_ref"].strip() != ""
            cat = fn["category"]
            assert cat in VALID_FOOTNOTE_CATEGORIES, f"Unknown category {cat!r} on {node['ccc_id']}"
            seen_categories.add(cat)
            total_footnotes += 1

    assert total_footnotes == 4021
    assert len(seen_categories) >= 6


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f05_04_in_brief_bidirectional_links_symmetric(
    structural_by_id: dict[int, dict[str, Any]],
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    in_brief_ids = {cid for cid, n in structural_by_id.items() if n["is_in_brief"] is True}
    expected_ib_ids = {cid for cid, r in normalized_by_id.items() if r["is_in_brief"] is True}
    assert len(in_brief_ids) == 548
    assert in_brief_ids == expected_ib_ids

    expected_inverse: dict[int, set[int]] = {}
    for ib_id in in_brief_ids:
        body_ids = structural_by_id[ib_id].get("summarizes_body_ids", [])
        assert len(body_ids) >= 1, f"In Brief {ib_id} missing summarizes_body_ids"
        for bid in body_ids:
            assert is_strict_int(bid) and 1 <= bid <= EXPECTED_PARAGRAPH_COUNT
            assert not structural_by_id[bid]["is_in_brief"], (
                f"In Brief {ib_id} summarizes another In Brief node {bid}"
            )
            expected_inverse.setdefault(bid, set()).add(ib_id)

    for cid, node in structural_by_id.items():
        actual_inv = set(node.get("summarized_by_in_brief_ids", []))
        assert actual_inv == expected_inverse.get(cid, set()), (
            f"Asymmetric In Brief inverse links at {cid}"
        )


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f05_05_structural_index_matches_normalized_paragraphs(
    structural_by_id: dict[int, dict[str, Any]],
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    for cid in range(1, EXPECTED_PARAGRAPH_COUNT + 1):
        s = structural_by_id[cid]
        n = normalized_by_id[cid]
        assert s["text_sha256"] == n["text_sha256"]
        assert s["char_length"] == n["char_length"]
        assert s["pillar"] == n["pillar"]
        assert s["is_in_brief"] == n["is_in_brief"]
        assert s["margin_cross_refs"] == n["margin_cross_refs"]
        assert s["hierarchy_path"] == n["hierarchy_path"]
        assert [(f["footnote_num"], f["raw_ref"]) for f in s["footnotes"]] == [
            (f["footnote_num"], f["raw_ref"]) for f in n["footnotes"]
        ]


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f05_06_state_json_records_phase1_verified(state_data: dict[str, Any]) -> None:
    p1 = state_data["phases"]["phase_1_structural_graph_and_registers"]
    assert p1["status"] == "verified"
    assert isinstance(p1["verified_at"], str) and p1["verified_at"].strip() != ""
    classified = state_data["metrics"]["classified_paragraphs"]
    assert is_strict_int(classified) and classified == EXPECTED_PARAGRAPH_COUNT


@pytest.mark.tier2
@pytest.mark.phase(1)
def test_t2_f05_01_no_unknown_or_duplicate_registers(
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    for cid, node in structural_by_id.items():
        prim = node["primary_register"]
        assert prim in VALID_REGISTERS
        sec = node.get("secondary_registers", [])
        assert all(r in VALID_REGISTERS for r in sec), f"Unknown secondary register at {cid}"
        assert len(sec) == len(set(sec)), f"Duplicate secondary registers at {cid}"
        assert prim not in sec, f"Primary register duplicated in secondary_registers at {cid}"


@pytest.mark.tier2
@pytest.mark.phase(1)
def test_t2_f05_02_strict_int_and_bool_types_no_bool_trap(
    structural_index: dict[str, Any],
) -> None:
    assert is_strict_int(structural_index["paragraph_count"])
    for node in structural_index["paragraphs"]:
        assert is_strict_int(node["ccc_id"])
        assert is_strict_int(node["pillar"])
        assert is_strict_int(node["char_length"])
        assert is_strict_bool(node["is_in_brief"])
        assert all(is_strict_int(r) for r in node["margin_cross_refs"])
        assert all(is_strict_int(fn["footnote_num"]) for fn in node["footnotes"])


@pytest.mark.tier2
@pytest.mark.phase(1)
def test_t2_f05_03_invalid_primary_register_fails_phase1_gate(
    tmp_sandbox_repo: Path, structural_index: dict[str, Any]
) -> None:
    mutated = copy.deepcopy(structural_index)
    mutated["paragraphs"][0]["primary_register"] = "R5_INVALID"
    _seed_sandbox_phase0_for_phase1(tmp_sandbox_repo, mutated)

    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--phase", "1"], cwd=tmp_sandbox_repo)
    assert res.returncode == 1
    assert "invalid primary_register: R5_INVALID" in res.stdout


@pytest.mark.tier2
@pytest.mark.phase(1)
def test_t2_f05_04_missing_or_duplicate_ccc_id_fails_phase1_gate(
    tmp_sandbox_repo: Path, structural_index: dict[str, Any]
) -> None:
    missing_doc = copy.deepcopy(structural_index)
    missing_doc["paragraphs"] = [
        p for p in missing_doc["paragraphs"] if p["ccc_id"] != 2865
    ]
    _seed_sandbox_phase0_for_phase1(tmp_sandbox_repo, missing_doc)
    res_miss = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--phase", "1"], cwd=tmp_sandbox_repo
    )
    assert res_miss.returncode == 1
    assert "Incomplete paragraph coverage" in res_miss.stdout
    assert "2865" in res_miss.stdout

    dup_doc = copy.deepcopy(structural_index)
    dup_doc["paragraphs"][-1]["ccc_id"] = 1
    _seed_sandbox_phase0_for_phase1(tmp_sandbox_repo, dup_doc)
    res_dup = _run_cmd(
        [sys.executable, "scripts/verify_gate.py", "--phase", "1"], cwd=tmp_sandbox_repo
    )
    assert res_dup.returncode == 1
    assert "Duplicate ccc_id in structural_index.json: 1" in res_dup.stdout


@pytest.mark.tier2
@pytest.mark.phase(1)
def test_t2_f05_05_in_brief_cycle_and_role_guards(
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    for cid, node in structural_by_id.items():
        s_body = node.get("summarizes_body_ids", [])
        s_ib = node.get("summarized_by_in_brief_ids", [])
        assert cid not in s_body
        assert cid not in s_ib
        if not node["is_in_brief"]:
            assert s_body == [], f"Body paragraph {cid} must not populate summarizes_body_ids"
        else:
            assert s_ib == [], f"In Brief paragraph {cid} must not populate summarized_by_in_brief_ids"


@pytest.mark.tier2
@pytest.mark.phase(1)
def test_t2_f05_06_spot_check_domain_register_assignments(
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    for cid in (253, 254, 255):
        assert structural_by_id[cid]["primary_register"] == "R1_ONTOLOGY"

    for cid in (1239, 1240, 1256, 1278):
        assert structural_by_id[cid]["primary_register"] == "R2_SACRAMENTAL"
    baptism_r2_count = sum(
        1 for cid in range(1213, 1285) if structural_by_id[cid]["primary_register"] == "R2_SACRAMENTAL"
    )
    assert baptism_r2_count >= 35

    for cid in range(1750, 1757):
        assert structural_by_id[cid]["primary_register"] == "R3_DEONTIC"


# ---------------------------------------------------------------------------
# F6: Schema-Valid Citation DAG, Centrality & Lean Structure/ (6 T1 + 7 T2)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f06_01_structural_index_validates_draft202012_schema(
    structural_index: dict[str, Any], corpus_validator: Draft202012Validator
) -> None:
    errors = list(corpus_validator.iter_errors(structural_index))
    summary = [(err.validator, list(err.path)) for err in errors[:10]]
    assert errors == [], f"Schema validation errors: {summary}"


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f06_02_sibling_analytics_files_valid_and_no_pollution(
    repo_root: Path, structural_index: dict[str, Any]
) -> None:
    assert set(structural_index.keys()) == {
        "schema_version",
        "edition",
        "paragraph_count",
        "paragraphs",
    }

    graph_dir = repo_root / "data" / "graph"
    siblings = sorted(
        p for p in graph_dir.glob("*.json*") if p.name != "structural_index.json"
    )
    assert len(siblings) >= 1, "Expected sibling analytics files under data/graph/"

    for sib in siblings:
        raw = sib.read_text(encoding="utf-8")
        assert raw.strip() != "", f"Empty sibling file: {sib.name}"
        if sib.suffix == ".jsonl":
            records = [json.loads(line) for line in raw.splitlines() if line.strip()]
            assert len(records) >= 1
        else:
            parsed = json.loads(raw)
            assert isinstance(parsed, (dict, list)) and len(parsed) >= 1


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f06_03_networkx_dag_reconstruction_and_metrics_agreement(
    repo_root: Path, structural_index: dict[str, Any]
) -> None:
    graph = nx.DiGraph()
    for node in structural_index["paragraphs"]:
        cid = node["ccc_id"]
        graph.add_node(cid)
        for target in node["margin_cross_refs"]:
            graph.add_edge(cid, target)

    assert graph.number_of_nodes() == EXPECTED_PARAGRAPH_COUNT
    assert graph.number_of_edges() == 3314
    assert nx.number_of_selfloops(graph) == 0

    try:
        pr = nx.pagerank(graph)
    except ImportError:
        pr = nx.algorithms.link_analysis.pagerank_alg._pagerank_python(graph)
    assert abs(sum(pr.values()) - 1.0) < 1e-6

    siblings = sorted(
        p
        for p in (repo_root / "data" / "graph").glob("*.json")
        if p.name != "structural_index.json"
    )
    assert len(siblings) >= 1

    scalars: list[tuple[str, Any]] = []
    for sib in siblings:
        _collect_analytics_scalars(json.loads(sib.read_text(encoding="utf-8")), scalars)

    matched_summary = 0
    for key, val in scalars:
        if key in {"node_count", "total_nodes", "num_nodes", "nodes", "paragraph_count"} and is_strict_int(val):
            assert val == EXPECTED_PARAGRAPH_COUNT
            matched_summary += 1
        elif key in {
            "edge_count",
            "total_edges",
            "num_edges",
            "edges",
            "directed_edges",
            "total_cross_refs",
            "margin_cross_ref_count",
        } and is_strict_int(val):
            assert val == 3314
            matched_summary += 1
        elif key in {"self_loops", "self_loop_count"} and is_strict_int(val):
            assert val == 0
            matched_summary += 1
        elif key in {"self_loops", "self_loop_ids", "self_references"} and isinstance(val, list):
            assert val == []
            matched_summary += 1
        elif key in {"pagerank", "page_rank"} and isinstance(val, dict) and val:
            for k, score in val.items():
                if str(k).isdigit():
                    assert 1 <= int(k) <= EXPECTED_PARAGRAPH_COUNT
                    assert isinstance(score, (int, float)) and not is_strict_bool(score)
                    assert 0.0 <= float(score) <= 1.0
            matched_summary += 1
        elif key in {"sccs", "strongly_connected_components", "nontrivial_sccs"} and isinstance(val, list):
            matched_summary += 1

    assert matched_summary >= 1, "Sibling analytics JSONs did not report node/edge/centrality/SCC metrics"


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f06_04_formal_structure_lean_covers_all_2865_cleanly(repo_root: Path) -> None:
    struct_dir = repo_root / "FormalCCC" / "Structure"
    assert struct_dir.is_dir(), "Missing FormalCCC/Structure/ directory"
    lean_files = sorted(struct_dir.rglob("*.lean"))
    assert len(lean_files) >= 1

    covered_ids: set[int] = set()
    id_patterns = (
        re.compile(r"\b(?:ccc_?id|cccId|id)\s*:=\s*(\d{1,4})\b"),
        re.compile(r"⟨\s*(\d{1,4})\s*,"),
        re.compile(r"\b(?:def|abbrev|theorem)\s+[A-Za-z_]*?(\d{1,4})\b"),
        re.compile(r"\b(?:node|para|entry|mk\w*)\s+(\d{1,4})\b"),
    )

    total_bytes = 0
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        total_bytes += len(raw.encode("utf-8"))
        assert find_forbidden_tokens(raw) == [], f"Forbidden token in {lf.name}"
        assert find_char_literal_double_quote_hazards(raw) == [], f"Char quote hazard in {lf.name}"

        for tag in parse_provenance_tags(raw):
            if 1 <= tag["ccc_id"] <= EXPECTED_PARAGRAPH_COUNT:
                covered_ids.add(tag["ccc_id"])

        stripped = strip_lean_comments_and_strings_safe(raw)
        for pat in id_patterns:
            for match in pat.findall(stripped):
                val = int(match)
                if 1 <= val <= EXPECTED_PARAGRAPH_COUNT:
                    covered_ids.add(val)

    assert total_bytes >= 50_000, "FormalCCC/Structure/ content too small for 2,865 nodes"
    missing = set(range(1, EXPECTED_PARAGRAPH_COUNT + 1)) - covered_ids
    assert not missing, f"Missing {len(missing)} paragraph IDs in Structure/ (e.g. {sorted(missing)[:10]})"


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f06_05_verify_gate_phase1_passes(repo_root: Path) -> None:
    res = _run_cmd([sys.executable, "scripts/verify_gate.py", "--phase", "1"], cwd=repo_root)
    assert res.returncode == 0, res.stdout + res.stderr
    assert "[GATE PASSED — PHASE 1]" in res.stdout


@pytest.mark.tier1
@pytest.mark.phase(1)
def test_t1_f06_06_formal_module_pointers_valid_namespaces(
    repo_root: Path, structural_index: dict[str, Any]
) -> None:
    assert len(structural_index["paragraphs"]) == EXPECTED_PARAGRAPH_COUNT
    for node in structural_index["paragraphs"]:
        mod = node.get("formal_module")
        if mod:
            assert LEAN_NAMESPACE_RE.fullmatch(mod) is not None, (
                f"Invalid formal_module namespace {mod!r} at {node['ccc_id']}"
            )
            rel_path = Path(*mod.split(".")).with_suffix(".lean")
            if mod.startswith("FormalCCC.Structure."):
                assert (repo_root / rel_path).is_file(), f"Missing Lean file for {mod!r}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f06_01_schema_bva_rejects_additional_properties(
    valid_base_structural_doc: dict[str, Any], corpus_validator: Draft202012Validator
) -> None:
    doc1 = copy.deepcopy(valid_base_structural_doc)
    doc1["unexpected_root_field"] = True
    errs1 = list(corpus_validator.iter_errors(doc1))
    assert any(e.validator == "additionalProperties" and list(e.path) == [] for e in errs1)

    doc2 = copy.deepcopy(valid_base_structural_doc)
    doc2["paragraphs"][0]["unexpected_node_field"] = "bad"
    errs2 = list(corpus_validator.iter_errors(doc2))
    assert any(
        e.validator == "additionalProperties" and list(e.path) == ["paragraphs", 0] for e in errs2
    )


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f06_02_schema_bva_rejects_invalid_pillar_bounds(
    valid_base_structural_doc: dict[str, Any], corpus_validator: Draft202012Validator
) -> None:
    for bad_pillar in (0, 5):
        doc = copy.deepcopy(valid_base_structural_doc)
        doc["paragraphs"][0]["pillar"] = bad_pillar
        errs = list(corpus_validator.iter_errors(doc))
        assert any(
            e.validator == "enum" and list(e.path) == ["paragraphs", 0, "pillar"] for e in errs
        )

    doc_bool = copy.deepcopy(valid_base_structural_doc)
    doc_bool["paragraphs"][0]["pillar"] = True
    errs_bool = list(corpus_validator.iter_errors(doc_bool))
    assert any(
        e.validator == "type" and list(e.path) == ["paragraphs", 0, "pillar"] for e in errs_bool
    )


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f06_03_schema_bva_rejects_ccc_id_and_array_length_bounds(
    valid_base_structural_doc: dict[str, Any], corpus_validator: Draft202012Validator
) -> None:
    for bad_id, expected_validator in ((0, "minimum"), (2866, "maximum"), (True, "type")):
        doc = copy.deepcopy(valid_base_structural_doc)
        doc["paragraphs"][0]["ccc_id"] = bad_id
        errs = list(corpus_validator.iter_errors(doc))
        assert any(
            e.validator == expected_validator and list(e.path) == ["paragraphs", 0, "ccc_id"]
            for e in errs
        )

    doc_short = copy.deepcopy(valid_base_structural_doc)
    doc_short["paragraphs"].pop()
    errs_short = list(corpus_validator.iter_errors(doc_short))
    assert any(e.validator == "minItems" and list(e.path) == ["paragraphs"] for e in errs_short)

    doc_long = copy.deepcopy(valid_base_structural_doc)
    doc_long["paragraphs"].append(copy.deepcopy(doc_long["paragraphs"][-1]))
    errs_long = list(corpus_validator.iter_errors(doc_long))
    assert any(e.validator == "maxItems" and list(e.path) == ["paragraphs"] for e in errs_long)


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f06_04_schema_bva_rejects_invalid_sha256_and_char_length(
    valid_base_structural_doc: dict[str, Any], corpus_validator: Draft202012Validator
) -> None:
    for bad_hash in ("a" * 63, "a" * 65, "A" * 64):
        doc = copy.deepcopy(valid_base_structural_doc)
        doc["paragraphs"][0]["text_sha256"] = bad_hash
        errs = list(corpus_validator.iter_errors(doc))
        assert any(
            e.validator == "pattern" and list(e.path) == ["paragraphs", 0, "text_sha256"]
            for e in errs
        )

    doc_len = copy.deepcopy(valid_base_structural_doc)
    doc_len["paragraphs"][0]["char_length"] = 0
    errs_len = list(corpus_validator.iter_errors(doc_len))
    assert any(
        e.validator == "minimum" and list(e.path) == ["paragraphs", 0, "char_length"]
        for e in errs_len
    )


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f06_05_schema_bva_rejects_invalid_footnote_citation(
    valid_base_structural_doc: dict[str, Any], corpus_validator: Draft202012Validator
) -> None:
    doc_extra = copy.deepcopy(valid_base_structural_doc)
    doc_extra["paragraphs"][0]["footnotes"][0]["extra_key"] = 1
    errs_extra = list(corpus_validator.iter_errors(doc_extra))
    assert any(
        e.validator == "additionalProperties"
        and list(e.path) == ["paragraphs", 0, "footnotes", 0]
        for e in errs_extra
    )

    doc_num = copy.deepcopy(valid_base_structural_doc)
    doc_num["paragraphs"][0]["footnotes"][0]["footnote_num"] = 0
    errs_num = list(corpus_validator.iter_errors(doc_num))
    assert any(
        e.validator == "minimum"
        and list(e.path) == ["paragraphs", 0, "footnotes", 0, "footnote_num"]
        for e in errs_num
    )

    doc_cat = copy.deepcopy(valid_base_structural_doc)
    doc_cat["paragraphs"][0]["footnotes"][0]["category"] = "INVALID_CATEGORY"
    errs_cat = list(corpus_validator.iter_errors(doc_cat))
    assert any(
        e.validator == "enum" and list(e.path) == ["paragraphs", 0, "footnotes", 0, "category"]
        for e in errs_cat
    )


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f06_06_schema_bva_rejects_version_count_and_empty_hierarchy(
    valid_base_structural_doc: dict[str, Any], corpus_validator: Draft202012Validator
) -> None:
    doc_ver = copy.deepcopy(valid_base_structural_doc)
    doc_ver["schema_version"] = "1.0.1"
    errs_ver = list(corpus_validator.iter_errors(doc_ver))
    assert any(e.validator == "const" and list(e.path) == ["schema_version"] for e in errs_ver)

    doc_cnt = copy.deepcopy(valid_base_structural_doc)
    doc_cnt["paragraph_count"] = 2864
    errs_cnt = list(corpus_validator.iter_errors(doc_cnt))
    assert any(e.validator == "const" and list(e.path) == ["paragraph_count"] for e in errs_cnt)

    doc_hp = copy.deepcopy(valid_base_structural_doc)
    doc_hp["paragraphs"][0]["hierarchy_path"] = []
    errs_hp = list(corpus_validator.iter_errors(doc_hp))
    assert any(
        e.validator == "minItems" and list(e.path) == ["paragraphs", 0, "hierarchy_path"]
        for e in errs_hp
    )


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f06_07_out_of_range_margin_cross_ref_fails_phase1_gate(
    tmp_sandbox_repo: Path, valid_base_structural_doc: dict[str, Any]
) -> None:
    for bad_ref in (2866, 0):
        doc = copy.deepcopy(valid_base_structural_doc)
        doc["paragraphs"][0]["margin_cross_refs"] = [bad_ref]
        _seed_sandbox_phase0_for_phase1(tmp_sandbox_repo, doc)
        res = _run_cmd(
            [sys.executable, "scripts/verify_gate.py", "--phase", "1"], cwd=tmp_sandbox_repo
        )
        assert res.returncode == 1
        assert f"Paragraph 1 has out-of-range margin_cross_ref: {bad_ref}" in res.stdout
