"""Tier 3 Pairwise Combinatorial Matrix (28 all-pairs cases T3-PW-01..T3-PW-28)."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import z3

from conftest import VALID_REGISTERS
from helpers.lean_inspector import (
    extract_imports,
    find_epistemic_isolation_violations,
    find_forbidden_tokens,
    find_vacuous_true_theorems,
    parse_implicit_premise_tags,
    parse_mutant_tags,
    parse_non_trivial_witness_tags,
    parse_provenance_tags,
    strip_lean_comments_and_strings_safe,
)
from helpers.z3_models import check_trinity_one_element_collapse

PILLAR_RANGES: dict[str, tuple[int, int, int]] = {
    "P1_Prologue": (1, 1, 25),
    "P1_Creed": (1, 26, 1065),
    "P2_Sacraments": (2, 1066, 1690),
    "P3_Morals": (3, 1691, 2557),
    "P4_Prayer": (4, 2558, 2865),
}


def _lean_files_under(subdir: Path) -> list[Path]:
    if not subdir.is_dir():
        return []
    return sorted(subdir.rglob("*.lean"), key=lambda p: p.as_posix())


def _structure_ids(repo_root: Path) -> set[int]:
    ids: set[int] = set()
    for sf in _lean_files_under(repo_root / "FormalCCC" / "Structure"):
        raw = sf.read_text(encoding="utf-8")
        for tag in parse_provenance_tags(raw):
            ids.add(tag["ccc_id"])
        stripped = strip_lean_comments_and_strings_safe(raw)
        for tok in re.findall(r"(?<![0-9])\d+(?![0-9])", stripped):
            val = int(tok)
            if 1 <= val <= 2865:
                ids.add(val)
    return ids


def _files_for_pillar_range(
    repo_root: Path,
    subdir: str,
    pillar_num: int,
    lo: int,
    hi: int,
) -> list[Path]:
    """Resolve Lean files under FormalCCC/<subdir>/ linked to [lo..hi] / pillar_num."""
    base = repo_root / "FormalCCC"
    # Build Adjudicated module -> (lo, hi) lookup for transitive Model/Mutant mapping
    adj_ranges: dict[str, set[int]] = {}
    for af in _lean_files_under(base / "Adjudicated"):
        cids = {t["ccc_id"] for t in parse_provenance_tags(af.read_text(encoding="utf-8"))}
        mod = ".".join(af.relative_to(repo_root).with_suffix("").parts)
        adj_ranges[mod] = cids

    matched: list[Path] = []
    for lf in _lean_files_under(base / subdir):
        src = lf.read_text(encoding="utf-8")
        rel = lf.relative_to(repo_root).as_posix().lower()
        cids = {t["ccc_id"] for t in parse_provenance_tags(src)}
        if any(lo <= c <= hi for c in cids):
            matched.append(lf)
            continue
        for mut in parse_mutant_tags(src):
            if mut.get("target_ccc"):
                nums = [int(x) for x in re.findall(r"\d+", mut["target_ccc"])]
                if any(lo <= n <= hi for n in nums):
                    matched.append(lf)
                    break
        else:
            if any(
                any(lo <= c <= hi for c in adj_ranges.get(imp, ()))
                for imp in extract_imports(src)
            ):
                matched.append(lf)
                continue
            if re.search(rf"(?:^|[/_.-])(?:pillar_?{pillar_num}|part_?{pillar_num}|p{pillar_num})(?:[/_.-]|$)", rel):
                matched.append(lf)
    return matched


PAIRWISE_CASES = [
    pytest.param("T3-PW-01", "P1_Prologue", "R1_ONTOLOGY", "T2_Standard", "Body", "Standard_1997", "JSON_Schema", marks=[pytest.mark.tier3, pytest.mark.phase(1)], id="T3-PW-01"),
    pytest.param("T3-PW-02", "P1_Prologue", "R4_PASTORAL", "T3_Structural", "InBrief", "Standard_1997", "AntiVacuity_R4", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-02"),
    pytest.param("T3-PW-03", "P1_Creed", "R1_ONTOLOGY", "T1_DualBlind", "Body", "Standard_1997", "Epistemic_Isolation", marks=[pytest.mark.tier3, pytest.mark.phase(2)], id="T3-PW-03"),
    pytest.param("T3-PW-04", "P1_Creed", "R1_ONTOLOGY", "T1_DualBlind", "InBrief", "Standard_1997", "Witness_AntiCollapse", marks=[pytest.mark.tier3, pytest.mark.phase(2)], id="T3-PW-04"),
    pytest.param("T3-PW-05", "P1_Creed", "R2_SACRAMENTAL", "T2_Standard", "Body", "Standard_1997", "Span_Provenance", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-05"),
    pytest.param("T3-PW-06", "P1_Creed", "R3_DEONTIC", "T2_Standard", "InBrief", "Standard_1997", "Mutant_Refutation", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-06"),
    pytest.param("T3-PW-07", "P1_Creed", "R4_PASTORAL", "T3_Structural", "Body", "Standard_1997", "JSON_Schema", marks=[pytest.mark.tier3, pytest.mark.phase(1)], id="T3-PW-07"),
    pytest.param("T3-PW-08", "P2_Sacraments", "R2_SACRAMENTAL", "T1_DualBlind", "Body", "Standard_1997", "Witness_AntiCollapse", marks=[pytest.mark.tier3, pytest.mark.phase(2)], id="T3-PW-08"),
    pytest.param("T3-PW-09", "P2_Sacraments", "R2_SACRAMENTAL", "T1_DualBlind", "InBrief", "Standard_1997", "Mutant_Refutation", marks=[pytest.mark.tier3, pytest.mark.phase(2)], id="T3-PW-09"),
    pytest.param("T3-PW-10", "P2_Sacraments", "R1_ONTOLOGY", "T2_Standard", "Body", "Standard_1997", "Span_Provenance", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-10"),
    pytest.param("T3-PW-11", "P2_Sacraments", "R3_DEONTIC", "T2_Standard", "InBrief", "Standard_1997", "Epistemic_Isolation", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-11"),
    pytest.param("T3-PW-12", "P2_Sacraments", "R4_PASTORAL", "T3_Structural", "Body", "Standard_1997", "AntiVacuity_R4", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-12"),
    pytest.param("T3-PW-13", "P3_Morals", "R3_DEONTIC", "T1_DualBlind", "Body", "Standard_1997", "Mutant_Refutation", marks=[pytest.mark.tier3, pytest.mark.phase(2)], id="T3-PW-13"),
    pytest.param("T3-PW-14", "P3_Morals", "R3_DEONTIC", "T1_DualBlind", "InBrief", "Standard_1997", "Span_Provenance", marks=[pytest.mark.tier3, pytest.mark.phase(2)], id="T3-PW-14"),
    pytest.param("T3-PW-15", "P3_Morals", "R1_ONTOLOGY", "T2_Standard", "Body", "Standard_1997", "Witness_AntiCollapse", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-15"),
    pytest.param("T3-PW-16", "P3_Morals", "R2_SACRAMENTAL", "T2_Standard", "Body", "Standard_1997", "JSON_Schema", marks=[pytest.mark.tier3, pytest.mark.phase(1)], id="T3-PW-16"),
    pytest.param("T3-PW-17", "P3_Morals", "R4_PASTORAL", "T3_Structural", "InBrief", "Standard_1997", "AntiVacuity_R4", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-17"),
    pytest.param("T3-PW-18", "P4_Prayer", "R4_PASTORAL", "T3_Structural", "Body", "Standard_1997", "AntiVacuity_R4", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-18"),
    pytest.param("T3-PW-19", "P4_Prayer", "R1_ONTOLOGY", "T2_Standard", "InBrief", "Standard_1997", "Witness_AntiCollapse", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-19"),
    pytest.param("T3-PW-20", "P4_Prayer", "R3_DEONTIC", "T2_Standard", "Body", "Standard_1997", "Span_Provenance", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-20"),
    pytest.param("T3-PW-21", "P3_Morals", "R3_DEONTIC", "T1_DualBlind", "Body", "Rev2018_2267", "Span_Provenance", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-21"),
    pytest.param("T3-PW-22", "P3_Morals", "R3_DEONTIC", "T2_Standard", "Body", "Repair_2436", "Span_Provenance", marks=[pytest.mark.tier3, pytest.mark.phase(3)], id="T3-PW-22"),
    pytest.param("T3-PW-23", "P3_Morals", "R3_DEONTIC", "T2_Standard", "Body", "Split_2076_2077", "JSON_Schema", marks=[pytest.mark.tier3, pytest.mark.phase(1)], id="T3-PW-23"),
    pytest.param("T3-PW-24", "P3_Morals", "R3_DEONTIC", "T2_Standard", "InBrief", "Identical_1786_1799", "JSON_Schema", marks=[pytest.mark.tier3, pytest.mark.phase(1)], id="T3-PW-24"),
    pytest.param("T3-PW-25", "P1_Prologue", "R1_ONTOLOGY", "T3_Structural", "Body", "Standard_1997", "JSON_Schema", marks=[pytest.mark.tier3, pytest.mark.always], id="T3-PW-25"),
    pytest.param("T3-PW-26", "P1_Creed", "R1_ONTOLOGY", "T1_DualBlind", "Body", "Standard_1997", "Epistemic_Isolation", marks=[pytest.mark.tier3, pytest.mark.always], id="T3-PW-26"),
    pytest.param("T3-PW-27", "P2_Sacraments", "R2_SACRAMENTAL", "T1_DualBlind", "Body", "Standard_1997", "Witness_AntiCollapse", marks=[pytest.mark.tier3, pytest.mark.always], id="T3-PW-27"),
    pytest.param("T3-PW-28", "P4_Prayer", "R4_PASTORAL", "T3_Structural", "Body", "Standard_1997", "AntiVacuity_R4", marks=[pytest.mark.tier3, pytest.mark.always], id="T3-PW-28"),
]


@pytest.mark.parametrize(
    ("case_id", "pillar_key", "register", "tier", "kind", "special_case", "validation_mode"),
    PAIRWISE_CASES,
)
def test_tier3_pairwise_matrix(
    case_id: str,
    pillar_key: str,
    register: str,
    tier: str,
    kind: str,
    special_case: str,
    validation_mode: str,
    request: pytest.FixtureRequest,
) -> None:
    """Execute 2-way pairwise combination case T3-PW-01..T3-PW-28."""
    repo_root: Path = request.getfixturevalue("repo_root")
    pillar_num, lo, hi = PILLAR_RANGES[pillar_key]

    # --- Always-on negative pairs (T3-PW-25..T3-PW-28) ---
    if case_id == "T3-PW-25":
        validator = request.getfixturevalue("corpus_validator")
        doc = request.getfixturevalue("valid_base_structural_doc")
        doc["paragraphs"][0]["pillar"] = 0
        errors = list(validator.iter_errors(doc))
        assert errors and any(err.validator == "enum" for err in errors)
        return

    if case_id == "T3-PW-26":
        sandbox: Path = request.getfixturevalue("tmp_sandbox_repo")
        probe_dir = sandbox / "FormalCCC" / "BlindA"
        probe_dir.mkdir(parents=True, exist_ok=True)
        probe_file = probe_dir / "TrinityProbe.lean"
        src = "import FormalCCC.BlindB.Trinity\ndef p : Nat := 1\n"
        probe_file.write_text(src, encoding="utf-8")
        assert find_epistemic_isolation_violations("FormalCCC/BlindA/TrinityProbe.lean", src)
        res = subprocess.run(
            [sys.executable, str(sandbox / "scripts" / "verify_gate.py"), "--hygiene-only"],
            cwd=sandbox,
            capture_output=True,
            text=True,
            check=False,
        )
        assert res.returncode == 1
        assert "EPISTEMIC ISOLATION VIOLATION" in (res.stdout + res.stderr)
        return

    if case_id == "T3-PW-27":
        assert check_trinity_one_element_collapse() is True
        state_sort = z3.DeclareSort("SacState")
        s1, s2 = z3.Consts("s1 s2", state_sort)
        x = z3.Const("x", state_sort)
        is_valid = z3.Function("is_valid", state_sort, z3.BoolSort())
        is_licit = z3.Function("is_licit", state_sort, z3.BoolSort())
        solver = z3.Solver()
        solver.add(is_valid(s1), z3.Not(is_licit(s1)))
        solver.add(is_valid(s2), is_licit(s2))
        solver.add(z3.ForAll([x], x == s1))  # 1-element domain collapse
        assert solver.check() == z3.unsat
        return

    if case_id == "T3-PW-28":
        vacuous_src = (
            "-- @non_trivial_witness id=FAKE\n"
            "theorem r4_2558_stub : True := trivial\n"
            "theorem r4_2559_stub : True := by True.intro\n"
        )
        vac = find_vacuous_true_theorems(vacuous_src)
        assert len(vac) == 2
        wits = parse_non_trivial_witness_tags(vacuous_src)
        assert len(wits) == 1 and wits[0]["is_vacuous_true"] is True and wits[0]["has_distinctness"] is False
        return

    # --- Phase-gated positive pairwise cases (T3-PW-01..T3-PW-24) ---
    structural_index: dict[str, Any] = request.getfixturevalue("structural_index")
    structural_by_id: dict[int, dict[str, Any]] = request.getfixturevalue("structural_by_id")
    normalized_by_id: dict[int, dict[str, Any]] = request.getfixturevalue("normalized_by_id")

    if validation_mode == "JSON_Schema":
        validator = request.getfixturevalue("corpus_validator")
        errors = list(validator.iter_errors(structural_index))
        assert errors == [], f"Schema validation errors in structural_index.json: {errors[:5]}"

        if special_case == "Split_2076_2077":
            n2076, n2077 = structural_by_id[2076], structural_by_id[2077]
            assert n2076["pillar"] == 3 and n2077["pillar"] == 3
            assert n2076["char_length"] == 91 and n2077["char_length"] == 172
            assert n2076["text_sha256"] != n2077["text_sha256"]
            assert n2076["text_sha256"] == normalized_by_id[2076]["text_sha256"]
            assert n2077["text_sha256"] == normalized_by_id[2077]["text_sha256"]
            assert not normalized_by_id[2076]["text"].rstrip().endswith("2077")
            return

        if special_case == "Identical_1786_1799":
            n1786, n1799 = structural_by_id[1786], structural_by_id[1799]
            assert n1786["pillar"] == 3 and n1799["pillar"] == 3
            assert n1786["is_in_brief"] is False and n1799["is_in_brief"] is True
            assert n1786["text_sha256"] == n1799["text_sha256"]
            assert 1786 in n1799.get("summarizes_body_ids", [])
            assert 1799 in n1786.get("summarized_by_in_brief_ids", [])
            return

        want_brief = kind == "InBrief"
        slice_nodes = [
            structural_by_id[cid]
            for cid in range(lo, hi + 1)
            if structural_by_id[cid]["is_in_brief"] is want_brief
        ]
        assert slice_nodes, f"No nodes in {pillar_key} with is_in_brief={want_brief}"
        for node in slice_nodes:
            assert node["pillar"] == pillar_num
            assert node["primary_register"] in VALID_REGISTERS
            if pillar_key == "P1_Prologue":
                assert "Prologue" in node["hierarchy_path"][0]
            for ref in node["margin_cross_refs"]:
                assert 1 <= ref <= 2865 and ref != node["ccc_id"]
        return

    if validation_mode == "AntiVacuity_R4":
        struct_ids = _structure_ids(repo_root)
        missing_in_struct = [cid for cid in range(lo, hi + 1) if cid not in struct_ids]
        assert not missing_in_struct, (
            f"{pillar_key} missing IDs in Structure/: {missing_in_struct[:10]}"
        )
        # Verify InBrief nodes exist in Pillar 1..4 (Prologue itself has 0 InBrief; Pillar 1 has 183)
        search_lo, search_hi = (1, 1065) if pillar_key == "P1_Prologue" else (lo, hi)
        want_brief = kind == "InBrief"
        assert any(
            structural_by_id[cid]["is_in_brief"] is want_brief
            for cid in range(search_lo, search_hi + 1)
        )
        for lf in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated"):
            assert find_vacuous_true_theorems(lf.read_text(encoding="utf-8")) == []
        return

    if validation_mode == "Epistemic_Isolation":
        if case_id == "T3-PW-03":
            for track in ("BlindA", "BlindB"):
                files = _files_for_pillar_range(repo_root, track, pillar_num, 232, 260)
                assert files, f"Missing {track} files for Trinity body (232..260)"
                for lf in files:
                    rel = lf.relative_to(repo_root).as_posix()
                    src = lf.read_text(encoding="utf-8")
                    assert find_epistemic_isolation_violations(rel, src) == []
                    assert find_forbidden_tokens(src) == []
        else:
            adj_files = _files_for_pillar_range(repo_root, "Adjudicated", pillar_num, lo, hi)
            assert adj_files, f"Missing Adjudicated/ files for {case_id} ({pillar_key})"
            for track in ("BlindA", "BlindB"):
                track_files = _files_for_pillar_range(repo_root, track, pillar_num, lo, hi)
                assert track_files, f"Missing {track}/ files for {case_id} ({pillar_key})"
                for lf in track_files:
                    rel = lf.relative_to(repo_root).as_posix()
                    src = lf.read_text(encoding="utf-8")
                    assert find_epistemic_isolation_violations(rel, src) == []
                    assert find_forbidden_tokens(src) == []
            for af in adj_files:
                assert find_forbidden_tokens(af.read_text(encoding="utf-8")) == []
        return

    if validation_mode == "Witness_AntiCollapse":
        range_lo, range_hi = (
            (261, 267)
            if case_id == "T3-PW-04"
            else ((1213, 1274) if case_id == "T3-PW-08" else (lo, hi))
        )
        adj_files = _files_for_pillar_range(repo_root, "Adjudicated", pillar_num, range_lo, range_hi)
        assert adj_files, f"Missing Adjudicated/ modules for {case_id} ({range_lo}..{range_hi})"
        if case_id == "T3-PW-04":
            assert all(normalized_by_id[c]["is_in_brief"] is True for c in range(261, 268))
        model_files = _files_for_pillar_range(repo_root, "Models", pillar_num, lo, hi)
        assert model_files, f"Missing Models/ files for {pillar_key}"
        witnesses: list[dict[str, Any]] = []
        for mf in model_files:
            src = mf.read_text(encoding="utf-8")
            assert find_forbidden_tokens(src) == []
            witnesses.extend(parse_non_trivial_witness_tags(src))
        assert witnesses, f"No @non_trivial_witness found for {case_id}"
        assert all(w["has_distinctness"] and not w["is_vacuous_true"] for w in witnesses)
        return

    if validation_mode == "Mutant_Refutation":
        if case_id == "T3-PW-09":
            assert all(normalized_by_id[c]["is_in_brief"] is True for c in range(1275, 1285))
            assert _files_for_pillar_range(repo_root, "Adjudicated", 2, 1275, 1284)
        elif case_id == "T3-PW-13":
            assert _files_for_pillar_range(repo_root, "Adjudicated", 3, 1749, 1756)

        mut_files = _files_for_pillar_range(repo_root, "Mutants", pillar_num, lo, hi)
        assert mut_files, f"Missing Mutants/ files for {case_id}"
        mutants: list[dict[str, Any]] = []
        for muf in mut_files:
            src = muf.read_text(encoding="utf-8")
            assert find_forbidden_tokens(src) == []
            mutants.extend(parse_mutant_tags(src))
        assert mutants, f"No @mutant refutation theorem found for {case_id}"
        assert all(
            m["id"].startswith("MUT-")
            and m["has_refutes_prefix"]
            and m["has_negation_type"]
            and not m["is_vacuous_true"]
            for m in mutants
        )
        return

    if validation_mode == "Span_Provenance":
        if special_case == "Rev2018_2267":
            rec = normalized_by_id[2267]
            assert rec["char_length"] == 933
            assert rec["text"].count('"') == 2
            assert 2306 in structural_by_id[2267]["margin_cross_refs"]
            assert "2018" in (rec.get("edition_note") or "")
            tags = [
                t
                for af in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated")
                for t in parse_provenance_tags(af.read_text(encoding="utf-8"))
                if t["ccc_id"] == 2267
            ]
            assert tags, "Missing @provenance tag for CCC 2267 in Adjudicated/"
            assert all(0 <= t["span_start"] <= t["span_end"] <= 933 for t in tags)
            return

        if special_case == "Repair_2436":
            rec = normalized_by_id[2436]
            assert rec["char_length"] == 269
            assert "\n\n" in rec["text"]
            assert rec["text_sha256"] == "d4cc74b64d52e53cf9692945fce5082f999eb509c77b62ff66e32991ef51bb7c"
            tags = [
                t
                for af in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated")
                for t in parse_provenance_tags(af.read_text(encoding="utf-8"))
                if t["ccc_id"] == 2436
            ]
            assert tags, "Missing @provenance tag for CCC 2436 in Adjudicated/"
            assert all(0 <= t["span_start"] <= t["span_end"] <= 269 for t in tags)
            return

        if case_id == "T3-PW-14":
            tags_1757 = [
                t
                for af in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated")
                for t in parse_provenance_tags(af.read_text(encoding="utf-8"))
                if 1757 <= t["ccc_id"] <= 1761
            ]
            assert tags_1757, "Missing @provenance tags for Moral Acts In Brief (1757..1761)"
            for t in tags_1757:
                clen = normalized_by_id[t["ccc_id"]]["char_length"]
                assert 0 <= t["span_start"] <= t["span_end"] <= clen
            ip_tags = [
                t
                for ipf in _lean_files_under(repo_root / "FormalCCC" / "ImplicitPremises")
                for t in parse_implicit_premise_tags(ipf.read_text(encoding="utf-8"))
            ]
            assert ip_tags and all(t["id"].startswith("IP-") for t in ip_tags)
            return

        adj_files = _files_for_pillar_range(repo_root, "Adjudicated", pillar_num, lo, hi)
        assert adj_files, f"Missing Adjudicated/ modules for {pillar_key}"
        tags_found = 0
        for af in adj_files:
            for t in parse_provenance_tags(af.read_text(encoding="utf-8")):
                tags_found += 1
                cid = t["ccc_id"]
                assert 1 <= cid <= 2865 and t["register"] in VALID_REGISTERS
                clen = normalized_by_id[cid]["char_length"]
                assert 0 <= t["span_start"] <= t["span_end"] <= clen
        assert tags_found >= 1
        return

    raise AssertionError(f"Unhandled pairwise case: {case_id} ({validation_mode})")
