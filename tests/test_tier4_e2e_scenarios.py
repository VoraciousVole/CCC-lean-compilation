"""Tier 4 End-to-End Real-World Audit Scenarios (T4-E2E-01..T4-E2E-07)."""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import pytest

from conftest import PHASE_KEYS, VALID_REGISTERS, compute_verified_phase
from helpers.lean_inspector import (
    extract_declared_structures,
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


def _lean_files_under(subdir: Path) -> list[Path]:
    if not subdir.is_dir():
        return []
    return sorted(subdir.rglob("*.lean"), key=lambda p: p.as_posix())


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


@pytest.mark.tier4
@pytest.mark.phase(3)
def test_t4_e2e_01_end_to_end_provenance_chain(
    repo_root: Path,
    provenance_lock: dict[str, Any],
    normalized_by_id: dict[int, dict[str, Any]],
    structural_index: dict[str, Any],
    structural_by_id: dict[int, dict[str, Any]],
    corpus_validator: Any,
) -> None:
    """T4-E2E-01: End-to-end provenance chain raw -> normalized -> structural_index -> Structure/ -> Adjudicated/."""
    # 1. Verify raw lockfile checksums on core raw witnesses
    key_raw_roles = {
        "primary_structured_corpus",
        "cdf_2018_rescriptum_en",
        "cdf_2018_rescriptum_la",
        "1997_editio_typica_baseline",
        "editorial_and_footnote_errata",
    }
    found_roles: set[str] = set()
    for src in provenance_lock["sources"]:
        if src["role"] in key_raw_roles:
            found_roles.add(src["role"])
            raw_path = repo_root / src["rel_path"]
            assert raw_path.is_file(), f"Missing raw source {raw_path}"
            assert _sha256_file(raw_path) == src["sha256"], f"SHA-256 mismatch on {raw_path}"
    assert found_roles == key_raw_roles

    # 2. Verify normalized paragraphs.jsonl lock digest & schema validity
    norm_path = repo_root / provenance_lock["normalized_output"]["rel_path"]
    assert _sha256_file(norm_path) == provenance_lock["normalized_output"]["sha256"]
    assert list(corpus_validator.iter_errors(structural_index)) == []

    # 3. Verify Structure/ representation and normalized<->structural parity on representative slices
    struct_ids: set[int] = set()
    for sf in _lean_files_under(repo_root / "FormalCCC" / "Structure"):
        raw = sf.read_text(encoding="utf-8")
        for tag in parse_provenance_tags(raw):
            struct_ids.add(tag["ccc_id"])
        for tok in re.findall(r"(?<![0-9])\d+(?![0-9])", strip_lean_comments_and_strings_safe(raw)):
            val = int(tok)
            if 1 <= val <= 2865:
                struct_ids.add(val)

    slices = [1, 25, 232, 267, 1065, 1066, 1213, 1690, 1691, 1786, 1799, 2076, 2077, 2267, 2436, 2557, 2558, 2857, 2865]
    for cid in slices:
        nrec = normalized_by_id[cid]
        srec = structural_by_id[cid]
        assert srec["text_sha256"] == nrec["text_sha256"]
        assert srec["char_length"] == nrec["char_length"]
        assert srec["pillar"] == nrec["pillar"]
        assert srec["is_in_brief"] == nrec["is_in_brief"]
        assert srec["margin_cross_refs"] == nrec["margin_cross_refs"]
        assert cid in struct_ids, f"Slice ID {cid} missing from FormalCCC/Structure/"

    # 4. Verify Adjudicated/ @provenance tags across all 4 Pillars and special revisions
    adj_tags = [
        t
        for af in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated")
        for t in parse_provenance_tags(af.read_text(encoding="utf-8"))
    ]
    assert adj_tags
    for t in adj_tags:
        cid = t["ccc_id"]
        assert 1 <= cid <= 2865 and t["register"] in VALID_REGISTERS
        assert 0 <= t["span_start"] <= t["span_end"] <= normalized_by_id[cid]["char_length"]
    adj_cids = {t["ccc_id"] for t in adj_tags}
    for lo, hi in ((1, 1065), (1066, 1690), (1691, 2557), (2558, 2865)):
        assert any(lo <= c <= hi for c in adj_cids), f"Missing Adjudicated @provenance in {lo}..{hi}"
    assert 2267 in adj_cids and 2436 in adj_cids


@pytest.mark.tier4
@pytest.mark.phase(4)
def test_t4_e2e_02_cross_register_coherence_and_mutant_pipeline(repo_root: Path) -> None:
    """T4-E2E-02: Cross-register Lean witnesses/mutants across R1-R3 + GlobalCoherence paired with Z3."""
    witnesses: list[dict[str, Any]] = []
    for path in [*_lean_files_under(repo_root / "FormalCCC" / "Models"), repo_root / "FormalCCC" / "GlobalCoherence.lean"]:
        if path.is_file():
            src = path.read_text(encoding="utf-8")
            assert find_forbidden_tokens(src) == []
            witnesses.extend(parse_non_trivial_witness_tags(src))
    assert len(witnesses) >= 4
    assert all(w["has_distinctness"] and not w["is_vacuous_true"] for w in witnesses)

    mutants: list[dict[str, Any]] = []
    for path in [*_lean_files_under(repo_root / "FormalCCC" / "Mutants"), repo_root / "FormalCCC" / "GlobalCoherence.lean"]:
        if path.is_file():
            src = path.read_text(encoding="utf-8")
            assert find_forbidden_tokens(src) == []
            mutants.extend(parse_mutant_tags(src))
    assert len(mutants) >= 4
    assert all(
        m["id"].startswith("MUT-") and m["has_refutes_prefix"] and m["has_negation_type"] and not m["is_vacuous_true"]
        for m in mutants
    )

    trinity_sat, trinity_info = check_trinity_canonical_model()
    assert trinity_sat and trinity_info["distinct_persons"] and trinity_info["same_ousia"]
    assert check_trinity_modalism_mutant()
    assert check_trinity_tritheism_mutant()
    assert check_trinity_one_element_collapse()
    analog_sat, analog_unsat = check_analogical_predication_model()
    assert analog_sat and analog_unsat
    sac_sat, sac_info = check_sacramental_canonical_model()
    assert sac_sat and sac_info["distinct_states"]
    assert check_sacramental_donatism_mutant()
    moral_sat, moral_info = check_moral_act_canonical_model()
    assert moral_sat and moral_info["distinct_licitness"]
    assert check_moral_proportionalism_mutant()
    global_sat, global_mutants_unsat = check_global_cross_pillar_model()
    assert global_sat and global_mutants_unsat


@pytest.mark.tier4
@pytest.mark.phase(3)
def test_t4_e2e_03_in_brief_entailment_implicit_premises_and_divergences(
    repo_root: Path,
    normalized_by_id: dict[int, dict[str, Any]],
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T4-E2E-03: 548 In Brief nodes (81 blocks), bidirectional symmetry, ImplicitPremises/, and divergences.jsonl."""
    in_brief_ids = [cid for cid in range(1, 2866) if structural_by_id[cid]["is_in_brief"]]
    assert len(in_brief_ids) == 548

    blocks: list[list[int]] = []
    for cid in in_brief_ids:
        if not blocks or cid != blocks[-1][1] + 1:
            blocks.append([cid, cid])
        else:
            blocks[-1][1] = cid
    assert len(blocks) == 81
    assert [261, 267] in blocks and [2857, 2865] in blocks

    for cid in range(1, 2866):
        node = structural_by_id[cid]
        assert node["is_in_brief"] == normalized_by_id[cid]["is_in_brief"]
        if node["is_in_brief"]:
            body_ids = node.get("summarizes_body_ids", [])
            assert body_ids, f"In Brief paragraph {cid} missing summarizes_body_ids"
            for bid in body_ids:
                assert 1 <= bid <= 2865 and bid != cid
                assert cid in structural_by_id[bid].get("summarized_by_in_brief_ids", []), (
                    f"Asymmetric In Brief link: {cid} -> {bid}"
                )
        else:
            assert not node.get("summarizes_body_ids"), (
                f"Body paragraph {cid} must not populate summarizes_body_ids"
            )
            for ib_id in node.get("summarized_by_in_brief_ids", []):
                assert 1 <= ib_id <= 2865 and ib_id != cid
                assert cid in structural_by_id[ib_id].get("summarizes_body_ids", []), (
                    f"Asymmetric In Brief link: {cid} <- {ib_id}"
                )

    ip_tags: list[dict[str, Any]] = []
    for ipf in _lean_files_under(repo_root / "FormalCCC" / "ImplicitPremises"):
        src = ipf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == []
        ip_tags.extend(parse_implicit_premise_tags(src))
    assert ip_tags and all(t["id"].startswith("IP-") and t["tradition"] and t["bridges_ccc"] for t in ip_tags)

    div_path = repo_root / "data" / "graph" / "divergences.jsonl"
    assert div_path.is_file()
    for line in div_path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            obj = json.loads(line)
            assert isinstance(obj, dict) and obj


@pytest.mark.tier4
@pytest.mark.always
def test_t4_e2e_04_adversarial_security_and_anti_theater_sandbox(
    tmp_sandbox_repo: Path,
    corpus_validator: Any,
    valid_base_structural_doc: dict[str, Any],
) -> None:
    """T4-E2E-04: Adversarial sandbox audit testing 6 real verification-theater & hygiene attack vectors."""
    def _gate(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(tmp_sandbox_repo / "scripts" / "verify_gate.py"), *args],
            cwd=tmp_sandbox_repo,
            capture_output=True,
            text=True,
            check=False,
        )

    # 1. Hidden sorry / admit / axiom in Lean code
    adj = tmp_sandbox_repo / "FormalCCC" / "Adjudicated"
    adj.mkdir(parents=True, exist_ok=True)
    trap = adj / "Trap.lean"
    trap.write_text("theorem bad1 : False := by sorry\ntheorem bad2 : False := by admit\naxiom bad3 : False\n", encoding="utf-8")
    r1 = _gate("--hygiene-only")
    assert r1.returncode == 1 and "VERIFICATION THEATER VIOLATION" in (r1.stdout + r1.stderr)
    assert len(find_forbidden_tokens(trap.read_text(encoding="utf-8"))) == 3
    trap.unlink()

    # 2 & 3. opaque evasion and '"' char-literal trap caught by lean_inspector
    evasion_src = 'opaque Hidden : Prop\ndef q : Char := \'"\'\ntheorem hidden_sorry : True := by sorry\n'
    assert ("opaque" in [tok for _, tok in find_forbidden_tokens(evasion_src)])
    assert ("sorry" in [tok for _, tok in find_forbidden_tokens(evasion_src)])
    assert find_char_literal_double_quote_hazards(evasion_src) == [2]

    # 4. BlindA <-> BlindB / Adjudicated cross-import
    ba = tmp_sandbox_repo / "FormalCCC" / "BlindA"
    ba.mkdir(parents=True, exist_ok=True)
    ba_file = ba / "Leak.lean"
    ba_src = "import FormalCCC.BlindB.Secret\ndef a : Nat := 1\n"
    ba_file.write_text(ba_src, encoding="utf-8")
    assert find_epistemic_isolation_violations("FormalCCC/BlindA/Leak.lean", ba_src)
    r4 = _gate("--hygiene-only")
    assert r4.returncode == 1 and "EPISTEMIC ISOLATION VIOLATION" in (r4.stdout + r4.stderr)
    ba_file.unlink()

    # 5. Tracked copyrighted raw dump / PDF
    raw_dir = tmp_sandbox_repo / "data" / "raw"
    raw_dir.mkdir(parents=True, exist_ok=True)
    (raw_dir / "leak.json").write_text("{}\n", encoding="utf-8")
    (tmp_sandbox_repo / "ccc.pdf").write_bytes(b"%PDF-1.4\n")
    subprocess.run(["git", "add", "-f", "data/raw/leak.json", "ccc.pdf"], cwd=tmp_sandbox_repo, check=True)
    r5 = _gate("--hygiene-only")
    assert r5.returncode == 1 and "COPYRIGHT/BUILD HYGIENE VIOLATION" in (r5.stdout + r5.stderr)
    subprocess.run(["git", "rm", "-f", "--cached", "data/raw/leak.json", "ccc.pdf"], cwd=tmp_sandbox_repo, check=True)

    # 6. Truncated AUDIT_REPORT.md + malformed structural_index.json
    bad_doc = valid_base_structural_doc
    bad_doc["unexpected_key"] = True
    bad_doc["paragraphs"][0]["ccc_id"] = True
    errs = list(corpus_validator.iter_errors(bad_doc))
    assert any(e.validator == "additionalProperties" for e in errs)
    assert any(e.validator == "type" for e in errs)

    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        (tmp_sandbox_repo / doc).write_text("# Doc\n", encoding="utf-8")
    (tmp_sandbox_repo / "data" / "normalized").mkdir(parents=True, exist_ok=True)
    (tmp_sandbox_repo / "data" / "graph").mkdir(parents=True, exist_ok=True)
    (tmp_sandbox_repo / "data" / "provenance.lock.json").write_text('{"ok": true}\n', encoding="utf-8")
    (tmp_sandbox_repo / "data" / "normalized" / "paragraphs.jsonl").write_text('{"ccc_id": 1}\n', encoding="utf-8")
    (tmp_sandbox_repo / "data" / "graph" / "structural_index.json").write_text(
        json.dumps({"paragraphs": [{"ccc_id": cid, "primary_register": "R1_ONTOLOGY", "margin_cross_refs": []} for cid in range(1, 2866)]}),
        encoding="utf-8",
    )
    for sub, content in [
        ("Adjudicated", "\n".join(f"-- @provenance ccc_id={i} span=0..5 register=R1_ONTOLOGY" for i in range(1, 11))),
        ("Models", "\n".join(f"-- @non_trivial_witness\ntheorem w{i} : 1 ≠ 2 := by decide" for i in range(3))),
        ("Mutants", "\n".join(f"-- @mutant id=MUT-00{i+1}\ntheorem refutes_m{i} : ¬ False := by intro h; exact h" for i in range(3))),
        ("Structure", "def s : Nat := 1"),
    ]:
        d = tmp_sandbox_repo / "FormalCCC" / sub
        d.mkdir(parents=True, exist_ok=True)
        (d / "X.lean").write_text(content + "\n", encoding="utf-8")
    (tmp_sandbox_repo / "FormalCCC" / "GlobalCoherence.lean").write_text("def g : Nat := 1\n", encoding="utf-8")
    (tmp_sandbox_repo / "AUDIT_REPORT.md").write_bytes(b"X" * 3999)
    r6 = _gate("--phase", "4")
    assert r6.returncode == 1 and "AUDIT_REPORT.md appears incomplete (< 4 KB)." in (r6.stdout + r6.stderr)


@pytest.mark.tier4
@pytest.mark.phase(3)
def test_t4_e2e_05_full_corpus_2865_accounting_contract(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T4-E2E-05: Integrated audit of all 2,865 paragraphs under the Register-Aware Completion Contract."""
    assert set(structural_by_id.keys()) == set(range(1, 2866))
    reg_counts = Counter(node["primary_register"] for node in structural_by_id.values())
    assert set(reg_counts.keys()) == VALID_REGISTERS
    assert all(cnt > 0 for cnt in reg_counts.values())

    struct_ids: set[int] = set()
    for sf in _lean_files_under(repo_root / "FormalCCC" / "Structure"):
        raw = sf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(raw) == []
        for t in parse_provenance_tags(raw):
            struct_ids.add(t["ccc_id"])
        for tok in re.findall(r"(?<![0-9])\d+(?![0-9])", strip_lean_comments_and_strings_safe(raw)):
            val = int(tok)
            if 1 <= val <= 2865:
                struct_ids.add(val)
    assert set(range(1, 2866)).issubset(struct_ids)

    adj_files = _lean_files_under(repo_root / "FormalCCC" / "Adjudicated")
    model_files = _lean_files_under(repo_root / "FormalCCC" / "Models")
    mutant_files = _lean_files_under(repo_root / "FormalCCC" / "Mutants")
    assert adj_files and model_files and mutant_files

    adj_cids: set[int] = set()
    declared_structs: list[str] = []
    for af in adj_files:
        src = af.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == []
        assert find_vacuous_true_theorems(src) == []
        adj_cids.update(t["ccc_id"] for t in parse_provenance_tags(src))
        declared_structs.extend(extract_declared_structures(src))

    for cid, node in structural_by_id.items():
        if node["primary_register"] in {"R1_ONTOLOGY", "R2_SACRAMENTAL", "R3_DEONTIC"}:
            fm = node.get("formal_module")
            if fm:
                assert (repo_root / Path(*fm.split(".")).with_suffix(".lean")).is_file()
            else:
                assert cid in adj_cids, f"Paragraph {cid} ({node['primary_register']}) uncovered"

    models_stripped = "\n".join(
        strip_lean_comments_and_strings_safe(mf.read_text(encoding="utf-8"))
        for mf in model_files
    )
    for sname in declared_structs:
        assert re.search(rf"\b{re.escape(sname)}\b", models_stripped), (
            f"Adjudicated structure {sname} not instantiated in Models/"
        )


@pytest.mark.tier4
@pytest.mark.phase(4)
def test_t4_e2e_06_open_source_release_and_cold_repro_audit(
    repo_root: Path,
    state_data: dict[str, Any],
    structural_index: dict[str, Any],
    normalized_paragraphs: list[dict[str, Any]],
) -> None:
    """T4-E2E-06: End-to-end open-source ship readiness across REPRODUCE.md, AUDIT_REPORT.md, STATE.json, and Git."""
    repro = (repo_root / "REPRODUCE.md").read_text(encoding="utf-8")
    for tok in ("acquire_and_normalize.py", "provenance.lock.json", "lake build", "verify_gate.py", "--phase 4"):
        assert tok in repro
    for script_rel in set(re.findall(r"\bscripts/[A-Za-z0-9_.-]+\.py\b", repro)):
        assert (repo_root / script_rel).is_file(), f"Missing script referenced in REPRODUCE.md: {script_rel}"

    report_path = repo_root / "AUDIT_REPORT.md"
    assert report_path.is_file() and report_path.stat().st_size >= 4000
    report_raw = report_path.read_text(encoding="utf-8")
    report_no_commas = report_raw.replace(",", "")
    assert "2865" in report_no_commas
    for reg, cnt in Counter(p["primary_register"] for p in structural_index["paragraphs"]).items():
        assert str(cnt) in report_no_commas, f"Missing {reg}={cnt} in AUDIT_REPORT.md"

    norm_report = " ".join(report_raw.split())
    for rec in normalized_paragraphs:
        if rec["char_length"] >= 250:
            assert " ".join(rec["text"].split()) not in norm_report, (
                f"Copyright hygiene violation: verbatim paragraph {rec['ccc_id']} in AUDIT_REPORT.md"
            )

    for key in PHASE_KEYS:
        assert state_data["phases"][key]["status"] == "verified"

    ls_res = subprocess.run(["git", "ls-files"], cwd=repo_root, capture_output=True, text=True, check=False)
    assert ls_res.returncode == 0
    for line in ls_res.stdout.splitlines():
        rel = line.strip()
        assert not rel.startswith(("data/raw/", "data/normalized/", "data/cache/", ".lake/", "build/"))
        assert not rel.lower().endswith((".pdf", ".olean", ".ilean"))


@pytest.mark.tier4
@pytest.mark.always
def test_t4_e2e_07_automated_gate_progression(
    repo_root: Path,
    state_data: dict[str, Any],
    run_serialized_build: bool,
) -> None:
    """T4-E2E-07: Run verify_gate.py --hygiene-only and every verified phase (<2 unconditionally; >=2 with --run-build)."""
    gate = str(repo_root / "scripts" / "verify_gate.py")

    hyg = subprocess.run(
        [sys.executable, gate, "--hygiene-only"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert hyg.returncode == 0, hyg.stdout + hyg.stderr
    assert "[GATE PASSED — HYGIENE-ONLY]" in hyg.stdout

    verified_phase = compute_verified_phase(state_data)
    for phase_num in range(0, verified_phase + 1):
        if phase_num >= 2 and not run_serialized_build:
            continue
        res = subprocess.run(
            [sys.executable, gate, "--phase", str(phase_num)],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        assert res.returncode == 0, f"Gate {phase_num} failed:\n{res.stdout}\n{res.stderr}"
        assert f"[GATE PASSED — PHASE {phase_num}]" in res.stdout
