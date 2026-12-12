"""Phase 3 verification tests: F9-F12 Full-Corpus Pillars 1-4 and Gate 3."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from conftest import VALID_REGISTERS
from helpers.lean_inspector import (
    extract_declared_structures,
    extract_imports,
    find_epistemic_isolation_violations,
    find_forbidden_tokens,
    find_vacuous_true_theorems,
    parse_mutant_tags,
    parse_non_trivial_witness_tags,
    parse_provenance_tags,
    strip_lean_comments_and_strings_safe,
)

PILLAR_RANGES: dict[int, tuple[int, int]] = {
    1: (1, 1065),
    2: (1066, 1690),
    3: (1691, 2557),
    4: (2558, 2865),
}
SUBSTANTIVE_REGISTERS: frozenset[str] = frozenset({"R1_ONTOLOGY", "R2_SACRAMENTAL", "R3_DEONTIC"})


def _lean_files_under(subdir: Path) -> list[Path]:
    if not subdir.is_dir():
        return []
    return sorted(subdir.rglob("*.lean"), key=lambda p: p.as_posix())


def _pillar_for_cid(cid: int) -> int | None:
    for pillar, (lo, hi) in PILLAR_RANGES.items():
        if lo <= cid <= hi:
            return pillar
    return None


def _module_name_for_path(repo_root: Path, path: Path) -> str:
    rel = path.relative_to(repo_root).with_suffix("")
    return ".".join(rel.parts)


def _path_for_module_name(repo_root: Path, module_name: str) -> Path:
    return repo_root / Path(*module_name.split(".")).with_suffix(".lean")


def _structure_represented_ids(repo_root: Path) -> tuple[list[Path], set[int]]:
    struct_dir = repo_root / "FormalCCC" / "Structure"
    files = _lean_files_under(struct_dir)
    ids: set[int] = set()
    for sf in files:
        raw = sf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(raw) == [], f"Forbidden token in {sf.relative_to(repo_root)}"
        for t in parse_provenance_tags(raw):
            ids.add(t["ccc_id"])
        stripped = strip_lean_comments_and_strings_safe(raw)
        for tok in re.findall(r"(?<![0-9])\d+(?![0-9])", stripped):
            val = int(tok)
            if 1 <= val <= 2865:
                ids.add(val)
    return files, ids


def _pillars_from_path_hint(rel_posix: str) -> set[int]:
    lower = rel_posix.lower()
    matched: set[int] = set()
    if re.search(r"(?:^|[/_.-])(?:pillar_?1|part_?1|p1)(?:[/_.-]|$)", lower):
        matched.add(1)
    if re.search(r"(?:^|[/_.-])(?:pillar_?2|part_?2|p2)(?:[/_.-]|$)", lower):
        matched.add(2)
    if re.search(r"(?:^|[/_.-])(?:pillar_?3|part_?3|p3)(?:[/_.-]|$)", lower):
        matched.add(3)
    if re.search(r"(?:^|[/_.-])(?:pillar_?4|part_?4|p4)(?:[/_.-]|$)", lower):
        matched.add(4)
    return matched


def _classify_pillar_modules(repo_root: Path) -> dict[str, dict[int, list[Path]]]:
    """Map directory ('Adjudicated'|'BlindA'|'BlindB'|'Models'|'Mutants') -> pillar -> list[Path]."""
    formal = repo_root / "FormalCCC"
    result: dict[str, dict[int, list[Path]]] = {
        d: {1: [], 2: [], 3: [], 4: []}
        for d in ("Adjudicated", "BlindA", "BlindB", "Models", "Mutants")
    }
    module_pillars: dict[str, set[int]] = {}

    # Pass 1: Adjudicated, BlindA, BlindB via @provenance tags and path hints
    for dname in ("Adjudicated", "BlindA", "BlindB"):
        for lf in _lean_files_under(formal / dname):
            src = lf.read_text(encoding="utf-8")
            rel = lf.relative_to(repo_root).as_posix()
            pillars: set[int] = set()
            for tag in parse_provenance_tags(src):
                p = _pillar_for_cid(tag["ccc_id"])
                if p is not None:
                    pillars.add(p)
            if not pillars:
                pillars = _pillars_from_path_hint(rel)
            module_pillars[_module_name_for_path(repo_root, lf)] = pillars
            for p in sorted(pillars):
                result[dname][p].append(lf)

    # Pass 2: Models & Mutants via @provenance, target_ccc/attrs, imports of Adjudicated, and path hints
    for dname in ("Models", "Mutants"):
        for lf in _lean_files_under(formal / dname):
            src = lf.read_text(encoding="utf-8")
            rel = lf.relative_to(repo_root).as_posix()
            pillars: set[int] = set()
            for tag in parse_provenance_tags(src):
                p = _pillar_for_cid(tag["ccc_id"])
                if p is not None:
                    pillars.add(p)
            for mut in parse_mutant_tags(src):
                if mut.get("target_ccc"):
                    for num in re.findall(r"\d+", mut["target_ccc"]):
                        p = _pillar_for_cid(int(num))
                        if p is not None:
                            pillars.add(p)
            for wit in parse_non_trivial_witness_tags(src):
                for key in ("ccc_id", "ccc", "target_ccc", "bridges_ccc"):
                    val = wit["attrs"].get(key)
                    if val:
                        for num in re.findall(r"\d+", val):
                            p = _pillar_for_cid(int(num))
                            if p is not None:
                                pillars.add(p)
            for imp in extract_imports(src):
                if imp in module_pillars:
                    pillars.update(module_pillars[imp])
            if not pillars:
                pillars = _pillars_from_path_hint(rel)
            for p in sorted(pillars):
                result[dname][p].append(lf)

    return result


def _all_adjudicated_cids(repo_root: Path) -> set[int]:
    cids: set[int] = set()
    for lf in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated"):
        for tag in parse_provenance_tags(lf.read_text(encoding="utf-8")):
            cids.add(tag["ccc_id"])
    return cids


def _assert_pillar_structure_coverage(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
    pillar: int,
) -> None:
    lo, hi = PILLAR_RANGES[pillar]
    files, represented = _structure_represented_ids(repo_root)
    assert files, "FormalCCC/Structure/ contains no .lean modules"
    missing_struct = [cid for cid in range(lo, hi + 1) if cid not in represented]
    assert not missing_struct, (
        f"FormalCCC/Structure/ missing {len(missing_struct)} Pillar {pillar} IDs "
        f"(sample: {missing_struct[:10]})"
    )
    missing_idx = [
        cid
        for cid in range(lo, hi + 1)
        if cid not in structural_by_id or structural_by_id[cid].get("pillar") != pillar
    ]
    assert not missing_idx, (
        f"structural_index.json missing/mis-pillared Pillar {pillar} IDs (sample: {missing_idx[:10]})"
    )


def _assert_pillar_provenance_spans(
    files: list[Path],
    normalized_by_id: dict[int, dict[str, Any]],
    pillar: int,
) -> None:
    lo, hi = PILLAR_RANGES[pillar]
    assert files, f"Expected >= 1 Adjudicated/ module for Pillar {pillar}"
    tags_found = 0
    in_range_tags = 0
    for lf in files:
        tags = parse_provenance_tags(lf.read_text(encoding="utf-8"))
        for tag in tags:
            tags_found += 1
            cid = tag["ccc_id"]
            assert 1 <= cid <= 2865, f"Out-of-range ccc_id={cid} in {lf}"
            assert tag["register"] in VALID_REGISTERS, f"Invalid register in {lf}: {tag}"
            char_len = normalized_by_id[cid]["char_length"]
            assert 0 <= tag["span_start"] <= tag["span_end"] <= char_len, (
                f"Span overflow in {lf}:{tag['line']} for ccc_id={cid}: "
                f"{tag['span_start']}..{tag['span_end']} vs len {char_len}"
            )
            if lo <= cid <= hi:
                in_range_tags += 1
    assert tags_found >= 1 and in_range_tags >= 1, (
        f"Pillar {pillar} Adjudicated/ lacks @provenance tags in {lo}..{hi}"
    )


def _assert_pillar_models(files: list[Path], pillar: int) -> None:
    assert files, f"Expected >= 1 Models/ module for Pillar {pillar}"
    witnesses: list[dict[str, Any]] = []
    for mf in files:
        src = mf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {mf}"
        assert find_vacuous_true_theorems(src) == [], f"Vacuous True in {mf}"
        witnesses.extend(parse_non_trivial_witness_tags(src))
    assert len(witnesses) >= 1, f"Pillar {pillar} Models/ lacks @non_trivial_witness proof"
    for w in witnesses:
        assert not w["is_vacuous_true"], f"Pillar {pillar} witness vacuous: {w}"
        assert w["has_distinctness"], f"Pillar {pillar} witness lacks distinctness/cardinality > 1: {w}"


def _assert_pillar_mutants(files: list[Path], pillar: int) -> None:
    assert files, f"Expected >= 1 Mutants/ module for Pillar {pillar}"
    mutants: list[dict[str, Any]] = []
    for mf in files:
        src = mf.read_text(encoding="utf-8")
        assert find_forbidden_tokens(src) == [], f"Forbidden token in {mf}"
        assert find_vacuous_true_theorems(src) == [], f"Vacuous True in {mf}"
        mutants.extend(parse_mutant_tags(src))
    assert len(mutants) >= 1, f"Pillar {pillar} Mutants/ lacks @mutant refutation theorem"
    for m in mutants:
        assert m["id"].startswith("MUT-"), f"Invalid mutant ID in Pillar {pillar}: {m}"
        assert not m["is_vacuous_true"], f"Mutant {m['id']} vacuous True"
        assert m["has_refutes_prefix"], f"Mutant {m['id']} missing `refutes_` theorem name"
        assert m["has_negation_type"], f"Mutant {m['id']} lacks negation return type"


def _assert_pillar_no_forbidden_tokens(
    repo_root: Path,
    classified: dict[str, dict[int, list[Path]]],
    pillar: int,
) -> None:
    checked = 0
    for dname in ("BlindA", "BlindB", "Adjudicated", "Models", "Mutants"):
        for lf in classified[dname][pillar]:
            checked += 1
            findings = find_forbidden_tokens(lf.read_text(encoding="utf-8"))
            assert findings == [], f"Forbidden tokens in {lf.relative_to(repo_root)}: {findings}"
    assert checked >= 1, f"No Pillar {pillar} Lean files found to verify"


def _assert_pillar_blind_isolation(
    repo_root: Path,
    classified: dict[str, dict[int, list[Path]]],
    pillar: int,
) -> None:
    blind_a = classified["BlindA"][pillar]
    blind_b = classified["BlindB"][pillar]
    assert blind_a, f"Expected >= 1 BlindA/ file for Pillar {pillar}"
    assert blind_b, f"Expected >= 1 BlindB/ file for Pillar {pillar}"
    checked = 0
    for track in ("BlindA", "BlindB"):
        for lf in classified[track][pillar]:
            checked += 1
            rel = lf.relative_to(repo_root).as_posix()
            violations = find_epistemic_isolation_violations(rel, lf.read_text(encoding="utf-8"))
            assert violations == [], f"Epistemic isolation violation in {rel}: {violations}"
    assert checked >= 1, f"Expected >= 1 blind file checked for Pillar {pillar}"


def _assert_pillar_no_vacuous_adjudicated(
    repo_root: Path,
    classified: dict[str, dict[int, list[Path]]],
    pillar: int,
) -> None:
    adj_files = classified["Adjudicated"][pillar]
    assert adj_files, f"Expected >= 1 Adjudicated/ file for Pillar {pillar}"
    for lf in adj_files:
        vac = find_vacuous_true_theorems(lf.read_text(encoding="utf-8"))
        assert vac == [], f"Vacuous True theorems in {lf.relative_to(repo_root)}: {vac}"


def _assert_pillar_r1_r3_coverage(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
    pillar: int,
) -> None:
    lo, hi = PILLAR_RANGES[pillar]
    adj_cids = _all_adjudicated_cids(repo_root)
    assert any(lo <= cid <= hi for cid in adj_cids), (
        f"Pillar {pillar} has zero @provenance tags in FormalCCC/Adjudicated/"
    )

    uncovered: list[int] = []
    broken_modules: list[tuple[int, str]] = []
    for cid in range(lo, hi + 1):
        node = structural_by_id[cid]
        if node.get("primary_register") not in SUBSTANTIVE_REGISTERS:
            continue
        fm = node.get("formal_module")
        if fm:
            if not isinstance(fm, str) or not fm.startswith("FormalCCC."):
                broken_modules.append((cid, str(fm)))
                continue
            mod_path = _path_for_module_name(repo_root, fm)
            if not mod_path.is_file():
                broken_modules.append((cid, fm))
        elif cid not in adj_cids:
            uncovered.append(cid)

    assert not broken_modules, (
        f"Pillar {pillar} R1-R3 nodes point to missing formal_module(s): {broken_modules[:10]}"
    )
    assert not uncovered, (
        f"Pillar {pillar} R1-R3 nodes lack formal_module or Adjudicated @provenance: {uncovered[:10]}"
    )


# =============================================================================
# F9: Full-Corpus Pillar 1 Formalization (1..1065) — 10 tests
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f09_01_pillar1_structure_100_percent(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F09-01: FormalCCC/Structure/ accounts for 100% of 1..1065 (Prologue + Part 1)."""
    _assert_pillar_structure_coverage(repo_root, structural_by_id, 1)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f09_02_pillar1_clusters_across_topics(repo_root: Path) -> None:
    """T1-F09-02: Pillar 1 clusters span Creed, Trinity, Creation, Christology, Pneumatology/Church/Eschatology."""
    classified = _classify_pillar_modules(repo_root)
    adj_files = classified["Adjudicated"][1]
    assert adj_files, "Missing Pillar 1 Adjudicated/ modules"
    assert classified["Models"][1], "Missing Pillar 1 Models/ modules"
    assert classified["Mutants"][1], "Missing Pillar 1 Mutants/ modules"

    cids: set[int] = set()
    for lf in adj_files:
        for tag in parse_provenance_tags(lf.read_text(encoding="utf-8")):
            if 1 <= tag["ccc_id"] <= 1065:
                cids.add(tag["ccc_id"])

    topic_bands = [
        ("Creed/Revelation", 26, 231),
        ("Trinity", 232, 267),
        ("Creation/Fall", 279, 421),
        ("Christology", 422, 682),
        ("Pneumatology/Church/Eschatology", 683, 1065),
    ]
    covered_bands = [name for name, lo, hi in topic_bands if any(lo <= c <= hi for c in cids)]
    assert len(covered_bands) >= 4, (
        f"Expected Pillar 1 Adjudicated/ coverage across >= 4 doctrinal bands, covered: {covered_bands}"
    )


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f09_03_pillar1_adjudicated_provenance_spans(
    repo_root: Path,
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F09-03: Pillar 1 Adjudicated/ modules have valid @provenance tags and char spans."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_provenance_spans(classified["Adjudicated"][1], normalized_by_id, 1)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f09_04_pillar1_models_non_trivial(repo_root: Path) -> None:
    """T1-F09-04: Pillar 1 Models/ export @non_trivial_witness proofs with distinctness."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_models(classified["Models"][1], 1)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f09_05_pillar1_mutants_refuted(repo_root: Path) -> None:
    """T1-F09-05: Pillar 1 Mutants/ export @mutant positive refutation theorems."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_mutants(classified["Mutants"][1], 1)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f09_01_pillar1_prologue_boundary_1_to_25(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F09-01: Prologue 1..25 maps to pillar=1 with 'Prologue' hierarchy and valid refs."""
    _, represented = _structure_represented_ids(repo_root)
    for cid in range(1, 26):
        node = structural_by_id[cid]
        assert node["pillar"] == 1
        assert "Prologue" in node["hierarchy_path"][0]
        assert cid in represented
        for ref in node["margin_cross_refs"]:
            assert 1 <= ref <= 2865 and ref != cid


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f09_02_pillar1_zero_forbidden_tokens(repo_root: Path) -> None:
    """T2-F09-02: Zero sorry/admit/axiom/opaque/constant/sorryAx in Pillar 1 Lean files."""
    _assert_pillar_no_forbidden_tokens(repo_root, _classify_pillar_modules(repo_root), 1)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f09_03_pillar1_blind_isolation(repo_root: Path) -> None:
    """T2-F09-03: Zero BlindA <-> BlindB/Adjudicated cross-references in Pillar 1."""
    _assert_pillar_blind_isolation(repo_root, _classify_pillar_modules(repo_root), 1)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f09_04_pillar1_zero_vacuous_true(repo_root: Path) -> None:
    """T2-F09-04: Zero vacuous True theorems in Pillar 1 Adjudicated/."""
    _assert_pillar_no_vacuous_adjudicated(repo_root, _classify_pillar_modules(repo_root), 1)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f09_05_pillar1_r1_r3_formal_coverage(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F09-05: Every Pillar 1 R1..R3 paragraph maps to valid formal_module or Adjudicated @provenance."""
    _assert_pillar_r1_r3_coverage(repo_root, structural_by_id, 1)


# =============================================================================
# F10: Full-Corpus Pillar 2 Formalization (1066..1690) — 10 tests
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f10_01_pillar2_structure_100_percent(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F10-01: FormalCCC/Structure/ accounts for 100% of 1066..1690."""
    _assert_pillar_structure_coverage(repo_root, structural_by_id, 2)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f10_02_pillar2_clusters_sacramental_economy(repo_root: Path) -> None:
    """T1-F10-02: Pillar 2 clusters cover Liturgy, Sacramental Economy, and Sacraments/Sacramentals."""
    classified = _classify_pillar_modules(repo_root)
    adj_files = classified["Adjudicated"][2]
    assert adj_files, "Missing Pillar 2 Adjudicated/ modules"
    assert classified["Models"][2], "Missing Pillar 2 Models/ modules"
    assert classified["Mutants"][2], "Missing Pillar 2 Mutants/ modules"

    cids: set[int] = set()
    for lf in adj_files:
        for tag in parse_provenance_tags(lf.read_text(encoding="utf-8")):
            if 1066 <= tag["ccc_id"] <= 1690:
                cids.add(tag["ccc_id"])

    bands = [
        ("Economy/Liturgy", 1066, 1209),
        ("Initiation (Baptism/Confirmation/Eucharist)", 1210, 1419),
        ("Healing (Penance/Anointing)", 1420, 1532),
        ("Service/Sacramentals (Orders/Matrimony/Funerals)", 1533, 1690),
    ]
    covered = [name for name, lo, hi in bands if any(lo <= c <= hi for c in cids)]
    assert len(covered) >= 3, f"Expected Pillar 2 coverage across >= 3 bands, covered: {covered}"


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f10_03_pillar2_adjudicated_provenance_spans(
    repo_root: Path,
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F10-03: Pillar 2 Adjudicated/ @provenance tags reference valid 1066..1690 spans."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_provenance_spans(classified["Adjudicated"][2], normalized_by_id, 2)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f10_04_pillar2_models_non_trivial(repo_root: Path) -> None:
    """T1-F10-04: Pillar 2 Models/ export @non_trivial_witness distinguishing valid/licit/fruitful states."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_models(classified["Models"][2], 2)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f10_05_pillar2_mutants_refuted(repo_root: Path) -> None:
    """T1-F10-05: Pillar 2 Mutants/ export @mutant refutation theorems."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_mutants(classified["Mutants"][2], 2)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f10_01_pillar2_boundaries_1066_1690(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F10-01: Pillar 2 boundary check at 1065/1066 and 1690/1691."""
    _, represented = _structure_represented_ids(repo_root)
    assert structural_by_id[1065]["pillar"] == 1
    assert structural_by_id[1066]["pillar"] == 2
    assert structural_by_id[1690]["pillar"] == 2
    assert structural_by_id[1691]["pillar"] == 3
    assert 1066 in represented and 1690 in represented


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f10_02_pillar2_zero_forbidden_tokens(repo_root: Path) -> None:
    """T2-F10-02: Zero sorry/admit/axiom/opaque/constant/sorryAx in Pillar 2 Lean files."""
    _assert_pillar_no_forbidden_tokens(repo_root, _classify_pillar_modules(repo_root), 2)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f10_03_pillar2_blind_isolation(repo_root: Path) -> None:
    """T2-F10-03: Zero BlindA <-> BlindB/Adjudicated cross-references in Pillar 2."""
    _assert_pillar_blind_isolation(repo_root, _classify_pillar_modules(repo_root), 2)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f10_04_pillar2_zero_vacuous_true(repo_root: Path) -> None:
    """T2-F10-04: Zero vacuous True theorems in Pillar 2 Adjudicated/."""
    _assert_pillar_no_vacuous_adjudicated(repo_root, _classify_pillar_modules(repo_root), 2)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f10_05_pillar2_r1_r3_formal_coverage(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F10-05: Every Pillar 2 R1..R3 paragraph maps to valid formal_module or Adjudicated @provenance."""
    _assert_pillar_r1_r3_coverage(repo_root, structural_by_id, 2)


# =============================================================================
# F11: Full-Corpus Pillar 3 Formalization (1691..2557) — 12 tests
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f11_01_pillar3_structure_100_percent(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F11-01: FormalCCC/Structure/ accounts for 100% of 1691..2557."""
    _assert_pillar_structure_coverage(repo_root, structural_by_id, 3)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f11_02_pillar3_clusters_morals_and_decalogue(repo_root: Path) -> None:
    """T1-F11-02: Pillar 3 clusters cover Beatitudes, Moral Acts, Conscience, Law/Grace, and Decalogue."""
    classified = _classify_pillar_modules(repo_root)
    adj_files = classified["Adjudicated"][3]
    assert adj_files, "Missing Pillar 3 Adjudicated/ modules"
    assert classified["Models"][3], "Missing Pillar 3 Models/ modules"
    assert classified["Mutants"][3], "Missing Pillar 3 Mutants/ modules"

    cids: set[int] = set()
    for lf in adj_files:
        for tag in parse_provenance_tags(lf.read_text(encoding="utf-8")):
            if 1691 <= tag["ccc_id"] <= 2557:
                cids.add(tag["ccc_id"])

    bands = [
        ("Beatitudes/Freedom/Moral Acts/Conscience/Virtues", 1691, 1876),
        ("Social Justice/Law & Grace", 1877, 2051),
        ("Ten Commandments (1-3)", 2052, 2195),
        ("Ten Commandments (4-10)", 2196, 2557),
    ]
    covered = [name for name, lo, hi in bands if any(lo <= c <= hi for c in cids)]
    assert len(covered) >= 3, f"Expected Pillar 3 coverage across >= 3 bands, covered: {covered}"


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f11_03_pillar3_2267_and_2436_provenance_spans(
    repo_root: Path,
    normalized_by_id: dict[int, dict[str, Any]],
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F11-03: CCC 2267 (2018 rev) & 2436 (sent. 1 restored) have valid @provenance spans within updated lengths."""
    assert normalized_by_id[2267]["char_length"] == 933
    assert structural_by_id[2267]["char_length"] == 933
    assert 2306 in structural_by_id[2267]["margin_cross_refs"]
    assert normalized_by_id[2436]["char_length"] == 269
    assert structural_by_id[2436]["char_length"] == 269

    tags_by_cid: dict[int, list[dict[str, Any]]] = {2267: [], 2436: []}
    for lf in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated"):
        for tag in parse_provenance_tags(lf.read_text(encoding="utf-8")):
            if tag["ccc_id"] in tags_by_cid:
                tags_by_cid[tag["ccc_id"]].append(tag)

    for cid in (2267, 2436):
        assert tags_by_cid[cid], f"Expected explicit @provenance tag for CCC {cid} in Adjudicated/"
        max_len = normalized_by_id[cid]["char_length"]
        for tag in tags_by_cid[cid]:
            assert 0 <= tag["span_start"] <= tag["span_end"] <= max_len, (
                f"Invalid span for CCC {cid}: {tag} (char_length={max_len})"
            )


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f11_04_pillar3_models_non_trivial(repo_root: Path) -> None:
    """T1-F11-04: Pillar 3 Models/ export @non_trivial_witness distinguishing moral objects/culpability."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_models(classified["Models"][3], 3)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f11_05_pillar3_mutants_refuted(repo_root: Path) -> None:
    """T1-F11-05: Pillar 3 Mutants/ export @mutant refutation theorems."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_mutants(classified["Mutants"][3], 3)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f11_06_conscience_pair_1786_1799_distinct_ids(
    repo_root: Path,
    normalized_by_id: dict[int, dict[str, Any]],
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F11-06: Conscience pair 1786 (Body) & 1799 (In Brief) preserves distinct provenance IDs."""
    n1786, n1799 = structural_by_id[1786], structural_by_id[1799]
    assert n1786["is_in_brief"] is False
    assert n1799["is_in_brief"] is True
    assert n1786["text_sha256"] == n1799["text_sha256"] == normalized_by_id[1786]["text_sha256"]
    assert 1786 in n1799.get("summarizes_body_ids", [])
    assert 1799 in n1786.get("summarized_by_in_brief_ids", [])

    _, represented = _structure_represented_ids(repo_root)
    assert 1786 in represented and 1799 in represented

    adj_cids = _all_adjudicated_cids(repo_root)
    if 1786 in adj_cids or 1799 in adj_cids:
        # Both body and In Brief should remain distinctly identified when formally modeled
        assert 1786 in adj_cids or n1786.get("formal_module")
        assert 1799 in adj_cids or n1799.get("formal_module")


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f11_01_pillar3_boundaries_1691_2557(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F11-01: Pillar 3 boundary check at 1690/1691 and 2557/2558."""
    _, represented = _structure_represented_ids(repo_root)
    assert structural_by_id[1690]["pillar"] == 2
    assert structural_by_id[1691]["pillar"] == 3
    assert structural_by_id[2557]["pillar"] == 3
    assert structural_by_id[2558]["pillar"] == 4
    assert 1691 in represented and 2557 in represented


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f11_02_pillar3_zero_forbidden_tokens(repo_root: Path) -> None:
    """T2-F11-02: Zero sorry/admit/axiom/opaque/constant/sorryAx in Pillar 3 Lean files."""
    _assert_pillar_no_forbidden_tokens(repo_root, _classify_pillar_modules(repo_root), 3)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f11_03_pillar3_blind_isolation(repo_root: Path) -> None:
    """T2-F11-03: Zero BlindA <-> BlindB/Adjudicated cross-references in Pillar 3."""
    _assert_pillar_blind_isolation(repo_root, _classify_pillar_modules(repo_root), 3)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f11_04_pillar3_zero_vacuous_true(repo_root: Path) -> None:
    """T2-F11-04: Zero vacuous True theorems in Pillar 3 Adjudicated/."""
    _assert_pillar_no_vacuous_adjudicated(repo_root, _classify_pillar_modules(repo_root), 3)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f11_05_global_provenance_no_span_overflow(
    formal_tree_lean_files: list[Path],
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F11-05: Negative span-overflow check: zero @provenance tags cite end > char_length or start > end."""
    assert formal_tree_lean_files, "No .lean files found under FormalCCC/"
    total_tags = 0
    for lf in formal_tree_lean_files:
        for tag in parse_provenance_tags(lf.read_text(encoding="utf-8")):
            total_tags += 1
            cid = tag["ccc_id"]
            assert 1 <= cid <= 2865, f"Invalid ccc_id={cid} in {lf}:{tag['line']}"
            max_len = normalized_by_id[cid]["char_length"]
            assert 0 <= tag["span_start"] <= tag["span_end"] <= max_len, (
                f"Span overflow in {lf}:{tag['line']} for ccc_id={cid}: "
                f"{tag['span_start']}..{tag['span_end']} > {max_len}"
            )
    assert total_tags >= 10, f"Expected >= 10 @provenance tags across FormalCCC/, found {total_tags}"


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f11_06_pillar3_r1_r3_formal_coverage(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F11-06: Every Pillar 3 R1..R3 paragraph maps to valid formal_module or Adjudicated @provenance."""
    _assert_pillar_r1_r3_coverage(repo_root, structural_by_id, 3)


# =============================================================================
# F12: Full-Corpus Pillar 4 Formalization (2558..2865) & Gate 3 — 10 tests
# =============================================================================


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f12_01_pillar4_structure_and_81st_in_brief_block(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F12-01: FormalCCC/Structure/ accounts for 100% of 2558..2865 including 81st In Brief block 2857..2865."""
    _assert_pillar_structure_coverage(repo_root, structural_by_id, 4)
    assert structural_by_id[2856]["is_in_brief"] is False
    for cid in range(2857, 2866):
        assert structural_by_id[cid]["is_in_brief"] is True, (
            f"Paragraph {cid} in 81st In Brief block must have is_in_brief=True"
        )
        assert structural_by_id[cid]["pillar"] == 4


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f12_02_pillar4_r1_r3_clauses_substantive(
    repo_root: Path,
    normalized_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F12-02: Pillar 4 R1/R3 clauses are formalized in Adjudicated/ with Models/ and Mutants/ coverage."""
    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_provenance_spans(classified["Adjudicated"][4], normalized_by_id, 4)
    _assert_pillar_models(classified["Models"][4], 4)
    _assert_pillar_mutants(classified["Mutants"][4], 4)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f12_03_pillar4_r4_pastoral_anchored_no_vacuous_true(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F12-03: Pillar 4 R4_PASTORAL paragraphs anchored in Structure/ with zero vacuous True in Adjudicated/."""
    r4_ids = [
        cid
        for cid in range(2558, 2866)
        if structural_by_id[cid].get("primary_register") == "R4_PASTORAL"
    ]
    assert len(r4_ids) >= 1, "Expected R4_PASTORAL paragraphs in Pillar 4 (2558..2865)"
    _, represented = _structure_represented_ids(repo_root)
    missing = [cid for cid in r4_ids if cid not in represented]
    assert not missing, f"Pillar 4 R4_PASTORAL IDs missing in Structure/: {missing[:10]}"

    classified = _classify_pillar_modules(repo_root)
    _assert_pillar_no_vacuous_adjudicated(repo_root, classified, 4)


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f12_04_full_corpus_2865_register_aware_accounting(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T1-F12-04: All 2,865 paragraphs (1..2865) satisfy the Register-Aware Completion Contract."""
    assert len(structural_by_id) == 2865
    _, represented = _structure_represented_ids(repo_root)
    assert set(range(1, 2866)).issubset(represented)

    for pillar in (1, 2, 3, 4):
        _assert_pillar_r1_r3_coverage(repo_root, structural_by_id, pillar)

    for lf in _lean_files_under(repo_root / "FormalCCC" / "Adjudicated"):
        assert find_vacuous_true_theorems(lf.read_text(encoding="utf-8")) == [], (
            f"Vacuous True theorem found in {lf.relative_to(repo_root)}"
        )


@pytest.mark.tier1
@pytest.mark.phase(3)
def test_t1_f12_05_state_phase3_verified_and_gate3(
    repo_root: Path,
    state_data: dict[str, Any],
    run_serialized_build: bool,
) -> None:
    """T1-F12-05: STATE.json shows phase_3 verified; verify_gate --hygiene-only passes (and --phase 3 under --run-build)."""
    p3 = state_data["phases"]["phase_3_full_corpus_pillar_formalization"]
    assert p3["status"] == "verified", f"Expected phase_3 verified, got {p3}"

    hygiene_res = subprocess.run(
        [sys.executable, str(repo_root / "scripts" / "verify_gate.py"), "--hygiene-only"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert hygiene_res.returncode == 0, hygiene_res.stdout + hygiene_res.stderr
    assert "[GATE PASSED — HYGIENE-ONLY]" in hygiene_res.stdout

    if run_serialized_build:
        gate_res = subprocess.run(
            [sys.executable, str(repo_root / "scripts" / "verify_gate.py"), "--phase", "3"],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        assert gate_res.returncode == 0, gate_res.stdout + gate_res.stderr
        assert "[GATE PASSED — PHASE 3]" in gate_res.stdout


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f12_01_pillar4_boundaries_2558_2865(
    repo_root: Path,
    structural_by_id: dict[int, dict[str, Any]],
) -> None:
    """T2-F12-01: BVA on Pillar 4 boundaries 2557/2558 and 2865."""
    _, represented = _structure_represented_ids(repo_root)
    assert structural_by_id[2557]["pillar"] == 3
    assert structural_by_id[2558]["pillar"] == 4
    assert structural_by_id[2865]["pillar"] == 4
    assert structural_by_id[2865]["is_in_brief"] is True
    assert 2558 in represented and 2865 in represented


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f12_02_anti_vacuity_scan_all_adjudicated(repo_root: Path) -> None:
    """T2-F12-02: Anti-vacuity scan across ALL FormalCCC/Adjudicated/**/*.lean."""
    adj_files = _lean_files_under(repo_root / "FormalCCC" / "Adjudicated")
    assert adj_files, "No .lean files found under FormalCCC/Adjudicated/"
    for lf in adj_files:
        vac = find_vacuous_true_theorems(lf.read_text(encoding="utf-8"))
        assert vac == [], f"Vacuous True theorem(s) in {lf.relative_to(repo_root)}: {vac}"


@pytest.mark.tier2
@pytest.mark.always
def test_t2_f12_03_sandbox_empty_models_or_structure_fails_phase3(tmp_sandbox_repo: Path) -> None:
    """T2-F12-03: Sandbox test verifying empty Models/ or Structure/ fails verify_gate --phase 3 (without lakefile)."""
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        (tmp_sandbox_repo / doc).write_text(f"# {doc}\nPlaceholder.\n", encoding="utf-8")

    data_dir = tmp_sandbox_repo / "data"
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

    formal = tmp_sandbox_repo / "FormalCCC"
    for sub in ("Adjudicated", "Models", "Mutants", "Structure"):
        (formal / sub).mkdir(parents=True, exist_ok=True)

    prov = "\n".join(f"-- @provenance ccc_id={i} span=0..5 register=R1_ONTOLOGY" for i in range(1, 11))
    wit = "\n".join(f"-- @non_trivial_witness id=W{i}\ntheorem w{i} : 1 ≠ 2 := by decide" for i in range(3))
    mut = "\n".join(
        f"-- @mutant id=MUT-00{i+1}\ntheorem refutes_m{i} : ¬ False := by intro h; exact h"
        for i in range(3)
    )
    (formal / "Adjudicated" / "A.lean").write_text(prov + "\n" + wit + "\n", encoding="utf-8")
    (formal / "Mutants" / "Mu.lean").write_text(mut + "\n", encoding="utf-8")
    (formal / "Structure" / "S.lean").write_text("def s : Nat := 1\n", encoding="utf-8")

    # Empty Models/ -> fails Phase 3
    res_no_models = subprocess.run(
        [sys.executable, str(tmp_sandbox_repo / "scripts" / "verify_gate.py"), "--phase", "3"],
        cwd=tmp_sandbox_repo,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_no_models.returncode == 1
    assert "Phase 3 requires Lean modules in FormalCCC/Models/" in (
        res_no_models.stdout + res_no_models.stderr
    )

    # Restore Models/, remove Structure/ file -> fails Phase 3
    (formal / "Models" / "Mo.lean").write_text(wit + "\n", encoding="utf-8")
    (formal / "Structure" / "S.lean").unlink()
    res_no_struct = subprocess.run(
        [sys.executable, str(tmp_sandbox_repo / "scripts" / "verify_gate.py"), "--phase", "3"],
        cwd=tmp_sandbox_repo,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_no_struct.returncode == 1
    assert "Phase 3 requires Lean modules in FormalCCC/Structure/" in (
        res_no_struct.stdout + res_no_struct.stderr
    )


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f12_04_pillar4_zero_forbidden_tokens(repo_root: Path) -> None:
    """T2-F12-04: Zero sorry/admit/axiom/opaque/constant/sorryAx across Pillar 4 Lean files."""
    _assert_pillar_no_forbidden_tokens(repo_root, _classify_pillar_modules(repo_root), 4)


@pytest.mark.tier2
@pytest.mark.phase(3)
def test_t2_f12_05_every_adjudicated_structure_instantiated_in_models(repo_root: Path) -> None:
    """T2-F12-05: Every structure/class declared in Adjudicated/ is referenced/instantiated in Models/."""
    adj_files = _lean_files_under(repo_root / "FormalCCC" / "Adjudicated")
    model_files = _lean_files_under(repo_root / "FormalCCC" / "Models")
    assert adj_files and model_files

    declared_structs: list[tuple[Path, str]] = []
    for lf in adj_files:
        for sname in extract_declared_structures(lf.read_text(encoding="utf-8")):
            declared_structs.append((lf, sname))

    assert declared_structs, "Expected >= 1 structure/class declaration in FormalCCC/Adjudicated/"
    models_stripped = "\n".join(
        strip_lean_comments_and_strings_safe(mf.read_text(encoding="utf-8"))
        for mf in model_files
    )
    missing = [
        (lf.relative_to(repo_root).as_posix(), sname)
        for lf, sname in declared_structs
        if not re.search(rf"\b{re.escape(sname)}\b", models_stripped)
    ]
    assert not missing, (
        f"Adjudicated structure(s)/class(es) lacking instantiation/reference in Models/: {missing}"
    )
