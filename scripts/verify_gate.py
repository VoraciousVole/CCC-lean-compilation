#!/usr/bin/env python3
"""
Objective Phase Gatekeeper & Hygiene Verifier for CCC-lean-compilation.

Enforces:
1. Open-source copyright & Git hygiene (no raw full-text dumps or PDFs tracked in Git).
2. Epistemic isolation (BlindA never imports BlindB/Adjudicated; BlindB never imports BlindA/Adjudicated).
3. Zero 'Verification Theater' (comment-stripped Lean 4 AST/token scan blocking `sorry`, `admit`, and custom `axiom`).
4. Phase 0..4 structural coverage (all 2,865 paragraphs 1..2865), provenance tags, non-triviality witnesses,
   implicit premise tags, mutant refutation theorems, and clean `lake build`.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_PARAGRAPHS = set(range(1, 2866))
VALID_REGISTERS = {"R1_ONTOLOGY", "R2_SACRAMENTAL", "R3_DEONTIC", "R4_PASTORAL"}

FORBIDDEN_GIT_PREFIXES = ("data/raw/", "data/normalized/", "data/cache/", ".lake/")
FORBIDDEN_GIT_SUFFIXES = (".pdf", ".olean", ".ilean")


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 line comments (-- ...), nested block comments (/- ... -/), and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def check_git_hygiene(errors: list[str]) -> None:
    res = subprocess.run(
        ["git", "ls-files"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        errors.append(f"Git check failed: {res.stderr.strip()}")
        return

    for rel in res.stdout.splitlines():
        rel_clean = rel.strip()
        if not rel_clean:
            continue
        if rel_clean.startswith(FORBIDDEN_GIT_PREFIXES):
            errors.append(
                f"COPYRIGHT/BUILD HYGIENE VIOLATION: Forbidden path tracked in Git: {rel_clean}"
            )
        if rel_clean.lower().endswith(FORBIDDEN_GIT_SUFFIXES):
            errors.append(
                f"COPYRIGHT/BUILD HYGIENE VIOLATION: Forbidden file type tracked in Git: {rel_clean}"
            )


def scan_lean_files(require_substantive: bool, errors: list[str]) -> dict[str, int]:
    formal_dir = REPO_ROOT / "FormalCCC"
    lean_files = sorted(formal_dir.rglob("*.lean")) if formal_dir.exists() else []

    stats = {
        "lean_files": len(lean_files),
        "provenance_tags": 0,
        "non_trivial_witnesses": 0,
        "mutant_refutations": 0,
        "implicit_premises": 0,
    }

    forbidden_token_re = re.compile(r"\b(sorry|admit|axiom)\b")

    for lf in lean_files:
        rel = lf.relative_to(REPO_ROOT).as_posix()
        raw = lf.read_text(encoding="utf-8")

        stats["provenance_tags"] += len(re.findall(r"@provenance\b", raw))
        stats["non_trivial_witnesses"] += len(re.findall(r"@non_trivial_witness\b", raw))
        stats["mutant_refutations"] += len(re.findall(r"@mutant\b", raw))
        stats["implicit_premises"] += len(re.findall(r"@implicit_premise\b", raw))

        stripped = strip_lean_comments_and_strings(raw)

        for line_no, line in enumerate(stripped.splitlines(), start=1):
            for match in forbidden_token_re.finditer(line):
                tok = match.group(1)
                errors.append(
                    f"VERIFICATION THEATER VIOLATION: Forbidden `{tok}` in {rel}:{line_no}"
                )

            if rel.startswith("FormalCCC/BlindA/"):
                if re.search(r"\bFormalCCC\.(BlindB|Adjudicated)\b", line):
                    errors.append(
                        f"EPISTEMIC ISOLATION VIOLATION: BlindA references BlindB/Adjudicated in {rel}:{line_no}"
                    )
            elif rel.startswith("FormalCCC/BlindB/"):
                if re.search(r"\bFormalCCC\.(BlindA|Adjudicated)\b", line):
                    errors.append(
                        f"EPISTEMIC ISOLATION VIOLATION: BlindB references BlindA/Adjudicated in {rel}:{line_no}"
                    )

    if require_substantive and stats["lean_files"] == 0:
        errors.append("No .lean files found under FormalCCC/.")

    return stats


def check_phase_0(errors: list[str]) -> None:
    for doc in ("ARCHITECTURE.md", "EXECUTION_PLAN.md", "REPRODUCE.md"):
        if not (REPO_ROOT / doc).is_file():
            errors.append(f"Phase 0 missing required document: {doc}")

    lock_path = REPO_ROOT / "data" / "provenance.lock.json"
    if not lock_path.is_file():
        errors.append("Phase 0 missing data/provenance.lock.json")
    else:
        try:
            lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
            if not lock_data:
                errors.append("data/provenance.lock.json is empty")
        except Exception as exc:
            errors.append(f"Invalid JSON in data/provenance.lock.json: {exc}")

    norm_dir = REPO_ROOT / "data" / "normalized"
    if not norm_dir.exists() or not any(norm_dir.iterdir()):
        errors.append("Phase 0 missing normalized corpus under gitignored data/normalized/")


def check_phase_1(errors: list[str]) -> None:
    idx_path = REPO_ROOT / "data" / "graph" / "structural_index.json"
    if not idx_path.is_file():
        errors.append("Phase 1 missing data/graph/structural_index.json")
        return

    try:
        data = json.loads(idx_path.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"Invalid JSON in structural_index.json: {exc}")
        return

    paragraphs = data.get("paragraphs", [])
    seen_ids: set[int] = set()
    for p in paragraphs:
        cid = p.get("ccc_id")
        if not isinstance(cid, int) or cid not in EXPECTED_PARAGRAPHS:
            errors.append(f"Invalid ccc_id in structural_index.json: {cid}")
            continue
        if cid in seen_ids:
            errors.append(f"Duplicate ccc_id in structural_index.json: {cid}")
        seen_ids.add(cid)

        reg = p.get("primary_register")
        if reg not in VALID_REGISTERS:
            errors.append(f"Paragraph {cid} has invalid primary_register: {reg}")

        for ref in p.get("margin_cross_refs", []):
            if ref not in EXPECTED_PARAGRAPHS:
                errors.append(f"Paragraph {cid} has out-of-range margin_cross_ref: {ref}")

    missing = EXPECTED_PARAGRAPHS - seen_ids
    if missing:
        sample = sorted(missing)[:15]
        errors.append(
            f"Incomplete paragraph coverage: missing {len(missing)} paragraphs (e.g., {sample})"
        )


def run_lake_build(errors: list[str]) -> None:
    if not ((REPO_ROOT / "lakefile.lean").is_file() or (REPO_ROOT / "lakefile.toml").is_file()):
        errors.append("Missing lakefile.lean or lakefile.toml at repository root.")
        return

    res = subprocess.run(
        ["lake", "build"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        tail = "\n".join((res.stdout + "\n" + res.stderr).splitlines()[-40:])
        errors.append(f"`lake build` failed (exit {res.returncode}):\n{tail}")


def check_phase_2(stats: dict[str, int], errors: list[str]) -> None:
    if stats["provenance_tags"] < 10:
        errors.append(
            f"Phase 2 expects substantive @provenance tags across pilot clusters (found {stats['provenance_tags']})."
        )
    if stats["non_trivial_witnesses"] < 3:
        errors.append(
            f"Phase 2 requires >= 3 @non_trivial_witness models across the 3 cross-register pilots (found {stats['non_trivial_witnesses']})."
        )
    if stats["mutant_refutations"] < 3:
        errors.append(
            f"Phase 2 requires >= 3 @mutant refutation theorems across the 3 pilots (found {stats['mutant_refutations']})."
        )


def check_phase_3(stats: dict[str, int], errors: list[str]) -> None:
    check_phase_2(stats, errors)
    for subdir in ("Adjudicated", "Models", "Mutants", "Structure"):
        p = REPO_ROOT / "FormalCCC" / subdir
        if not p.exists() or not list(p.rglob("*.lean")):
            errors.append(f"Phase 3 requires Lean modules in FormalCCC/{subdir}/")


def check_phase_4(stats: dict[str, int], errors: list[str]) -> None:
    check_phase_3(stats, errors)
    global_mod = REPO_ROOT / "FormalCCC" / "GlobalCoherence.lean"
    if not global_mod.is_file():
        errors.append("Phase 4 missing top-level FormalCCC/GlobalCoherence.lean")

    report = REPO_ROOT / "AUDIT_REPORT.md"
    if not report.is_file():
        errors.append("Phase 4 missing final AUDIT_REPORT.md")
    elif report.stat().st_size < 4000:
        errors.append("AUDIT_REPORT.md appears incomplete (< 4 KB).")


def main() -> int:
    parser = argparse.ArgumentParser(description="CCC Formal Audit Phase Gatekeeper")
    parser.add_argument("--phase", type=int, choices=[0, 1, 2, 3, 4], help="Phase gate to verify (0..4)")
    parser.add_argument(
        "--hygiene-only",
        action="store_true",
        help="Run only Git copyright hygiene, epistemic isolation, and zero-sorry/axiom scans",
    )
    args = parser.parse_args()

    if not args.hygiene_only and args.phase is None:
        parser.error("Specify either --phase <0..4> or --hygiene-only")

    errors: list[str] = []
    check_git_hygiene(errors)
    stats = scan_lean_files(
        require_substantive=(not args.hygiene_only and (args.phase or 0) >= 2),
        errors=errors,
    )

    if not args.hygiene_only and args.phase is not None:
        if args.phase >= 0:
            check_phase_0(errors)
        if args.phase >= 1:
            check_phase_1(errors)
        if args.phase >= 2:
            run_lake_build(errors)
            check_phase_2(stats, errors)
        if args.phase >= 3:
            check_phase_3(stats, errors)
        if args.phase >= 4:
            check_phase_4(stats, errors)

    label = "HYGIENE-ONLY" if args.hygiene_only else f"PHASE {args.phase}"
    if errors:
        print(f"[GATE FAILED — {label}] ({len(errors)} issue(s)):")
        for err in errors:
            print(f"  - {err}")
        return 1

    print(
        f"[GATE PASSED — {label}] "
        f"lean_files={stats['lean_files']} "
        f"provenance_tags={stats['provenance_tags']} "
        f"non_trivial_witnesses={stats['non_trivial_witnesses']} "
        f"mutant_refutations={stats['mutant_refutations']} "
        f"implicit_premises={stats['implicit_premises']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
