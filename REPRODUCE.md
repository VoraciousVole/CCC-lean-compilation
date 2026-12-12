# Cold Reproduction Guide — `CCC-lean-compilation`

This guide provides exact, deterministic steps to reproduce the corpus acquisition, SHA-256 verification, text normalization, Lean 4 compilation, and objective phase-gate verification from a fresh clone of `CCC-lean-compilation` without redistributing copyrighted raw full-text CCC dumps in Git.

---

## Prerequisites

- Linux (`x86_64` or compatible `elan` target) with outbound HTTPS access to:
  - `elan.lean-lang.org` / Lean release mirrors
  - `raw.githubusercontent.com` / `github.com`
  - `www.vatican.va`
- `git`, `curl`, and **Python 3.12+** (`3.12.16` verified).

---

## Step 1: Install `elan` & Pinned Lean 4 Toolchain (`v4.36.0`)

The repository pins `leanprover/lean4:v4.36.0` in `lean-toolchain`. Install `elan` and confirm `lean` and `lake` resolve from `PATH`:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0
export PATH="$HOME/.elan/bin:$PATH"
```

*(Optional system-wide convenience on clean headless shells:)*
```bash
sudo ln -sf "$HOME/.elan/bin/elan" /usr/local/bin/elan
sudo ln -sf "$HOME/.elan/bin/lean" /usr/local/bin/lean
sudo ln -sf "$HOME/.elan/bin/lake" /usr/local/bin/lake
```

Verify exact toolchain versions inside the cloned repository root:

```bash
lean --version
# Expected: Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

lake --version
# Expected: Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
```

---

## Step 2: Install Pinned Python Dependencies

Install the exact pinned dependencies from `requirements.txt` (includes `z3-solver==5.5.0.0`, `jsonschema==4.26.0`, `beautifulsoup4==4.15.0`, `lxml==6.2.1`, `requests==2.34.2`, `httpx==0.29.0`, `pypdf==7.3.1`, `networkx==3.7`, `pytest==9.2.0`):

```bash
python3 --version
python3 -m pip install -r requirements.txt
```

Verify key solver and schema packages import cleanly:

```bash
python3 -c "import z3, jsonschema, bs4, lxml, httpx, networkx, pytest; print('Z3:', z3.get_version_string())"
# Expected: Z3: 5.5.0
```

---

## Step 3: Acquire Raw Sources, Verify SHA-256 Checksums & Reconstruct `data/normalized/paragraphs.jsonl`

Run the deterministic ingestion and cross-verification pipeline in strict verification mode (default — do **not** pass `--write-lock` during reproduction so `data/provenance.lock.json` remains untouched as the cryptographic oracle):

```bash
python3 scripts/acquire_and_normalize.py
```

*(Pass `--force` to ignore any cached files under `data/raw/` and re-download all `383` raw sources from upstream.)*

What this step verifies automatically:
1. Downloads all pinned sources (`hjorthjort/catechism-graph.json`, Vatican `ENG0015/_INDEX.HTM` + `374` `__P*.HTM` pages, Vatican Latin `catechism_lt` witnesses, CDF 2018 Rescriptum EN/LA, `nossbigg/ccc.json` `v0.0.2`, and `carteratate/catechism_corrections.json`) strictly into `.gitignore`d `data/raw/`.
2. Verifies every one of the `383` downloaded files against its pinned SHA-256 digest in `data/provenance.lock.json`.
3. Deterministically constructs `.gitignore`d `data/normalized/paragraphs.jsonl` (`2,865` NFC UTF-8 records for CCC `1..2865`, `4,593,924` bytes) and asserts exact SHA-256 match:
   - Expected `data/normalized/paragraphs.jsonl` SHA-256: `64e6e3004215f1463041fc7a07605444ca656cf946be35034e11bdb11cbebc18`
4. Cross-verifies `1..2865` against Vatican `ENG0015` (`2,724` exact folded-word matches, `1` documented Vatican HTML defect at `2436` attested by `p3s2c2a7_lt.htm`, `140` minor/edition variants), Latin 2018 CCC `2267`, and the `nossbigg` 1997 *Editio Typica* baseline (`5f54edf39527ca1a2a3bac076af7c386db995056cd7027cbd200b3456d1b85b9`).
5. Exits `0` with `"mode": "VERIFIED STRICTLY against .../data/provenance.lock.json (lockfile untouched)"`.

---

## Step 4: Build All Lean 4 Modules

Compile the entire `FormalCCC` library cleanly via Lake:

```bash
lake build
```

Expected: exits `0` with `Build completed successfully`.

---

## Step 5: Run Objective Gate Verification & Open-Source Git Hygiene Checks

Run the phase gatekeeper for the current milestone (Phase 0 initially, and `--phase 1` through `--phase 4` as subsequent phases are verified; `--phase 4` checks Phases 0–4 cumulatively):

```bash
python3 scripts/verify_gate.py --phase 0
```

Once Phase 4 is completed on `main`, run the full cumulative verification gate:

```bash
python3 scripts/verify_gate.py --phase 4
```

Confirm Git open-source copyright and build hygiene (zero tracked raw/normalized dumps, PDFs, or `.olean`/`.ilean` build artifacts):

```bash
git status --short
git ls-files | grep -E '^(data/raw/|data/normalized/|data/cache/|\.lake/)|(\.pdf|\.olean|\.ilean)$' || echo "HYGIENE CLEAN"
```

Expected: `git status --short` is clean on a committed checkpoint, and the `grep` check prints `HYGIENE CLEAN`.
