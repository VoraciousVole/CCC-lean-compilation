#!/usr/bin/env python3
"""
Deterministic Lean 4 Structural Graph Generator for CCC-lean-compilation.

Reads `data/graph/structural_index.json` (2,865 paragraphs, 3,314 margin
cross-reference edges, 81 contiguous In-Brief blocks across 548 nodes, 4,021
categorized footnotes) and deterministically generates Lean 4 modules under
`FormalCCC/Structure/` plus `FormalCCC/Structure.lean`:

  - Types.lean          (`LogicalRegister`, `FootnoteCategory`, `FootnoteTag`,
                         `ParagraphNode`, `CitationEdge`, `InBriefBlock`,
                         validators, and O(chunk) structural induction lemmas)
  - Pillar1.lean        (CCC 1..1065 in chunks <= 50)
  - Pillar2.lean        (CCC 1066..1690 in chunks <= 50)
  - Pillar3.lean        (CCC 1691..2557 in chunks <= 50)
  - Pillar4.lean        (CCC 2558..2865 in chunks <= 50)
  - CitationGraph.lean  (3,314 directed citation edges in chunks <= 100)
  - InBriefMap.lean     (81 In-Brief blocks, 548 In-Brief IDs, strict interleaving)
  - Structure.lean      (Full-corpus parity, completeness, nodup & validity theorems)

Open-source copyright & Lean 4.36.0 hygiene:
  - Never embeds copyrighted CCC body prose, register_rationale, or raw footnote refs.
  - Emits `-- @provenance ccc_id=<id> span=0..<char_length> register=<REG>` per node.
  - Wraps inner list literals > 40 elements in `List.flatten [[...], [...]]`.
  - Uses zero `sorry`, `admit`, `axiom`, `constant`, `opaque`, `native_decide`, or `'"'`.
  - Produces zero Lean compiler / linter warnings (`unusedSimpArgs`, etc.).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_INDEX_PATH = REPO_ROOT / "data" / "graph" / "structural_index.json"
DEFAULT_OUT_DIR = REPO_ROOT / "FormalCCC" / "Structure"

EXPECTED_PARAGRAPH_COUNT = 2865
EXPECTED_IDS = list(range(1, EXPECTED_PARAGRAPH_COUNT + 1))
VALID_REGISTERS = ("R1_ONTOLOGY", "R2_SACRAMENTAL", "R3_DEONTIC", "R4_PASTORAL")
VALID_FOOTNOTE_CATEGORIES = (
    "SCRIPTURE",
    "COUNCIL",
    "PAPAL",
    "PATRISTIC",
    "CANON_LAW",
    "LITURGICAL",
    "OTHER",
)
PILLAR_BOUNDS: dict[int, tuple[int, int]] = {
    1: (1, 1065),
    2: (1066, 1690),
    3: (1691, 2557),
    4: (2558, 2865),
}

NODE_CHUNK_SIZE = 50
EDGE_CHUNK_MAX = 100
INNER_LIST_MAX = 40


def lean_str(s: str) -> str:
    """Escape a Python string as a valid Lean 4 double-quoted string literal."""
    out: list[str] = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def format_nat_list(nums: list[int], max_literal: int = INNER_LIST_MAX) -> str:
    """Format a List Nat literal, wrapping > `max_literal` lists in List.flatten."""
    if not nums:
        return "[]"
    if len(nums) <= max_literal:
        return "[" + ", ".join(str(x) for x in nums) + "]"
    sublists = [nums[i : i + max_literal] for i in range(0, len(nums), max_literal)]
    inner = ", ".join("[" + ", ".join(str(x) for x in sub) + "]" for sub in sublists)
    return f"List.flatten [{inner}]"


def format_str_list(items: list[str], max_literal: int = INNER_LIST_MAX) -> str:
    if not items:
        return "[]"
    if len(items) <= max_literal:
        return "[" + ", ".join(lean_str(x) for x in items) + "]"
    sublists = [items[i : i + max_literal] for i in range(0, len(items), max_literal)]
    inner = ", ".join("[" + ", ".join(lean_str(x) for x in sub) + "]" for sub in sublists)
    return f"List.flatten [{inner}]"


def load_and_validate_index(index_path: Path) -> dict[int, dict[str, Any]]:
    """Load `structural_index.json` and enforce all strict structural invariants."""
    if not index_path.is_file():
        raise FileNotFoundError(f"Structural index not found: {index_path}")

    data = json.loads(index_path.read_text(encoding="utf-8"))
    if data.get("schema_version") != "1.0.0":
        raise ValueError(f"Unexpected schema_version: {data.get('schema_version')!r}")
    if data.get("paragraph_count") != EXPECTED_PARAGRAPH_COUNT:
        raise ValueError(f"Unexpected paragraph_count: {data.get('paragraph_count')!r}")

    paragraphs = data.get("paragraphs")
    if not isinstance(paragraphs, list) or len(paragraphs) != EXPECTED_PARAGRAPH_COUNT:
        raise ValueError("paragraphs must be a 2865-element list")

    by_id: dict[int, dict[str, Any]] = {}
    for p in paragraphs:
        cid = p.get("ccc_id")
        if type(cid) is not int or not (1 <= cid <= EXPECTED_PARAGRAPH_COUNT):
            raise ValueError(f"Invalid ccc_id: {cid!r}")
        if cid in by_id:
            raise ValueError(f"Duplicate ccc_id: {cid}")

        pillar = p.get("pillar")
        if type(pillar) is not int or pillar not in PILLAR_BOUNDS:
            raise ValueError(f"Invalid pillar on CCC {cid}: {pillar!r}")
        lo, hi = PILLAR_BOUNDS[pillar]
        if not (lo <= cid <= hi):
            raise ValueError(f"CCC {cid} outside pillar {pillar} bounds {lo}..{hi}")

        hp = p.get("hierarchy_path")
        if not isinstance(hp, list) or not hp or not all(isinstance(x, str) for x in hp):
            raise ValueError(f"Invalid hierarchy_path on CCC {cid}")

        is_ib = p.get("is_in_brief")
        if type(is_ib) is not bool:
            raise ValueError(f"Invalid is_in_brief on CCC {cid}: {is_ib!r}")

        char_len = p.get("char_length")
        if type(char_len) is not int or char_len < 1:
            raise ValueError(f"Invalid char_length on CCC {cid}: {char_len!r}")

        sha = p.get("text_sha256")
        if not isinstance(sha, str) or len(sha) != 64 or any(c not in "0123456789abcdef" for c in sha):
            raise ValueError(f"Invalid text_sha256 on CCC {cid}: {sha!r}")

        xrefs = p.get("margin_cross_refs")
        if not isinstance(xrefs, list) or any(type(r) is not int or not (1 <= r <= EXPECTED_PARAGRAPH_COUNT) or r == cid for r in xrefs):
            raise ValueError(f"Invalid margin_cross_refs on CCC {cid}: {xrefs!r}")
        if len(xrefs) != len(set(xrefs)):
            raise ValueError(f"Duplicate margin_cross_refs on CCC {cid}: {xrefs!r}")

        pri = p.get("primary_register")
        if pri not in VALID_REGISTERS:
            raise ValueError(f"Invalid primary_register on CCC {cid}: {pri!r}")

        sec = p.get("secondary_registers", [])
        if not isinstance(sec, list) or any(r not in VALID_REGISTERS for r in sec):
            raise ValueError(f"Invalid secondary_registers on CCC {cid}: {sec!r}")
        if len(sec) != len(set(sec)) or pri in sec:
            raise ValueError(f"Duplicate/overlapping secondary_registers on CCC {cid}: {sec!r}")

        fns = p.get("footnotes", [])
        if not isinstance(fns, list):
            raise ValueError(f"Invalid footnotes on CCC {cid}")
        for fn in fns:
            fnum = fn.get("footnote_num")
            cat = fn.get("category")
            if type(fnum) is not int or fnum < 1 or cat not in VALID_FOOTNOTE_CATEGORIES:
                raise ValueError(f"Invalid footnote on CCC {cid}: {fn!r}")

        s_body = p.get("summarizes_body_ids", [])
        s_ib = p.get("summarized_by_in_brief_ids", [])
        if is_ib:
            if not s_body or s_ib or s_body != sorted(set(s_body)):
                raise ValueError(f"Invalid In-Brief summarizes_body_ids on CCC {cid}")
            if any(type(b) is not int or not (lo <= b <= hi) or b == cid for b in s_body):
                raise ValueError(f"Out-of-pillar summarizes_body_ids on CCC {cid}")
        else:
            if s_body or s_ib != sorted(set(s_ib)):
                raise ValueError(f"Invalid body In-Brief links on CCC {cid}")
            if any(type(ib) is not int or not (lo <= ib <= hi) or ib == cid for ib in s_ib):
                raise ValueError(f"Out-of-pillar summarized_by_in_brief_ids on CCC {cid}")

        by_id[cid] = p

    if sorted(by_id.keys()) != EXPECTED_IDS:
        raise ValueError("Index does not cover 1..2865 contiguously")

    # Verify bidirectional In-Brief transpose symmetry
    for cid in EXPECTED_IDS:
        p = by_id[cid]
        if p["is_in_brief"]:
            for bid in p["summarizes_body_ids"]:
                if by_id[bid]["is_in_brief"]:
                    raise ValueError(f"In-Brief {cid} targets In-Brief {bid}")
                if cid not in by_id[bid].get("summarized_by_in_brief_ids", []):
                    raise ValueError(f"Missing transpose link {bid} <- {cid}")
        else:
            for ib in p.get("summarized_by_in_brief_ids", []):
                if not by_id[ib]["is_in_brief"]:
                    raise ValueError(f"Non-In-Brief {ib} referenced as summarizer of {cid}")
                if cid not in by_id[ib].get("summarizes_body_ids", []):
                    raise ValueError(f"Missing forward link {ib} -> {cid}")

    return by_id


def extract_in_brief_blocks(by_id: dict[int, dict[str, Any]]) -> list[dict[str, Any]]:
    """Group contiguous `is_in_brief` runs into the 81 In-Brief blocks."""
    blocks: list[dict[str, Any]] = []
    cur: list[int] = []
    for cid in EXPECTED_IDS:
        if by_id[cid]["is_in_brief"]:
            cur.append(cid)
        elif cur:
            blocks.append({"ids": cur})
            cur = []
    if cur:
        blocks.append({"ids": cur})

    if len(blocks) != 81:
        raise AssertionError(f"Expected 81 In-Brief blocks, found {len(blocks)}")
    if sum(len(b["ids"]) for b in blocks) != 548:
        raise AssertionError("Expected 548 In-Brief nodes")

    out: list[dict[str, Any]] = []
    prev_ib_max = 0
    for idx, blk in enumerate(blocks, start=1):
        ib_ids = blk["ids"]
        pillar = by_id[ib_ids[0]]["pillar"]
        if not all(by_id[x]["pillar"] == pillar for x in ib_ids):
            raise AssertionError(f"In-Brief block B{idx:02d} crosses pillar boundary")
        body_ids = sorted({bid for ib in ib_ids for bid in by_id[ib]["summarizes_body_ids"]})
        if not body_ids:
            raise AssertionError(f"In-Brief block B{idx:02d} has empty body_ids")
        if body_ids[-1] >= ib_ids[0]:
            raise AssertionError(f"In-Brief block B{idx:02d} body overlaps or follows IB")
        if body_ids[0] <= prev_ib_max:
            raise AssertionError(f"In-Brief block B{idx:02d} overlaps previous block")
        prev_ib_max = ib_ids[-1]

        hp0 = by_id[ib_ids[0]]["hierarchy_path"]
        is_cross_article = any(by_id[bid]["hierarchy_path"] != hp0 for bid in body_ids)
        out.append(
            {
                "index": idx,
                "block_id": f"B{idx:02d}",
                "pillar": pillar,
                "in_brief_ids": ib_ids,
                "body_ids": body_ids,
                "is_cross_article": is_cross_article,
            }
        )
    return out


def render_types_lean() -> str:
    return """/-!
Core structural types, predicates, and O(chunk) induction lemmas for the
2,865-paragraph Catechism structural index (`FormalCCC.Structure`).
Auto-generated deterministically by `scripts/generate_structure_lean.py`.
-/

namespace FormalCCC.Structure

inductive LogicalRegister where
  | R1_ONTOLOGY
  | R2_SACRAMENTAL
  | R3_DEONTIC
  | R4_PASTORAL
  deriving DecidableEq, Repr, BEq

inductive FootnoteCategory where
  | SCRIPTURE
  | COUNCIL
  | PAPAL
  | PATRISTIC
  | CANON_LAW
  | LITURGICAL
  | OTHER
  deriving DecidableEq, Repr, BEq

structure FootnoteTag where
  footnoteNum : Nat
  category : FootnoteCategory
  deriving DecidableEq, Repr, BEq

structure ParagraphNode where
  cccId : Nat
  pillar : Nat
  hierarchyPath : List String
  isInBrief : Bool
  summarizesBodyIds : List Nat
  summarizedByInBriefIds : List Nat
  textSha256 : String
  charLength : Nat
  editionNote : Option String
  marginCrossRefs : List Nat
  footnotes : List FootnoteTag
  primaryRegister : LogicalRegister
  secondaryRegisters : List LogicalRegister
  deriving DecidableEq, Repr, BEq

structure CitationEdge where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr, BEq

structure InBriefBlock where
  blockId : String
  pillar : Nat
  inBriefIds : List Nat
  bodyIds : List Nat
  isCrossArticle : Bool
  deriving DecidableEq, Repr, BEq

def validParagraphId (id : Nat) : Bool :=
  1 <= id && id <= 2865

def inRangeForPillar (p id : Nat) : Bool :=
  match p with
  | 1 => 1 <= id && id <= 1065
  | 2 => 1066 <= id && id <= 1690
  | 3 => 1691 <= id && id <= 2557
  | 4 => 2558 <= id && id <= 2865
  | _ => false

def noDupBool [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupBool xs

def isStrictlyIncAux (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (prev < x) && isStrictlyIncAux x xs

def isStrictlyInc : List Nat → Bool
  | [] => true
  | x :: xs => isStrictlyIncAux x xs

def nodeValid (n : ParagraphNode) : Bool :=
  validParagraphId n.cccId &&
  inRangeForPillar n.pillar n.cccId &&
  !n.hierarchyPath.isEmpty &&
  n.charLength >= 1 &&
  n.marginCrossRefs.all (fun r => validParagraphId r && r != n.cccId) &&
  noDupBool n.marginCrossRefs &&
  n.footnotes.all (fun f => f.footnoteNum >= 1) &&
  !(n.secondaryRegisters.contains n.primaryRegister) &&
  noDupBool n.secondaryRegisters &&
  (if n.isInBrief then
    !n.summarizesBodyIds.isEmpty &&
    n.summarizedByInBriefIds.isEmpty &&
    n.summarizesBodyIds.all (fun b => validParagraphId b && b != n.cccId) &&
    isStrictlyInc n.summarizesBodyIds
  else
    n.summarizesBodyIds.isEmpty &&
    n.summarizedByInBriefIds.all (fun ib => validParagraphId ib && ib != n.cccId) &&
    isStrictlyInc n.summarizedByInBriefIds)

def edgeValid (e : CitationEdge) : Bool :=
  validParagraphId e.src && validParagraphId e.dst && (e.src != e.dst)

def blockValid (b : InBriefBlock) : Bool :=
  (1 <= b.pillar && b.pillar <= 4) &&
  !b.inBriefIds.isEmpty &&
  !b.bodyIds.isEmpty &&
  b.inBriefIds.all (inRangeForPillar b.pillar) &&
  b.bodyIds.all (inRangeForPillar b.pillar) &&
  isStrictlyInc b.inBriefIds &&
  isStrictlyInc b.bodyIds &&
  b.inBriefIds.all (fun ib => !(b.bodyIds.contains ib))

def isConsecutiveFrom : Nat → List ParagraphNode → Bool
  | _, [] => true
  | k, n :: ns => (n.cccId == k) && isConsecutiveFrom (k + 1) ns

def chunksConsecutiveFrom : Nat → List (List ParagraphNode) → Bool
  | _, [] => true
  | k, c :: cs => isConsecutiveFrom k c && chunksConsecutiveFrom (k + c.length) cs

def ibIdsOf (ns : List ParagraphNode) : List Nat :=
  ns.flatMap (fun n => if n.isInBrief then [n.cccId] else [])

def nodeEdges (n : ParagraphNode) : List CitationEdge :=
  n.marginCrossRefs.map (fun dst => { src := n.cccId, dst := dst })

theorem all_all_mem {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) : ∀ x ∈ xs, p x = true :=
  List.all_eq_true.mp h

theorem isConsecutiveFrom_append (k : Nat) (xs ys : List ParagraphNode) :
    isConsecutiveFrom k (xs ++ ys) =
      (isConsecutiveFrom k xs && isConsecutiveFrom (k + xs.length) ys) := by
  induction xs generalizing k with
  | nil => simp [isConsecutiveFrom]
  | cons x xs ih =>
    simp [isConsecutiveFrom, ih, Nat.add_assoc, Nat.add_comm 1 xs.length, Bool.and_assoc]

theorem isConsecutiveFrom_flatten (k : Nat) (chunks : List (List ParagraphNode)) :
    isConsecutiveFrom k chunks.flatten = chunksConsecutiveFrom k chunks := by
  induction chunks generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp [List.flatten, isConsecutiveFrom_append, chunksConsecutiveFrom, ih]

theorem all_flatten {α : Type} (p : α → Bool) (chunks : List (List α)) :
    chunks.flatten.all p = chunks.all (fun c => c.all p) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, List.all_append, ih]

theorem length_flatten_sum {α : Type} (chunks : List (List α)) :
    chunks.flatten.length = (chunks.map List.length).sum :=
  List.length_flatten

theorem countP_flatten {α : Type} (p : α → Bool) (chunks : List (List α)) :
    chunks.flatten.countP p = (chunks.map (List.countP p)).sum :=
  List.countP_flatten

theorem sum_flatten (chunks : List (List Nat)) :
    chunks.flatten.sum = (chunks.map List.sum).sum := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, List.sum_append, ih]

theorem ibIdsOf_append (xs ys : List ParagraphNode) :
    ibIdsOf (xs ++ ys) = ibIdsOf xs ++ ibIdsOf ys := by
  simp [ibIdsOf, List.flatMap_append]

theorem ibIdsOf_flatten (chunks : List (List ParagraphNode)) :
    ibIdsOf chunks.flatten = (chunks.map ibIdsOf).flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, ibIdsOf_append, ih]

theorem flatMap_flatten {α β : Type} (f : α → List β) (chunks : List (List α)) :
    chunks.flatten.flatMap f = (chunks.map (fun c => c.flatMap f)).flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, List.flatMap_append, ih]

theorem flatten_flatten {α : Type} (segs : List (List (List α))) :
    segs.flatten.flatten = (segs.map List.flatten).flatten := by
  induction segs with
  | nil => rfl
  | cons s ss ih => simp [List.flatten, List.flatten_append, ih]

theorem flatten_eq_of_segments {α : Type} (xs ys : List (List α))
    (sx sy : List (List (List α)))
    (hx : xs = sx.flatten)
    (hy : ys = sy.flatten)
    (hseg : sx.map List.flatten = sy.map List.flatten) :
    xs.flatten = ys.flatten := by
  rw [hx, hy, flatten_flatten, flatten_flatten, hseg]

theorem flatMap_eq_flatten_map {α β : Type} (f : α → List β) (xs : List α) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem isConsecutiveFrom_mem_bounds (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) :
    ∀ n ∈ ns, k ≤ n.cccId ∧ n.cccId < k + ns.length := by
  induction ns generalizing k with
  | nil => intro n hn; contradiction
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn'
    · exact ⟨by omega, by simp; omega⟩
    · have hb := ih (k + 1) hxs n hn'
      simp
      omega

theorem isConsecutiveFrom_nodup_ids (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) : (ns.map (·.cccId)).Nodup := by
  induction ns generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (k + 1) hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyid⟩
    have hb := isConsecutiveFrom_mem_bounds (k + 1) xs hxs y hy
    omega

theorem isConsecutiveFrom_nodup (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) : ns.Nodup := by
  induction ns generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    rw [List.nodup_cons]
    refine ⟨?_, ih (k + 1) hxs⟩
    intro hmem
    have hb := isConsecutiveFrom_mem_bounds (k + 1) xs hxs x hmem
    omega

theorem isConsecutiveFrom_complete (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) :
    ∀ m, k ≤ m → m < k + ns.length → ∃ n ∈ ns, n.cccId = m := by
  induction ns generalizing k with
  | nil =>
    intro m hm1 hm2
    simp at hm2
    omega
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    intro m hm1 hm2
    by_cases hmk : m = k
    · exact ⟨x, List.mem_cons_self, by omega⟩
    · have hmgt : k + 1 ≤ m := by omega
      have hmlt : m < (k + 1) + xs.length := by simp at hm2; omega
      rcases ih (k + 1) hxs m hmgt hmlt with ⟨n, hn, hnid⟩
      exact ⟨n, List.mem_cons_of_mem x hn, hnid⟩

theorem nodup_ibIdsOf (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) : (ibIdsOf ns).Nodup := by
  induction ns generalizing k with
  | nil => simp [ibIdsOf]
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    cases hbrief : x.isInBrief
    · simpa [ibIdsOf, List.flatMap_cons, hbrief] using ih (k + 1) hxs
    · simp only [ibIdsOf, List.flatMap_cons, hbrief, ite_true, List.singleton_append, List.nodup_cons]
      refine ⟨?_, ih (k + 1) hxs⟩
      intro hmem
      simp only [List.mem_flatMap] at hmem
      rcases hmem with ⟨y, hy, hyib⟩
      cases hyb : y.isInBrief <;> simp [hyb] at hyib
      have hb := isConsecutiveFrom_mem_bounds (k + 1) xs hxs y hy
      omega

theorem edgeValid_iff (e : CitationEdge) :
    edgeValid e = true ↔ (1 ≤ e.src ∧ e.src ≤ 2865 ∧ 1 ≤ e.dst ∧ e.dst ≤ 2865 ∧ e.src ≠ e.dst) := by
  simp [edgeValid, validParagraphId]
  omega

theorem nodeValid_nonInBrief_empty_summarizes (n : ParagraphNode)
    (hv : nodeValid n = true) (hnb : n.isInBrief = false) :
    n.summarizesBodyIds = [] := by
  simp [nodeValid, hnb] at hv
  exact hv.2.1.1

theorem nodeValid_inBrief_nonEmpty_summarizes (n : ParagraphNode)
    (hv : nodeValid n = true) (hib : n.isInBrief = true) :
    n.summarizesBodyIds ≠ [] := by
  simp [nodeValid, hib] at hv
  intro heq
  simp [heq] at hv

theorem blockValid_disjoint (b : InBriefBlock) (hv : blockValid b = true) :
    ∀ ib ∈ b.inBriefIds, ib ∉ b.bodyIds := by
  simp only [blockValid, Bool.and_eq_true, List.all_eq_true] at hv
  intro ib hib hbody
  have h1 := hv.2 ib hib
  simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at h1
  exact h1 hbody

def boundedIncAux (prev hi : Nat) : List Nat → Bool
  | [] => prev <= hi
  | x :: xs => prev < x && boundedIncAux x hi xs

def boundedInc (lo hi : Nat) : List Nat → Bool
  | [] => lo <= hi + 1
  | x :: xs => lo <= x && boundedIncAux x hi xs

theorem boundedIncAux_bounds {p hi : Nat} {xs : List Nat}
    (h : boundedIncAux p hi xs = true) : ∀ y ∈ xs, p < y ∧ y ≤ hi := by
  induction xs generalizing p with
  | nil => intro y hy; contradiction
  | cons x xs ih =>
    simp [boundedIncAux] at h
    have hrest := ih h.2
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · cases xs with
      | nil => simp [boundedIncAux] at h; omega
      | cons z zs =>
        have hz := hrest z List.mem_cons_self
        omega
    · have := hrest y hy'
      omega

theorem boundedInc_bounds {lo hi : Nat} {xs : List Nat}
    (h : boundedInc lo hi xs = true) : ∀ y ∈ xs, lo ≤ y ∧ y ≤ hi := by
  cases xs with
  | nil => intro y hy; contradiction
  | cons x xs =>
    simp [boundedInc] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · cases xs with
      | nil => simp [boundedIncAux] at h; omega
      | cons z zs =>
        have hz := boundedIncAux_bounds h.2 z List.mem_cons_self
        omega
    · have := boundedIncAux_bounds h.2 y hy'
      omega

theorem boundedIncAux_nodup {p hi : Nat} {xs : List Nat}
    (h : boundedIncAux p hi xs = true) : xs.Nodup := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp [boundedIncAux] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hxmem
    have := (boundedIncAux_bounds h.2 x hxmem).1
    omega

theorem boundedInc_nodup {lo hi : Nat} {xs : List Nat}
    (h : boundedInc lo hi xs = true) : xs.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    simp [boundedInc] at h
    rw [List.nodup_cons]
    refine ⟨?_, boundedIncAux_nodup h.2⟩
    intro hxmem
    have := (boundedIncAux_bounds h.2 x hxmem).1
    omega

def interleavedBlocks (lo hi : Nat) : List InBriefBlock → Bool
  | [] => lo <= hi + 1
  | b :: bs =>
    match b.bodyIds, b.inBriefIds with
    | bFirst :: _, iFirst :: _ =>
      let bLast := b.bodyIds.getLastD bFirst
      let iLast := b.inBriefIds.getLastD iFirst
      lo <= bFirst && bFirst <= bLast &&
      boundedInc bFirst bLast b.bodyIds &&
      bLast < iFirst && iFirst <= iLast &&
      boundedInc iFirst iLast b.inBriefIds &&
      interleavedBlocks (iLast + 1) hi bs
    | _, _ => false

theorem interleavedBlocks_mono_lo {l1 l2 hi : Nat} {bs : List InBriefBlock}
    (hle : l1 ≤ l2) (h : interleavedBlocks l2 hi bs = true) :
    interleavedBlocks l1 hi bs = true := by
  cases bs with
  | nil =>
    simp only [interleavedBlocks, decide_eq_true_eq] at h ⊢
    omega
  | cons b bs =>
    simp only [interleavedBlocks] at h ⊢
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨⟨⟨⟨⟨⟨by omega, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem interleavedBlocks_append {lo mid hi : Nat} {bs1 bs2 : List InBriefBlock}
    (h1 : interleavedBlocks lo mid bs1 = true)
    (h2 : interleavedBlocks (mid + 1) hi bs2 = true) :
    interleavedBlocks lo hi (bs1 ++ bs2) = true := by
  induction bs1 generalizing lo with
  | nil =>
    simp only [interleavedBlocks, decide_eq_true_eq] at h1
    simpa [List.nil_append] using interleavedBlocks_mono_lo (by omega) h2
  | cons b bs1 ih =>
    simp only [interleavedBlocks] at h1
    cases hb : b.bodyIds with
    | nil => simp [hb] at h1
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h1
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h1
        simp only [List.cons_append, interleavedBlocks, hb, hi', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1.1, ih h1.2⟩

theorem interleavedBlocks_bounds {lo hi : Nat} {bs : List InBriefBlock}
    (h : interleavedBlocks lo hi bs = true) :
    (∀ b ∈ bs, ∀ x ∈ b.bodyIds, lo ≤ x) ∧
    (∀ b ∈ bs, ∀ ib ∈ b.inBriefIds, lo ≤ ib) := by
  induction bs generalizing lo with
  | nil => constructor <;> (intro _ hm; contradiction)
  | cons b bs ih =>
    simp only [interleavedBlocks] at h
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨hle1, _⟩, hincB⟩, hlt⟩, _⟩, hincI⟩, hrest⟩
        have hbndsB := boundedInc_bounds hincB
        have hbndsI := boundedInc_bounds hincI
        have ihres := ih hrest
        constructor
        · intro b' hb' x hx
          rcases List.mem_cons.mp hb' with rfl | hb''
          · rw [hb] at hx
            have := hbndsB x hx
            omega
          · have := ihres.1 b' hb'' x hx
            omega
        · intro b' hb' ib hib
          rcases List.mem_cons.mp hb' with rfl | hb''
          · rw [hi'] at hib
            have := hbndsI ib hib
            omega
          · have := ihres.2 b' hb'' ib hib
            omega

theorem interleavedBlocks_nodup {lo hi : Nat} {bs : List InBriefBlock}
    (h : interleavedBlocks lo hi bs = true) : (bs.flatMap (·.inBriefIds)).Nodup := by
  induction bs generalizing lo with
  | nil => simp
  | cons b bs ih =>
    simp only [interleavedBlocks] at h
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hincI⟩, hrest⟩
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hrest, ?_⟩
        · rw [hi']
          exact boundedInc_nodup hincI
        · intro ib1 hib1 ib2 hib2 hne
          subst hne
          rw [hi'] at hib1
          have h1 := (boundedInc_bounds hincI ib1 hib1).2
          simp only [List.mem_flatMap] at hib2
          rcases hib2 with ⟨b', hb', hib'⟩
          have h2 := (interleavedBlocks_bounds hrest).2 b' hb' ib1 hib'
          omega

theorem interleavedBlocks_disjoint {lo hi : Nat} {bs : List InBriefBlock}
    (h : interleavedBlocks lo hi bs = true) :
    ∀ b1 ∈ bs, ∀ b2 ∈ bs, ∀ ib ∈ b1.inBriefIds, ib ∉ b2.bodyIds := by
  induction bs generalizing lo with
  | nil => intro _ h1; contradiction
  | cons b bs ih =>
    simp only [interleavedBlocks] at h
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, hincB⟩, hlt⟩, _⟩, hincI⟩, hrest⟩
        have hbndsB := boundedInc_bounds hincB
        have hbndsI := boundedInc_bounds hincI
        have ihbnds := interleavedBlocks_bounds hrest
        intro b1 hb1 b2 hb2 ib hib1 hbody2
        rcases List.mem_cons.mp hb1 with rfl | hb1' <;> rcases List.mem_cons.mp hb2 with rfl | hb2'
        · rw [hi'] at hib1; rw [hb] at hbody2
          have h1 := hbndsI ib hib1
          have h2 := hbndsB ib hbody2
          omega
        · rw [hi'] at hib1
          have h1 := hbndsI ib hib1
          have h2 := ihbnds.1 b2 hb2' ib hbody2
          omega
        · rw [hb] at hbody2
          have h1 := ihbnds.2 b1 hb1' ib hib1
          have h2 := hbndsB ib hbody2
          omega
        · exact ih hrest b1 hb1' b2 hb2' ib hib1 hbody2

end FormalCCC.Structure
"""


def render_paragraph_node(node: dict[str, Any]) -> str:
    cid = node["ccc_id"]
    char_len = node["char_length"]
    pri = node["primary_register"]
    sec = node.get("secondary_registers", [])
    hp_str = format_str_list(node["hierarchy_path"])
    is_ib = "true" if node["is_in_brief"] else "false"
    s_body = format_nat_list(node.get("summarizes_body_ids", []))
    s_ib = format_nat_list(node.get("summarized_by_in_brief_ids", []))
    sha_str = lean_str(node["text_sha256"])
    ed_note = node.get("edition_note")
    ed_str = f"some ({lean_str(ed_note)})" if ed_note is not None else "none"
    xref_str = format_nat_list(node["margin_cross_refs"])
    fn_items = [
        f"{{ footnoteNum := {fn['footnote_num']}, category := .{fn['category']} }}"
        for fn in node["footnotes"]
    ]
    fn_str = "[" + ", ".join(fn_items) + "]"
    sec_str = "[" + ", ".join(f".{r}" for r in sec) + "]"

    lines = [
        f"  -- @provenance ccc_id={cid} span=0..{char_len} register={pri}",
        "  {",
        f"    cccId := {cid},",
        f"    pillar := {node['pillar']},",
        f"    hierarchyPath := {hp_str},",
        f"    isInBrief := {is_ib},",
        f"    summarizesBodyIds := {s_body},",
        f"    summarizedByInBriefIds := {s_ib},",
        f"    textSha256 := {sha_str},",
        f"    charLength := {char_len},",
        f"    editionNote := {ed_str},",
        f"    marginCrossRefs := {xref_str},",
        f"    footnotes := {fn_str},",
        f"    primaryRegister := .{pri},",
        f"    secondaryRegisters := {sec_str}",
        "  }",
    ]
    return "\n".join(lines)


def render_pillar_lean(pillar: int, nodes: list[dict[str, Any]]) -> tuple[str, list[list[dict[str, Any]]]]:
    lo, hi = PILLAR_BOUNDS[pillar]
    chunks = [nodes[i : i + NODE_CHUNK_SIZE] for i in range(0, len(nodes), NODE_CHUNK_SIZE)]
    num_chunks = len(chunks)
    total_ib = sum(1 for n in nodes if n["is_in_brief"])

    lines: list[str] = [
        "import FormalCCC.Structure.Types",
        "",
        "/-!",
        f"Pillar {pillar} structural nodes (`CCC {lo}..{hi}`, `{len(nodes)}` paragraphs).",
        "Auto-generated deterministically by `scripts/generate_structure_lean.py`.",
        "-/",
        "",
        "namespace FormalCCC.Structure",
        "",
    ]

    chunk_ib_literals: list[str] = []
    for idx, chunk in enumerate(chunks):
        cname = f"p{pillar}Chunk{idx:02d}"
        c_start = chunk[0]["ccc_id"]
        c_ib = [n["ccc_id"] for n in chunk if n["is_in_brief"]]
        c_ib_lit = format_nat_list(c_ib)
        chunk_ib_literals.append(c_ib_lit)

        lines.append(f"def {cname} : List ParagraphNode := [")
        for n_idx, n in enumerate(chunk):
            rendered = render_paragraph_node(n)
            if n_idx + 1 < len(chunk):
                rendered += ","
            lines.append(rendered)
        lines.append("]")
        lines.append("")
        lines.append(f"theorem {cname}_len : {cname}.length = {len(chunk)} := rfl")
        lines.append(f"theorem {cname}_consec : isConsecutiveFrom {c_start} {cname} = true := rfl")
        lines.append(f"theorem {cname}_valid : {cname}.all nodeValid = true := rfl")
        lines.append(f"theorem {cname}_ibCount : {cname}.countP (·.isInBrief) = {len(c_ib)} := rfl")
        lines.append(f"theorem {cname}_ibIds : ibIdsOf {cname} = {c_ib_lit} := rfl")
        lines.append("")

    chunk_names = [f"p{pillar}Chunk{idx:02d}" for idx in range(num_chunks)]
    lines.append(f"def p{pillar}Chunks : List (List ParagraphNode) := [{', '.join(chunk_names)}]")
    lines.append("")
    lines.append(f"def p{pillar}Nodes : List ParagraphNode := p{pillar}Chunks.flatten")
    lines.append("")

    len_thms = ", ".join(f"{c}_len" for c in chunk_names)
    consec_thms = ", ".join(f"{c}_consec" for c in chunk_names)
    consec_len_thms = ", ".join(f"{c}_len" for c in chunk_names[:-1])
    valid_thms = ", ".join(f"{c}_valid" for c in chunk_names)
    ib_cnt_thms = ", ".join(f"{c}_ibCount" for c in chunk_names)
    ib_id_thms = ", ".join(f"{c}_ibIds" for c in chunk_names)

    lines.append(f"theorem p{pillar}Nodes_len : p{pillar}Nodes.length = {len(nodes)} := by")
    lines.append(f"  rw [p{pillar}Nodes, length_flatten_sum, p{pillar}Chunks]")
    lines.append(f"  simp [{len_thms}]")
    lines.append("")

    lines.append(f"theorem p{pillar}Nodes_consec : isConsecutiveFrom {lo} p{pillar}Nodes = true := by")
    lines.append(f"  rw [p{pillar}Nodes, isConsecutiveFrom_flatten, p{pillar}Chunks]")
    consec_args = f"chunksConsecutiveFrom, {consec_thms}"
    if consec_len_thms:
        consec_args += f", {consec_len_thms}"
    lines.append(f"  simp [{consec_args}]")
    lines.append("")

    lines.append(f"theorem p{pillar}Nodes_valid : p{pillar}Nodes.all nodeValid = true := by")
    lines.append(f"  rw [p{pillar}Nodes, all_flatten, p{pillar}Chunks]")
    lines.append(f"  simp [{valid_thms}]")
    lines.append("")

    lines.append(f"theorem p{pillar}Nodes_ibCount : p{pillar}Nodes.countP (·.isInBrief) = {total_ib} := by")
    lines.append(f"  rw [p{pillar}Nodes, countP_flatten, p{pillar}Chunks]")
    lines.append(f"  simp [{ib_cnt_thms}]")
    lines.append("")

    lines.append(
        f"theorem p{pillar}Nodes_ibIds : ibIdsOf p{pillar}Nodes = [{', '.join(chunk_ib_literals)}].flatten := by"
    )
    lines.append(f"  rw [p{pillar}Nodes, ibIdsOf_flatten, p{pillar}Chunks]")
    lines.append(f"  simp only [List.map_cons, List.map_nil, {ib_id_thms}]")
    lines.append("")
    lines.append("end FormalCCC.Structure")
    lines.append("")
    return "\n".join(lines), chunks


def render_citation_graph_lean(
    pillar_chunks: dict[int, list[list[dict[str, Any]]]]
) -> tuple[str, dict[tuple[int, int], list[str]]]:
    """
    Generate `CitationGraph.lean` aligned to node chunks, splitting any node chunk
    with > `EDGE_CHUNK_MAX` edges into sub-chunks <= `EDGE_CHUNK_MAX`.
    Returns `(lean_source, subchunk_names_by_pillar_chunk)`.
    """
    total_edges = sum(
        len(n["margin_cross_refs"])
        for chunks in pillar_chunks.values()
        for c in chunks
        for n in c
    )

    lines: list[str] = [
        "import FormalCCC.Structure.Types",
        "",
        "/-!",
        f"Complete directed margin cross-reference graph (`{total_edges}` edges).",
        "Auto-generated deterministically by `scripts/generate_structure_lean.py`.",
        "-/",
        "",
        "namespace FormalCCC.Structure",
        "",
    ]

    subchunk_map: dict[tuple[int, int], list[str]] = {}
    pillar_edge_len_thms: list[str] = []
    pillar_edge_valid_thms: list[str] = []

    for pillar in (1, 2, 3, 4):
        chunks = pillar_chunks[pillar]
        p_chunk_names: list[str] = []
        p_total = 0

        for idx, chunk in enumerate(chunks):
            edges = [(n["ccc_id"], dst) for n in chunk for dst in n["margin_cross_refs"]]
            p_total += len(edges)
            if not edges:
                sub_names = [f"p{pillar}EdgeChunk{idx:02d}"]
                sub_lists = [edges]
            elif len(edges) <= EDGE_CHUNK_MAX:
                sub_names = [f"p{pillar}EdgeChunk{idx:02d}"]
                sub_lists = [edges]
            else:
                sub_lists = [
                    edges[i : i + EDGE_CHUNK_MAX]
                    for i in range(0, len(edges), EDGE_CHUNK_MAX)
                ]
                sub_names = [
                    f"p{pillar}EdgeChunk{idx:02d}_part{j:02d}"
                    for j in range(len(sub_lists))
                ]

            subchunk_map[(pillar, idx)] = sub_names
            p_chunk_names.extend(sub_names)

            for sname, slist in zip(sub_names, sub_lists):
                if not slist:
                    lines.append(f"def {sname} : List CitationEdge := []")
                else:
                    lines.append(f"def {sname} : List CitationEdge := [")
                    for e_idx, (src, dst) in enumerate(slist):
                        comma = "," if e_idx + 1 < len(slist) else ""
                        lines.append(f"  {{ src := {src}, dst := {dst} }}{comma}")
                    lines.append("]")
                lines.append(f"theorem {sname}_len : {sname}.length = {len(slist)} := rfl")
                lines.append(f"theorem {sname}_valid : {sname}.all edgeValid = true := rfl")
                lines.append("")

        lines.append(f"def p{pillar}EdgeChunks : List (List CitationEdge) := [{', '.join(p_chunk_names)}]")
        lines.append(f"def p{pillar}CitationEdges : List CitationEdge := p{pillar}EdgeChunks.flatten")
        lines.append("")
        len_list = ", ".join(f"{name}_len" for name in p_chunk_names)
        val_list = ", ".join(f"{name}_valid" for name in p_chunk_names)
        lines.append(f"theorem p{pillar}CitationEdges_len : p{pillar}CitationEdges.length = {p_total} := by")
        lines.append(f"  rw [p{pillar}CitationEdges, length_flatten_sum, p{pillar}EdgeChunks]")
        lines.append(f"  simp [{len_list}]")
        lines.append("")
        lines.append(f"theorem p{pillar}CitationEdges_valid : p{pillar}CitationEdges.all edgeValid = true := by")
        lines.append(f"  rw [p{pillar}CitationEdges, all_flatten, p{pillar}EdgeChunks]")
        lines.append(f"  simp [{val_list}]")
        lines.append("")
        pillar_edge_len_thms.append(f"p{pillar}CitationEdges_len")
        pillar_edge_valid_thms.append(f"p{pillar}CitationEdges_valid")

    lines.append(
        "def allCitationChunks : List (List CitationEdge) := [p1CitationEdges, p2CitationEdges, p3CitationEdges, p4CitationEdges]"
    )
    lines.append("")
    lines.append("def allCitationEdges : List CitationEdge := allCitationChunks.flatten")
    lines.append("")
    lines.append(f"theorem allCitationEdges_len : allCitationEdges.length = {total_edges} := by")
    lines.append("  rw [allCitationEdges, length_flatten_sum, allCitationChunks]")
    lines.append(f"  simp [{', '.join(pillar_edge_len_thms)}]")
    lines.append("")
    lines.append("theorem allCitationEdges_valid : allCitationEdges.all edgeValid = true := by")
    lines.append("  rw [allCitationEdges, all_flatten, allCitationChunks]")
    lines.append(f"  simp [{', '.join(pillar_edge_valid_thms)}]")
    lines.append("")
    lines.append(
        "theorem allCitationEdges_valid_mem :\n"
        "    ∀ e ∈ allCitationEdges, 1 ≤ e.src ∧ e.src ≤ 2865 ∧ 1 ≤ e.dst ∧ e.dst ≤ 2865 ∧ e.src ≠ e.dst :=\n"
        "  fun e he => (edgeValid_iff e).mp (all_all_mem allCitationEdges_valid e he)"
    )
    lines.append("")
    lines.append("end FormalCCC.Structure")
    lines.append("")
    return "\n".join(lines), subchunk_map


def render_in_brief_map_lean(blocks: list[dict[str, Any]]) -> str:
    total_ib = sum(len(b["in_brief_ids"]) for b in blocks)
    lines: list[str] = [
        "import FormalCCC.Structure.Types",
        "",
        "/-!",
        f"Complete In-Brief block mapping (`{len(blocks)}` blocks covering `{total_ib}` In-Brief nodes).",
        "Auto-generated deterministically by `scripts/generate_structure_lean.py`.",
        "-/",
        "",
        "namespace FormalCCC.Structure",
        "",
    ]

    blocks_by_pillar: dict[int, list[dict[str, Any]]] = {1: [], 2: [], 3: [], 4: []}
    for b in blocks:
        blocks_by_pillar[b["pillar"]].append(b)
        bname = f"inBriefBlock_{b['index']:02d}"
        ib_str = format_nat_list(b["in_brief_ids"])
        body_str = format_nat_list(b["body_ids"])
        cross_str = "true" if b["is_cross_article"] else "false"
        lines.extend(
            [
                f"def {bname} : InBriefBlock := {{",
                f"  blockId := {lean_str(b['block_id'])},",
                f"  pillar := {b['pillar']},",
                f"  inBriefIds := {ib_str},",
                f"  bodyIds := {body_str},",
                f"  isCrossArticle := {cross_str}",
                "}",
                f"theorem {bname}_valid : blockValid {bname} = true := rfl",
                "",
            ]
        )

    for pillar in (1, 2, 3, 4):
        p_blocks = blocks_by_pillar[pillar]
        lo, hi = PILLAR_BOUNDS[pillar]
        names = [f"inBriefBlock_{b['index']:02d}" for b in p_blocks]
        val_thms = ", ".join(f"{n}_valid" for n in names)
        p_ib_sum = sum(len(b["in_brief_ids"]) for b in p_blocks)

        lines.append(f"def pillar{pillar}Blocks : List InBriefBlock := [{', '.join(names)}]")
        lines.append(f"theorem pillar{pillar}Blocks_len : pillar{pillar}Blocks.length = {len(p_blocks)} := rfl")
        lines.append(f"theorem pillar{pillar}Blocks_ibCount : (pillar{pillar}Blocks.map (fun b => b.inBriefIds.length)).sum = {p_ib_sum} := rfl")
        lines.append(f"theorem pillar{pillar}Blocks_valid : pillar{pillar}Blocks.all blockValid = true := by")
        lines.append(f"  simp [pillar{pillar}Blocks, {val_thms}]")
        lines.append(
            f"theorem pillar{pillar}Blocks_interleaved : interleavedBlocks {lo} {hi} pillar{pillar}Blocks = true := rfl"
        )
        lines.append("")

    lines.append(
        "def allInBriefBlockGroups : List (List InBriefBlock) := [pillar1Blocks, pillar2Blocks, pillar3Blocks, pillar4Blocks]"
    )
    lines.append("def allInBriefBlocks : List InBriefBlock := allInBriefBlockGroups.flatten")
    lines.append("")
    lines.append(f"theorem allInBriefBlocks_len : allInBriefBlocks.length = {len(blocks)} := by")
    lines.append("  rw [allInBriefBlocks, length_flatten_sum, allInBriefBlockGroups]")
    lines.append("  simp [pillar1Blocks_len, pillar2Blocks_len, pillar3Blocks_len, pillar4Blocks_len]")
    lines.append("")
    lines.append(
        f"theorem allInBriefBlocks_inBrief_count : (allInBriefBlocks.map (fun b => b.inBriefIds.length)).sum = {total_ib} := by"
    )
    lines.append("  rw [allInBriefBlocks, allInBriefBlockGroups, List.map_flatten, sum_flatten]")
    lines.append("  simp [pillar1Blocks_ibCount, pillar2Blocks_ibCount, pillar3Blocks_ibCount, pillar4Blocks_ibCount]")
    lines.append("")
    lines.append("theorem allInBriefBlocks_valid : allInBriefBlocks.all blockValid = true := by")
    lines.append("  rw [allInBriefBlocks, all_flatten, allInBriefBlockGroups]")
    lines.append("  simp [pillar1Blocks_valid, pillar2Blocks_valid, pillar3Blocks_valid, pillar4Blocks_valid]")
    lines.append("")
    lines.append("theorem allInBriefBlocks_interleaved : interleavedBlocks 1 2865 allInBriefBlocks = true := by")
    lines.append("  simp only [allInBriefBlocks, allInBriefBlockGroups, List.flatten]")
    lines.append(
        "  exact interleavedBlocks_append pillar1Blocks_interleaved "
        "(interleavedBlocks_append pillar2Blocks_interleaved "
        "(interleavedBlocks_append pillar3Blocks_interleaved pillar4Blocks_interleaved))"
    )
    lines.append("")
    lines.append(
        "theorem allInBriefBlocks_nodup : (allInBriefBlocks.flatMap (·.inBriefIds)).Nodup :=\n"
        "  interleavedBlocks_nodup allInBriefBlocks_interleaved"
    )
    lines.append("")
    lines.append(
        "theorem allInBriefBlocks_bipartite_disjoint :\n"
        "    ∀ b1 ∈ allInBriefBlocks, ∀ b2 ∈ allInBriefBlocks, ∀ ib ∈ b1.inBriefIds, ib ∉ b2.bodyIds :=\n"
        "  interleavedBlocks_disjoint allInBriefBlocks_interleaved"
    )
    lines.append("")
    lines.append("end FormalCCC.Structure")
    lines.append("")
    return "\n".join(lines)


def compute_aligned_ib_segments(
    chunks: list[list[dict[str, Any]]],
    p_blocks: list[dict[str, Any]],
) -> list[tuple[list[int], list[int]]]:
    """Partition node chunk IB lists and block IB lists at common prefix-sum alignments."""
    c_ibs = [[n["ccc_id"] for n in c if n["is_in_brief"]] for c in chunks]
    b_ibs = [b["in_brief_ids"] for b in p_blocks]

    ci = 0
    bi = 0
    csum = 0
    bsum = 0
    sc: list[int] = []
    sb: list[int] = []
    segs: list[tuple[list[int], list[int]]] = []

    while ci < len(c_ibs) or bi < len(b_ibs):
        if not sc and not sb and ci < len(c_ibs) and not c_ibs[ci]:
            segs.append(([ci], []))
            ci += 1
            continue
        if csum == bsum and (sc or sb):
            segs.append((sc, sb))
            sc, sb = [], []
            csum = bsum = 0
        elif csum <= bsum and ci < len(c_ibs):
            sc.append(ci)
            csum += len(c_ibs[ci])
            ci += 1
        else:
            sb.append(bi)
            bsum += len(b_ibs[bi])
            bi += 1
    if sc or sb:
        if csum != bsum:
            raise AssertionError("In-Brief segment lengths did not align")
        segs.append((sc, sb))
    return segs


def render_structure_lean(
    pillar_chunks: dict[int, list[list[dict[str, Any]]]],
    blocks: list[dict[str, Any]],
    subchunk_map: dict[tuple[int, int], list[str]],
) -> str:
    blocks_by_pillar: dict[int, list[dict[str, Any]]] = {1: [], 2: [], 3: [], 4: []}
    for b in blocks:
        blocks_by_pillar[b["pillar"]].append(b)

    lines: list[str] = [
        "import FormalCCC.Structure.Types",
        "import FormalCCC.Structure.Pillar1",
        "import FormalCCC.Structure.Pillar2",
        "import FormalCCC.Structure.Pillar3",
        "import FormalCCC.Structure.Pillar4",
        "import FormalCCC.Structure.CitationGraph",
        "import FormalCCC.Structure.InBriefMap",
        "",
        "/-!",
        "Top-level structural verification module aggregating all 2,865 Catechism",
        "paragraphs, 3,314 citation edges, and 81 In-Brief blocks (548 nodes).",
        "Auto-generated deterministically by `scripts/generate_structure_lean.py`.",
        "-/",
        "",
        "namespace FormalCCC.Structure",
        "",
        "def allParagraphChunks : List (List ParagraphNode) := [p1Nodes, p2Nodes, p3Nodes, p4Nodes]",
        "def allParagraphNodes : List ParagraphNode := allParagraphChunks.flatten",
        "",
        "theorem allParagraphNodes_len : allParagraphNodes.length = 2865 := by",
        "  rw [allParagraphNodes, length_flatten_sum, allParagraphChunks]",
        "  simp [p1Nodes_len, p2Nodes_len, p3Nodes_len, p4Nodes_len]",
        "",
        "theorem allParagraphNodes_consec : isConsecutiveFrom 1 allParagraphNodes = true := by",
        "  rw [allParagraphNodes, isConsecutiveFrom_flatten, allParagraphChunks]",
        "  simp [chunksConsecutiveFrom, p1Nodes_consec, p2Nodes_consec, p3Nodes_consec, p4Nodes_consec,",
        "    p1Nodes_len, p2Nodes_len, p3Nodes_len]",
        "",
        "theorem allParagraphNodes_nodup : allParagraphNodes.Nodup :=",
        "  isConsecutiveFrom_nodup 1 allParagraphNodes allParagraphNodes_consec",
        "",
        "theorem allParagraphNodes_ids_nodup : (allParagraphNodes.map (·.cccId)).Nodup :=",
        "  isConsecutiveFrom_nodup_ids 1 allParagraphNodes allParagraphNodes_consec",
        "",
        "theorem allParagraphNodes_complete :",
        "    ∀ k, 1 ≤ k → k ≤ 2865 → ∃ n ∈ allParagraphNodes, n.cccId = k := by",
        "  intro k hk1 hk2",
        "  have h := isConsecutiveFrom_complete 1 allParagraphNodes allParagraphNodes_consec k hk1",
        "  rw [allParagraphNodes_len] at h",
        "  exact h (by omega)",
        "",
        "theorem allParagraphNodes_valid : allParagraphNodes.all nodeValid = true := by",
        "  rw [allParagraphNodes, all_flatten, allParagraphChunks]",
        "  simp [p1Nodes_valid, p2Nodes_valid, p3Nodes_valid, p4Nodes_valid]",
        "",
        "theorem allParagraphNodes_inBrief_count : allParagraphNodes.countP (·.isInBrief) = 548 := by",
        "  rw [allParagraphNodes, countP_flatten, allParagraphChunks]",
        "  simp [p1Nodes_ibCount, p2Nodes_ibCount, p3Nodes_ibCount, p4Nodes_ibCount]",
        "",
        "theorem allParagraphNodes_nonInBrief_empty_summarizes :",
        "    ∀ n ∈ allParagraphNodes, n.isInBrief = false → n.summarizesBodyIds = [] :=",
        "  fun n hn hnb => nodeValid_nonInBrief_empty_summarizes n (all_all_mem allParagraphNodes_valid n hn) hnb",
        "",
        "theorem allParagraphNodes_inBrief_nonEmpty_summarizes :",
        "    ∀ n ∈ allParagraphNodes, n.isInBrief = true → n.summarizesBodyIds ≠ [] :=",
        "  fun n hn hib => nodeValid_inBrief_nonEmpty_summarizes n (all_all_mem allParagraphNodes_valid n hn) hib",
        "",
    ]

    # Per-pillar In-Brief parity using aligned O(chunk) segments (max depth <= 45)
    for pillar in (1, 2, 3, 4):
        chunks = pillar_chunks[pillar]
        p_blocks = blocks_by_pillar[pillar]
        segs = compute_aligned_ib_segments(chunks, p_blocks)

        c_ibs = [[n["ccc_id"] for n in c if n["is_in_brief"]] for c in chunks]
        seg_thms: list[str] = []
        sx_items: list[str] = []
        sy_items: list[str] = []

        for s_idx, (sc, sb) in enumerate(segs):
            lhs_list = "([" + ", ".join(format_nat_list(c_ibs[ci]) for ci in sc) + "] : List (List Nat))"
            rhs_list = "([" + ", ".join(f"inBriefBlock_{p_blocks[bi]['index']:02d}.inBriefIds" for bi in sb) + "] : List (List Nat))"
            sx_items.append(lhs_list)
            sy_items.append(rhs_list)
            tname = f"p{pillar}_ib_seg_{s_idx:02d}"
            seg_thms.append(tname)
            lines.append(f"private theorem {tname} : {lhs_list}.flatten = {rhs_list}.flatten := rfl")

        lines.append("")
        lines.append(
            f"private theorem p{pillar}_ib_parity :\n"
            f"    (pillar{pillar}Blocks.map (·.inBriefIds)).flatten = ibIdsOf p{pillar}Nodes := by"
        )
        lines.append(f"  rw [p{pillar}Nodes_ibIds]")
        lines.append("  symm")
        lines.append(
            f"  refine flatten_eq_of_segments _ _\n"
            f"    [{', '.join(sx_items)}]\n"
            f"    [{', '.join(sy_items)}]\n"
            f"    rfl rfl ?_"
        )
        lines.append(f"  simp only [List.map_cons, List.map_nil, {', '.join(seg_thms)}]")
        lines.append("")

    lines.extend(
        [
            "theorem allInBriefBlocks_parity :",
            "    (allInBriefBlocks.map (·.inBriefIds)).flatten = ibIdsOf allParagraphNodes := by",
            "  rw [allInBriefBlocks, List.map_flatten, flatten_flatten, allInBriefBlockGroups,",
            "    allParagraphNodes, ibIdsOf_flatten, allParagraphChunks]",
            "  simp only [List.map_cons, List.map_nil, p1_ib_parity, p2_ib_parity, p3_ib_parity, p4_ib_parity]",
            "",
        ]
    )

    # Citation edge parity per pillar and globally
    for pillar in (1, 2, 3, 4):
        chunks = pillar_chunks[pillar]
        chunk_edge_thms: list[str] = []
        edge_target_terms: list[str] = []
        for idx in range(len(chunks)):
            sub_names = subchunk_map[(pillar, idx)]
            tname = f"p{pillar}Chunk{idx:02d}_edges_eq"
            chunk_edge_thms.append(tname)
            if len(sub_names) == 1:
                rhs = sub_names[0]
                edge_target_terms.append(sub_names[0])
            else:
                rhs = f"[{', '.join(sub_names)}].flatten"
                edge_target_terms.extend(sub_names)
            lines.append(f"private theorem {tname} : p{pillar}Chunk{idx:02d}.flatMap nodeEdges = {rhs} := Eq.refl _")
        lines.append("")
        lines.append(
            f"private theorem p{pillar}_edges_parity : p{pillar}CitationEdges = p{pillar}Nodes.flatMap nodeEdges := by"
        )
        lines.append(
            f"  rw [p{pillar}CitationEdges, p{pillar}EdgeChunks, p{pillar}Nodes, flatMap_flatten, p{pillar}Chunks]"
        )
        lines.append(f"  simp only [List.map_cons, List.map_nil, {', '.join(chunk_edge_thms)}]")
        if any(len(subchunk_map[(pillar, idx)]) > 1 for idx in range(len(chunks))):
            lines.append("  simp only [List.flatten, List.append_nil, List.append_assoc]")
        lines.append("")

    lines.extend(
        [
            "theorem allCitationEdges_parity :",
            "    allCitationEdges = allParagraphNodes.flatMap nodeEdges := by",
            "  rw [allCitationEdges, allCitationChunks, allParagraphNodes, flatMap_flatten, allParagraphChunks]",
            "  simp only [List.map_cons, List.map_nil,",
            "    p1_edges_parity, p2_edges_parity, p3_edges_parity, p4_edges_parity]",
            "",
            "end FormalCCC.Structure",
            "",
        ]
    )
    return "\n".join(lines)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Deterministically generate FormalCCC/Structure/*.lean from structural_index.json."
    )
    parser.add_argument(
        "--index",
        type=Path,
        default=DEFAULT_INDEX_PATH,
        help="Path to structural_index.json (default: data/graph/structural_index.json)",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=DEFAULT_OUT_DIR,
        help="Output directory for Structure/*.lean modules (default: FormalCCC/Structure/)",
    )
    parser.add_argument(
        "--structure-lean",
        type=Path,
        default=None,
        help="Optional explicit path for top-level Structure.lean",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    by_id = load_and_validate_index(args.index)
    blocks = extract_in_brief_blocks(by_id)

    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    if args.structure_lean is not None:
        structure_lean_path = args.structure_lean
    elif out_dir.name == "Structure":
        structure_lean_path = out_dir.parent / "Structure.lean"
    else:
        structure_lean_path = out_dir / "Structure.lean"
    structure_lean_path.parent.mkdir(parents=True, exist_ok=True)

    pillar_chunks: dict[int, list[list[dict[str, Any]]]] = {}
    written: list[Path] = []

    types_path = out_dir / "Types.lean"
    types_path.write_text(render_types_lean(), encoding="utf-8")
    written.append(types_path)

    for pillar in (1, 2, 3, 4):
        lo, hi = PILLAR_BOUNDS[pillar]
        nodes = [by_id[cid] for cid in range(lo, hi + 1)]
        src, chunks = render_pillar_lean(pillar, nodes)
        pillar_chunks[pillar] = chunks
        p_path = out_dir / f"Pillar{pillar}.lean"
        p_path.write_text(src, encoding="utf-8")
        written.append(p_path)

    cit_src, subchunk_map = render_citation_graph_lean(pillar_chunks)
    cit_path = out_dir / "CitationGraph.lean"
    cit_path.write_text(cit_src, encoding="utf-8")
    written.append(cit_path)

    ib_path = out_dir / "InBriefMap.lean"
    ib_path.write_text(render_in_brief_map_lean(blocks), encoding="utf-8")
    written.append(ib_path)

    struct_src = render_structure_lean(pillar_chunks, blocks, subchunk_map)
    structure_lean_path.write_text(struct_src, encoding="utf-8")
    written.append(structure_lean_path)

    print(
        f"[generate_structure_lean] generated {len(written)} files from {args.index} "
        f"-> {out_dir} & {structure_lean_path}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
