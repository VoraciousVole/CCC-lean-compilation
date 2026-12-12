"""Safe Lean 4 lexer, provenance/metadata tag parser, and static verification-theater detector."""

from __future__ import annotations

import re
from typing import Any

FORBIDDEN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "constant",
    "sorryAx",
)
FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|admit|axiom|opaque|constant|sorryAx)\b")

VALID_REGISTERS: frozenset[str] = frozenset(
    {"R1_ONTOLOGY", "R2_SACRAMENTAL", "R3_DEONTIC", "R4_PASTORAL"}
)

_UNICODE_HEX_4_RE = re.compile(r"^\\u[0-9a-fA-F]{4}'")
_UNICODE_BRACE_RE = re.compile(r"^\\u\{[0-9a-fA-F]+\}'")
_HEX_2_RE = re.compile(r"^\\x[0-9a-fA-F]{2}'")


def _is_lean_ident_prefix_char(ch: str) -> bool:
    """Return True if ch can precede a prime suffix `'` inside a Lean 4 identifier."""
    return ch.isalnum() or ch in "_'?!₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹"


def _match_char_literal(src: str, i: int) -> int | None:
    """If src[i:] begins a Lean 4 character literal, return its end index; otherwise None."""
    n = len(src)
    if i >= n or src[i] != "'":
        return None
    if i > 0 and _is_lean_ident_prefix_char(src[i - 1]):
        return None
    if i + 1 >= n:
        return None

    nxt = src[i + 1]
    if nxt == "\\":
        tail = src[i + 1 : i + 16]
        m_hex = _HEX_2_RE.match(tail)
        if m_hex:
            return i + 1 + m_hex.end()
        m_u4 = _UNICODE_HEX_4_RE.match(tail)
        if m_u4:
            return i + 1 + m_u4.end()
        m_ub = _UNICODE_BRACE_RE.match(tail)
        if m_ub:
            return i + 1 + m_ub.end()
        if i + 3 < n and src[i + 2] not in ("\n", "\r") and src[i + 3] == "'":
            return i + 4
        return None

    if nxt not in ("'", "\n", "\r") and i + 2 < n and src[i + 2] == "'":
        return i + 3
    return None


def _scan_lean_with_comments(src: str) -> tuple[str, list[tuple[int, int, str]]]:
    """
    Single-pass Lean 4 lexer that:
      - Strips `-- ...` line comments, nested `/- ... -/` block comments,
        plain `"..."` string literals, and `'...'` character literals (`'"'`, `'\\''`, etc.).
      - Supports Lean 4 interpolated strings (`s!"..."`, `m!"..."`, i.e. `"` preceded by `!`),
        exposing Lean tokens inside `{...}` interpolation braces (supporting nested `{...}`,
        nested strings, and comments inside `{...}`) while stripping literal segments.
      - Preserves exact `\\n` line breaks so line numbers remain invariant.
      - Records `(start_line_no, end_offset_in_stripped, comment_body)` for every comment.
    """
    out: list[str] = []
    out_len = 0
    comments: list[tuple[int, int, str]] = []
    i = 0
    n = len(src)
    line_no = 1
    block_depth = 0
    block_start_idx = 0
    block_start_line = 1
    mode_stack: list[tuple[str, Any]] = []

    def _emit(text: str) -> None:
        nonlocal out_len
        out.append(text)
        out_len += len(text)

    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                if block_depth == 0:
                    body = src[block_start_idx:i]
                    _emit(" ")
                    comments.append((block_start_line, out_len, body))
                i += 2
            else:
                if src[i] == "\n":
                    _emit("\n")
                    line_no += 1
                i += 1
        elif mode_stack and mode_stack[-1][0] == "str":
            is_interp = bool(mode_stack[-1][1])
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    _emit("\n")
                    line_no += 1
                i += 2
            elif src[i] == '"':
                mode_stack.pop()
                _emit(" ")
                i += 1
            elif is_interp and src[i] == "{":
                _emit("{")
                mode_stack.append(("interp", 0))
                i += 1
            else:
                if src[i] == "\n":
                    _emit("\n")
                    line_no += 1
                i += 1
        else:
            if src[i : i + 2] == "/-":
                block_depth = 1
                block_start_line = line_no
                block_start_idx = i + 2
                i += 2
            elif src[i : i + 2] == "--":
                c_start = i + 2
                c_line = line_no
                while i < n and src[i] != "\n":
                    i += 1
                comments.append((c_line, out_len, src[c_start:i]))
            elif src[i] == '"':
                is_interp = i > 0 and src[i - 1] == "!"
                mode_stack.append(("str", is_interp))
                _emit(" ")
                i += 1
            elif src[i] == "'":
                char_end = _match_char_literal(src, i)
                if char_end is not None:
                    _emit(" ")
                    i = char_end
                else:
                    _emit(src[i])
                    i += 1
            elif src[i] == "«":
                _emit("«")
                i += 1
                while i < n:
                    ch = src[i]
                    if ch == "\n":
                        line_no += 1
                    _emit(ch)
                    i += 1
                    if ch == "»":
                        break
            elif mode_stack and mode_stack[-1][0] == "interp" and src[i] == "{":
                brace_depth = int(mode_stack[-1][1])
                mode_stack[-1] = ("interp", brace_depth + 1)
                _emit("{")
                i += 1
            elif mode_stack and mode_stack[-1][0] == "interp" and src[i] == "}":
                brace_depth = int(mode_stack[-1][1])
                if brace_depth == 0:
                    mode_stack.pop()
                else:
                    mode_stack[-1] = ("interp", brace_depth - 1)
                _emit("}")
                i += 1
            else:
                if src[i] == "\n":
                    line_no += 1
                _emit(src[i])
                i += 1

    return "".join(out), comments


def strip_lean_comments_and_strings_safe(src: str) -> str:
    """
    Strip Lean 4 `--` comments, nested `/- ... -/` block comments, `"..."` string
    literals, and `'...'` character literals (`'"'`, `'\\''`, `'\\\\'`, etc.) while
    exposing `{...}` expressions inside interpolated strings (`s!"..."`, `m!"..."`)
    and preserving exact `\\n` line breaks so line numbers remain invariant.
    """
    stripped, _ = _scan_lean_with_comments(src)
    return stripped


def find_forbidden_tokens(src: str) -> list[tuple[int, str]]:
    """Return list of `(line_no, token)` for forbidden tokens outside comments/strings."""
    stripped = strip_lean_comments_and_strings_safe(src)
    findings: list[tuple[int, str]] = []
    for line_no, line in enumerate(stripped.splitlines(), start=1):
        for match in FORBIDDEN_TOKEN_RE.finditer(line):
            findings.append((line_no, match.group(1)))
    return findings


def find_char_literal_double_quote_hazards(src: str) -> list[int]:
    """
    Detect Lean 4 character literals containing `"` (`'"'` or `'\\"'`) in code outside
    comments and `"..."` string literals (including inside `s!"{...}"` interpolations).
    Returns sorted 1-indexed line numbers.
    """
    hazards: set[int] = set()
    i = 0
    n = len(src)
    line_no = 1
    block_depth = 0
    mode_stack: list[tuple[str, Any]] = []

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
                    line_no += 1
                i += 1
        elif mode_stack and mode_stack[-1][0] == "str":
            is_interp = bool(mode_stack[-1][1])
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    line_no += 1
                i += 2
            elif src[i] == '"':
                mode_stack.pop()
                i += 1
            elif is_interp and src[i] == "{":
                mode_stack.append(("interp", 0))
                i += 1
            else:
                if src[i] == "\n":
                    line_no += 1
                i += 1
        else:
            if src[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                is_interp = i > 0 and src[i - 1] == "!"
                mode_stack.append(("str", is_interp))
                i += 1
            elif src[i] == "'":
                char_end = _match_char_literal(src, i)
                if char_end is not None:
                    lit = src[i:char_end]
                    if '"' in lit:
                        hazards.add(line_no)
                    i = char_end
                else:
                    i += 1
            elif src[i] == "«":
                i += 1
                while i < n:
                    ch = src[i]
                    if ch == "\n":
                        line_no += 1
                    i += 1
                    if ch == "»":
                        break
            elif mode_stack and mode_stack[-1][0] == "interp" and src[i] == "{":
                brace_depth = int(mode_stack[-1][1])
                mode_stack[-1] = ("interp", brace_depth + 1)
                i += 1
            elif mode_stack and mode_stack[-1][0] == "interp" and src[i] == "}":
                brace_depth = int(mode_stack[-1][1])
                if brace_depth == 0:
                    mode_stack.pop()
                else:
                    mode_stack[-1] = ("interp", brace_depth - 1)
                i += 1
            else:
                if src[i] == "\n":
                    line_no += 1
                i += 1

    return sorted(hazards)


def find_epistemic_isolation_violations(rel_path: str, src: str) -> list[tuple[int, str]]:
    """
    Enforce epistemic isolation for BlindA and BlindB per AGENTS.md:
      - Flag direct references to disallowed FormalCCC sub-namespaces (BlindB/BlindA,
        Adjudicated, Models, Mutants, ImplicitPremises, GlobalCoherence).
      - Enforce allowlist on all FormalCCC imports: BlindA may only import FormalCCC.Kernel,
        FormalCCC.Structure, or FormalCCC.BlindA; BlindB may only import FormalCCC.Kernel,
        FormalCCC.Structure, or FormalCCC.BlindB (rejecting bare `import FormalCCC` and any
        non-allowlisted `FormalCCC.*` transitive import).
    """
    norm_path = rel_path.replace("\\", "/")
    if norm_path.startswith("FormalCCC/BlindA/") or "/FormalCCC/BlindA/" in norm_path:
        pattern = re.compile(
            r"(?:\bFormalCCC|«FormalCCC»)\s*\.\s*"
            r"(?:«(?:BlindB|Adjudicated|Models|Mutants|ImplicitPremises|GlobalCoherence)»"
            r"|(?:BlindB|Adjudicated|Models|Mutants|ImplicitPremises|GlobalCoherence)\b)"
        )
        allowed_roots = ("FormalCCC.Kernel", "FormalCCC.Structure", "FormalCCC.BlindA")
    elif norm_path.startswith("FormalCCC/BlindB/") or "/FormalCCC/BlindB/" in norm_path:
        pattern = re.compile(
            r"(?:\bFormalCCC|«FormalCCC»)\s*\.\s*"
            r"(?:«(?:BlindA|Adjudicated|Models|Mutants|ImplicitPremises|GlobalCoherence)»"
            r"|(?:BlindA|Adjudicated|Models|Mutants|ImplicitPremises|GlobalCoherence)\b)"
        )
        allowed_roots = ("FormalCCC.Kernel", "FormalCCC.Structure", "FormalCCC.BlindB")
    else:
        return []

    stripped = strip_lean_comments_and_strings_safe(src)
    violations: list[tuple[int, str]] = []
    flagged_lines: set[int] = set()
    for line_no, line in enumerate(stripped.splitlines(), start=1):
        for match in pattern.finditer(line):
            violations.append((line_no, match.group(0)))
            flagged_lines.add(line_no)

    for imp_line, _joined_mod, canon_mod in _extract_imports_with_lines(stripped):
        if canon_mod == "FormalCCC" or canon_mod.startswith("FormalCCC."):
            is_allowed = any(
                canon_mod == root or canon_mod.startswith(root + ".")
                for root in allowed_roots
            )
            if not is_allowed and imp_line not in flagged_lines:
                violations.append((imp_line, f"import {canon_mod}"))
                flagged_lines.add(imp_line)

    violations.sort(key=lambda item: item[0])
    return violations


def _iter_comments(src: str) -> list[tuple[int, str]]:
    """
    Extract Lean 4 `-- ...` and nested `/- ... -/` comment bodies with their 1-indexed
    start line numbers, ignoring `"..."` string literals and `'...'` character literals.
    """
    _, comments = _scan_lean_with_comments(src)
    return [(line_no, body) for line_no, _end_off, body in comments]


def _iter_tag_segments_with_pos(src: str, tag_name: str) -> list[tuple[int, int, str]]:
    """
    Locate `@<tag_name>` annotations inside genuine Lean comments and return
    `(line_no, comment_end_offset_in_stripped, segment_text)` bounded by the comment or next `@tag`.
    """
    pattern = re.compile(rf"@{re.escape(tag_name)}\b")
    any_tag_re = re.compile(
        r"\s@(?:provenance|implicit_premise|non_trivial_witness|mutant)\b"
    )
    _, comments = _scan_lean_with_comments(src)
    segments: list[tuple[int, int, str]] = []
    for comment_line, end_off, body in comments:
        for m in pattern.finditer(body):
            start = m.start()
            line_no = comment_line + body.count("\n", 0, start)
            next_tag = any_tag_re.search(body, m.end())
            end = next_tag.start() if next_tag is not None else len(body)
            segments.append((line_no, end_off, body[start:end].strip()))
    return segments


def _iter_tag_segments(src: str, tag_name: str) -> list[tuple[int, str]]:
    """
    Locate `@<tag_name>` annotations inside genuine Lean comments and return
    `(line_no, segment_text)` bounded by the comment or next `@tag`.
    """
    return [
        (line_no, seg)
        for line_no, _end_off, seg in _iter_tag_segments_with_pos(src, tag_name)
    ]


def parse_provenance_tags(src: str) -> list[dict[str, Any]]:
    """
    Extract `@provenance ccc_id=<id> span=<start>..<end> register=<reg>` tags.
    Returns list of dicts with keys `ccc_id` (int), `span_start` (int), `span_end` (int),
    `register` (str), and `line` (int).
    """
    tags: list[dict[str, Any]] = []
    cid_re = re.compile(r"\bccc_id\s*=\s*(-?\d+)")
    span_re = re.compile(r"\bspan\s*=\s*(-?\d+)\.\.(-?\d+)")
    reg_re = re.compile(r'\bregister\s*=\s*"?([A-Za-z0-9_]+)"?')

    for line_no, seg in _iter_tag_segments(src, "provenance"):
        m_cid = cid_re.search(seg)
        m_span = span_re.search(seg)
        m_reg = reg_re.search(seg)
        if not (m_cid and m_span and m_reg):
            continue
        tags.append(
            {
                "ccc_id": int(m_cid.group(1)),
                "span_start": int(m_span.group(1)),
                "span_end": int(m_span.group(2)),
                "register": m_reg.group(1),
                "line": line_no,
            }
        )
    return tags


def parse_implicit_premise_tags(src: str) -> list[dict[str, Any]]:
    """
    Extract `@implicit_premise id=IP-...` tags plus optional `tradition`, `bridges_ccc`,
    `required_by`, and `rationale` metadata.
    """
    tags: list[dict[str, Any]] = []
    id_re = re.compile(r'\bid\s*=\s*"?([A-Za-z0-9_.-]+)"?')
    trad_re = re.compile(r'\btradition\s*=\s*(?:"([^"]*)"|([^\s\]]+))')
    bridges_re = re.compile(r"\bbridges_ccc\s*=\s*(\[[^\]]*\])")
    req_re = re.compile(r'\brequired_by\s*=\s*(\[[^\]]*\]|"[^"]*"|[^\s]+)')
    rat_re = re.compile(r'\brationale\s*=\s*(?:"([^"]*)"|([^\s]+))')

    for line_no, seg in _iter_tag_segments(src, "implicit_premise"):
        m_id = id_re.search(seg)
        if not m_id:
            continue
        m_trad = trad_re.search(seg)
        m_bridges = bridges_re.search(seg)
        m_req = req_re.search(seg)
        m_rat = rat_re.search(seg)
        tags.append(
            {
                "id": m_id.group(1),
                "tradition": (
                    (m_trad.group(1) if m_trad.group(1) is not None else m_trad.group(2))
                    if m_trad
                    else None
                ),
                "bridges_ccc": m_bridges.group(1) if m_bridges else None,
                "required_by": m_req.group(1).strip('"') if m_req else None,
                "rationale": (
                    (m_rat.group(1) if m_rat.group(1) is not None else m_rat.group(2))
                    if m_rat
                    else None
                ),
                "line": line_no,
            }
        )
    return tags


_OPEN_BRACKETS = "({[\u2983"
_CLOSE_BRACKETS = ")}]\u2984"
_BRACKET_PAIRS: dict[str, str] = {"(": ")", "{": "}", "[": "]", "\u2983": "\u2984"}
_ROOT_PREFIX_RE = re.compile(r"^(?:(?:«_root_»|_root_)\s*\.\s*)+")
_SIMPLE_GUILLEMET_RE = re.compile(r"^«([A-Za-z_][A-Za-z0-9_']*)»$")
_SIMPLE_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_LEAN_RESERVED_KWS: frozenset[str] = frozenset(
    {
        "fun",
        "forall",
        "let",
        "have",
        "letI",
        "haveI",
        "if",
        "then",
        "else",
        "match",
        "with",
        "by",
        "do",
        "where",
        "show",
        "from",
    }
)


def _is_lean_simple_ident(name: str) -> bool:
    """Return True if `name` is a single Lean identifier (ASCII or Unicode like `α`, `β`), excluding keywords."""
    if not name or name in _LEAN_RESERVED_KWS:
        return False
    first = name[0]
    if not (first.isalpha() or first == "_"):
        return False
    return all(_is_lean_ident_prefix_char(ch) for ch in name[1:])
_NUMERIC_LITERAL_RE = re.compile(
    r"^(?:0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*|0[bB][01](?:_?[01])*|0[oO][0-7](?:_?[0-7])*|\d(?:_?\d)*)$"
)
_NEG_PREFIX_RE = re.compile(
    r"^(?:(?:«_root_»|_root_)\s*\.\s*)*(?:¬|«Not»|Not(?![A-Za-z0-9_'.]))"
)
_DECL_BOUNDARY_RE = r"(?:^|(?<=[\s;)}\]\u2984»⟩\u22050-9A-Fa-f]))"
_DECL_MODIFIERS_RE = (
    r"(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*|(?:private|protected|noncomputable|nonrec)\s+)*"
)
_DECL_NAME_RE = (
    r"(?:[A-Za-z_][A-Za-z0-9_']*|[«][^»]+[»])"
    r"(?:\.(?:[A-Za-z_][A-Za-z0-9_']*|[«][^»]+[»]))*"
)
_QUANTIFIER_KW_RE = re.compile(
    r"^(?:forall|fun|let|have|letI|haveI|if|match|show)(?![A-Za-z0-9_'])"
)
_BINDER_DISALLOWED_LHS_RE = re.compile(
    r"(?:[,:=≠()\[\]{}⦃⦄∨∧↔→]|\\/|\b(?:forall|Exists|fun|let|have|letI|haveI|if|match|show)\b|[∀∃λ¬])"
)
_KNOWN_INHABITED_ATOMS: frozenset[str] = frozenset(
    {
        "Unit",
        "PUnit",
        "Nat",
        "Int",
        "Bool",
        "String",
        "Char",
        "Float",
        "UInt8",
        "UInt16",
        "UInt32",
        "UInt64",
        "USize",
        "Prop",
    }
)
_LET_HAVE_KW_RE = re.compile(r"^(?:let|have|letI|haveI)(?![A-Za-z0-9_'])")
_MATCH_OR_FUN_KW_RE = re.compile(r"^(?:match|fun)(?![A-Za-z0-9_'])")
_DECIDE_PREFIX_RE = re.compile(
    r"^(?:(?:«_root_»|_root_)\s*\.\s*)*(?:«decide»|decide(?![A-Za-z0-9_'.]))"
)
_LINE_END_INCOMPLETE_TOKENS: tuple[str, ...] = (
    ":=",
    "=>",
    "↦",
    "<->",
    "->",
    "↔",
    "→",
    "∨",
    "∧",
    "\\/",
    "/\\",
    "|>",
    "<|",
    "≠",
    "=",
    "≤",
    "≥",
    "==",
    "!=",
    "&&",
    "||",
    "::",
    "∘",
    "++",
    "<",
    ">",
    "$",
    "≍",
    "%",
    "^",
    "+",
    "-",
    "*",
    "/",
    ",",
    ":",
    "∀",
    "∃",
    "λ",
)
_LINE_END_INCOMPLETE_KWS = re.compile(
    r"(?:^|[\s()\[\]{}⦃⦄])(?:then|else|with|by|do|fun|forall|let|have|letI|haveI|match|if|from)$"
)
_LINE_START_CONTINUATION_RE = re.compile(
    r"^(?:"
    r"<=|>=|<->|->|\|>|<\||\\/|/\\|==|!=|&&|\|\||::|\+\+"
    r"|[+\-*/=≠∧∨→↔≤≥<>∘≍$%^,.]"
    r"|(?:then|else|with|where|from)(?![A-Za-z0-9_'])"
    r")"
)


def _mask_guillemet_interiors(text: str) -> str:
    """Replace characters inside `«...»` spans (except `\\n`) with `_`, preserving exact offsets."""
    if "«" not in text:
        return text
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "«":
            out.append("«")
            i += 1
            while i < n:
                gch = text[i]
                if gch == "»":
                    out.append("»")
                    i += 1
                    break
                out.append("\n" if gch == "\n" else "_")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _is_valid_decl_boundary(masked: str, pos: int) -> bool:
    """
    Verify `pos` in guillemet-masked Lean text is a genuine declaration/import boundary:
    start of text, whitespace/closing delimiter/`∅`, or immediately after a standalone numeric
    literal / projection (`0`, `1_000`, `0x1A`, `0b10`, `0o77`, `1.0`, `(1, 2).1`), while
    rejecting identifier suffixes (`foo0theorem`, `foo_1_000theorem`, `foo'0theorem`, `x₀0theorem`).
    """
    if pos <= 0:
        return True
    prev = masked[pos - 1]
    if prev.isspace() or prev in ";)}]\u2984»⟩\u2205":
        return True
    if prev not in "0123456789ABCDEFabcdef":
        return False

    s = pos
    while s > 0 and _is_lean_ident_prefix_char(masked[s - 1]):
        s -= 1
    tok = masked[s:pos]
    if not tok:
        return False

    if s > 0 and masked[s - 1] == ".":
        # Lean identifiers never have a digit-initial path component after `.` (`Foo.1` / `1.0`)
        if s >= 2 and re.match(r"^\d(?:_?\d)*(?:[eE]\d(?:_?\d)*)?$", tok):
            before_dot = masked[s - 2]
            if before_dot in ")]}»\u2984" or _is_lean_ident_prefix_char(before_dot):
                return True
        return False

    return bool(_NUMERIC_LITERAL_RE.match(tok))


def _iter_top_level_decl_matches(
    text: str, decl_re: re.Pattern[str], kw_group: int = 1
) -> list[re.Match[str]]:
    """Run `decl_re` over guillemet-masked `text`, keeping only depth-0 matches at valid Lean boundaries."""
    masked = _mask_guillemet_interiors(text)
    matches: list[re.Match[str]] = []
    pos = 0
    depth = 0
    n = len(masked)
    search_pos = 0
    while search_pos <= n:
        m = decl_re.search(masked, search_pos)
        if m is None:
            break
        target = m.start()
        while pos < target and pos < n:
            ch = masked[pos]
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            pos += 1

        if not _is_valid_decl_boundary(masked, target):
            kw_start = m.start(kw_group)
            search_pos = kw_start if kw_start > target else target + 1
            continue

        if depth == 0:
            kw_pos = m.start(kw_group)
            d_check = depth
            for k in range(pos, kw_pos):
                ch = masked[k]
                if ch in _OPEN_BRACKETS:
                    d_check += 1
                elif ch in _CLOSE_BRACKETS:
                    d_check = max(0, d_check - 1)
            if d_check == 0:
                matches.append(m)
        search_pos = max(m.end(), target + 1)
    return matches


def _unwrap_outer_parens(text: str) -> str:
    """Repeatedly unwrap balanced outer `(...)` around `text`, ignoring `«...»` spans."""
    s = text.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        wraps_entire = True
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "«":
                close = s.find("»", i + 1)
                if close == -1:
                    wraps_entire = False
                    break
                i = close + 1
                continue
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < n - 1:
                    wraps_entire = False
                    break
            i += 1
        if not wraps_entire or depth != 0:
            break
        s = s[1:-1].strip()
    return s


def _canonicalize_simple_atom(text: str) -> str:
    """Strip leading `_root_.`/`«_root_».`, unwrap simple `«Ident»`, and canonicalize `.true`/`.false`."""
    s = text.strip()
    if not s:
        return s
    candidate = _ROOT_PREFIX_RE.sub("", s).strip()
    if candidate in {".true", ".«true»", "Bool.true", "«Bool».«true»", "Bool.«true»", "«Bool».true"}:
        return "true"
    if candidate in {".false", ".«false»", "Bool.false", "«Bool».«false»", "Bool.«false»", "«Bool».false"}:
        return "false"
    m_g = _SIMPLE_GUILLEMET_RE.match(candidate)
    if m_g:
        candidate = m_g.group(1)
    if _is_lean_simple_ident(candidate):
        return candidate
    return s


def _parse_nat_literal(expr: str) -> int | None:
    """Parse a canonical Lean Nat literal (`0`, `1_000`, `0x1_A`, `0b1`, `0o7`, `Nat.zero`), or None."""
    s = _unwrap_outer_parens(expr)
    s_core = _ROOT_PREFIX_RE.sub("", s).strip()
    if s_core in {"Nat.zero", "«Nat».«zero»", "Nat.«zero»", "«Nat».zero"}:
        return 0
    if re.match(r"^\d(?:_?\d)*$", s_core):
        return int(s_core.replace("_", ""), 10)
    if re.match(r"^0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*$", s_core):
        return int(s_core.replace("_", ""), 16)
    if re.match(r"^0[bB][01](?:_?[01])*$", s_core):
        return int(s_core.replace("_", ""), 2)
    if re.match(r"^0[oO][0-7](?:_?[0-7])*$", s_core):
        return int(s_core.replace("_", ""), 8)
    return None


def _strip_nat_ascription(expr: str) -> str:
    s = _unwrap_outer_parens(expr)
    depth = 0
    last_colon: int | None = None
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if s[i : i + 2] == ":=":
                i += 2
                continue
            last_colon = i
        i += 1
    if last_colon is not None:
        rhs = _canonicalize_simple_atom(_unwrap_outer_parens(s[last_colon + 1 :]))
        if rhs == "Nat":
            return _unwrap_outer_parens(s[:last_colon])
    return s


def _split_depth0_arith(expr: str, ops: tuple[str, ...]) -> tuple[str, str, str] | None:
    """Split `expr` at the LAST depth-0 arithmetic operator in `ops` (left-associative)."""
    depth = 0
    last_hit: tuple[int, int, str] | None = None
    i = 0
    n = len(expr)
    sorted_ops = tuple(sorted(ops, key=len, reverse=True))
    while i < n:
        ch = expr[i]
        if ch == "«":
            close = expr.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if _starts_quantifier_or_binder_at(expr, i):
                break
            if expr[i : i + 2] in ("->", "=>", ":=", "<|", "|>", "++"):
                i += 2
                continue
            if expr[i : i + 3] == "<->":
                i += 3
                continue
            for op in sorted_ops:
                if expr.startswith(op, i):
                    last_hit = (i, len(op), op)
                    i += len(op)
                    break
            else:
                i += 1
            continue
        i += 1
    if last_hit is None:
        return None
    idx, op_len, op = last_hit
    lhs = expr[:idx].strip()
    rhs = expr[idx + op_len :].strip()
    if not lhs or not rhs:
        return None
    return (op, lhs, rhs)


def _eval_nat_expr(expr: str, _depth: int = 0) -> int | None:
    """Evaluate constant Lean 4 Nat expressions (`0`, `1_000`, `0 + 1`, `Nat.succ`, `*`, `-`, `/`, `%`, `min`, `max`)."""
    if _depth > 12:
        return None
    s = _strip_nat_ascription(_normalize_ret_prop(expr, allow_type_ascriptions=True))
    if not s:
        return None
    lit = _parse_nat_literal(s)
    if lit is not None:
        return lit

    s_core = _ROOT_PREFIX_RE.sub("", s).strip()
    if s_core.endswith(".succ") and len(s_core) > 5:
        recv = s_core[:-5].strip()
        if recv and recv[-1] != ".":
            inner = _eval_nat_expr(recv, _depth + 1)
            if inner is not None:
                return inner + 1

    m_succ = re.match(r"^(?:«Nat»|Nat)\.(?:«succ»|succ)\s+(.+)$", s_core, re.DOTALL)
    if m_succ:
        tail = m_succ.group(1).strip()
        if tail.startswith("<|"):
            tail = tail[2:].strip()
        elif tail.startswith("$"):
            tail = tail[1:].strip()
        res = _read_one_lean_term_arg(tail, 0)
        if res is not None and not tail[res[1] :].strip():
            inner = _eval_nat_expr(res[0], _depth + 1)
            if inner is not None:
                return inner + 1

    add_sub = _split_depth0_arith(s, ("+", "-"))
    if add_sub is not None:
        op, lhs, rhs = add_sub
        lv = _eval_nat_expr(lhs, _depth + 1)
        rv = _eval_nat_expr(rhs, _depth + 1)
        if lv is not None and rv is not None:
            return (lv + rv) if op == "+" else max(0, lv - rv)
        return None

    mul_div = _split_depth0_arith(s, ("*", "/", "%"))
    if mul_div is not None:
        op, lhs, rhs = mul_div
        lv = _eval_nat_expr(lhs, _depth + 1)
        rv = _eval_nat_expr(rhs, _depth + 1)
        if lv is not None and rv is not None:
            if op == "*":
                return lv * rv
            if op == "/":
                return (lv // rv) if rv != 0 else 0
            return (lv % rv) if rv != 0 else lv
        return None

    bin_nat = _split_prefix_binary_app(s, ("Nat.add", "Nat.sub", "Nat.mul", "min", "max"))
    if bin_nat is not None:
        head, lhs, rhs = bin_nat
        lv = _eval_nat_expr(lhs, _depth + 1)
        rv = _eval_nat_expr(rhs, _depth + 1)
        if lv is not None and rv is not None:
            if head == "Nat.add":
                return lv + rv
            if head == "Nat.sub":
                return max(0, lv - rv)
            if head == "Nat.mul":
                return lv * rv
            if head == "min":
                return min(lv, rv)
            if head == "max":
                return max(lv, rv)
    return None


def _strip_typed_ascription(expr: str, allowed_types: set[str]) -> str:
    """Strip trailing depth-0 `: T` ascription if canonicalized `T` is in `allowed_types`."""
    s = _unwrap_outer_parens(expr)
    depth = 0
    last_colon: int | None = None
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if s[i : i + 2] == ":=":
                i += 2
                continue
            last_colon = i
        i += 1
    if last_colon is not None:
        rhs = _canonicalize_simple_atom(_unwrap_outer_parens(s[last_colon + 1 :]))
        if rhs in allowed_types:
            return _unwrap_outer_parens(s[:last_colon])
    return s


def _split_depth0_bool_op(
    expr: str, ops: tuple[str, ...], *, unique: bool = False
) -> tuple[str, str, str] | None:
    """Split `expr` at depth-0 Boolean operator in `ops` (last hit unless `unique=True`)."""
    depth = 0
    hits: list[tuple[int, int, str]] = []
    i = 0
    n = len(expr)
    sorted_ops = tuple(sorted(ops, key=len, reverse=True))
    while i < n:
        ch = expr[i]
        if ch == "«":
            close = expr.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if _starts_quantifier_or_binder_at(expr, i):
                break
            matched_op: str | None = None
            for op in sorted_ops:
                if expr.startswith(op, i):
                    matched_op = op
                    break
            if matched_op is not None:
                hits.append((i, len(matched_op), matched_op))
                i += len(matched_op)
                continue
            if expr[i : i + 3] == "<->":
                i += 3
                continue
            if expr[i : i + 2] in ("->", "=>", ":=", "<|", "|>", "++", "<=", ">="):
                i += 2
                continue
        i += 1
    if not hits:
        return None
    if unique and len(hits) != 1:
        return None
    idx, op_len, op = hits[-1]
    lhs = expr[:idx].strip()
    rhs = expr[idx + op_len :].strip()
    if not lhs or not rhs:
        return None
    return (op, lhs, rhs)


def _eval_bool_expr(expr: str, _depth: int = 0) -> bool | None:
    """
    Evaluate closed constant Lean 4 `Bool` expressions (`true`, `false`, `.true`, `.false`,
    `Bool.true`, `Bool.false`, `!` / `Bool.not` / `not`, `&&` / `Bool.and`, `||` / `Bool.or`,
    `==` / `!=` / `BEq.beq` / `bne` / `Bool.beq` / `Nat.beq` / `Nat.ble` / `Nat.blt`,
    `decide P`, `if`/`ite`/`dite`/`cond`, and `match`). Returns `None` if symbolic or non-Bool.
    """
    if _depth > 12:
        return None
    s = _normalize_ret_prop(expr, allow_type_ascriptions=True)
    if not s:
        return None
    s_no_asc = _strip_typed_ascription(s, {"Bool"})
    if s_no_asc != s:
        s = _normalize_ret_prop(s_no_asc, allow_type_ascriptions=True)
    atom = _canonicalize_simple_atom(s)
    if atom == "true":
        return True
    if atom == "false":
        return False

    dec = _unwrap_decide(s)
    if dec is not None:
        if _is_vacuous_true_prop(dec, _depth + 1) or _is_concrete_nat_ne_true(dec, _depth + 1):
            return True
        if _is_uninhabited_type(dec, _depth + 1):
            return False
        return None

    match_res = _split_top_level_match(s)
    if match_res is not None:
        scrut, arms = match_res
        sel = _select_match_arm_rhss(scrut, arms)
        if sel:
            vals = [_eval_bool_expr(r, _depth + 1) for r in sel]
            if all(v is True for v in vals):
                return True
            if all(v is False for v in vals):
                return False
        return None

    ite = _split_top_level_ite(s)
    if ite is not None:
        cond, tb, eb = ite
        c_val = _eval_cond_truth(cond, _depth + 1)
        if c_val is True:
            return _eval_bool_expr(tb, _depth + 1)
        if c_val is False:
            return _eval_bool_expr(eb, _depth + 1)
        tv = _eval_bool_expr(tb, _depth + 1)
        ev = _eval_bool_expr(eb, _depth + 1)
        if tv is not None and tv == ev:
            return tv
        return None

    or_split = _split_depth0_bool_op(s, ("||",), unique=False)
    if or_split is not None:
        _, lhs, rhs = or_split
        lv = _eval_bool_expr(lhs, _depth + 1)
        rv = _eval_bool_expr(rhs, _depth + 1)
        if lv is not None and rv is not None:
            return lv or rv
        return None

    and_split = _split_depth0_bool_op(s, ("&&",), unique=False)
    if and_split is not None:
        _, lhs, rhs = and_split
        lv = _eval_bool_expr(lhs, _depth + 1)
        rv = _eval_bool_expr(rhs, _depth + 1)
        if lv is not None and rv is not None:
            return lv and rv
        return None

    beq_split = _split_depth0_bool_op(s, ("==", "!="), unique=True)
    if beq_split is not None:
        op, lhs, rhs = beq_split
        ln = _eval_nat_expr(lhs, _depth + 1)
        if ln is None:
            ln = _eval_collection_len_expr(lhs)
        rn = _eval_nat_expr(rhs, _depth + 1)
        if rn is None:
            rn = _eval_collection_len_expr(rhs)
        if ln is not None and rn is not None:
            return (ln == rn) if op == "==" else (ln != rn)
        lb = _eval_bool_expr(lhs, _depth + 1)
        rb = _eval_bool_expr(rhs, _depth + 1)
        if lb is not None and rb is not None:
            return (lb == rb) if op == "==" else (lb != rb)
        return None

    bin_bool = _split_prefix_binary_app(
        s, ("BEq.beq", "bne", "Bool.beq", "Bool.and", "Bool.or", "Nat.beq", "Nat.ble", "Nat.blt")
    )
    if bin_bool is not None:
        head, lhs, rhs = bin_bool
        if head in ("Bool.and", "Bool.or"):
            lb = _eval_bool_expr(lhs, _depth + 1)
            rb = _eval_bool_expr(rhs, _depth + 1)
            if lb is not None and rb is not None:
                return (lb and rb) if head == "Bool.and" else (lb or rb)
            return None
        if head in ("Nat.beq", "Nat.ble", "Nat.blt"):
            ln = _eval_nat_expr(lhs, _depth + 1)
            if ln is None:
                ln = _eval_collection_len_expr(lhs)
            rn = _eval_nat_expr(rhs, _depth + 1)
            if rn is None:
                rn = _eval_collection_len_expr(rhs)
            if ln is not None and rn is not None:
                if head == "Nat.beq":
                    return ln == rn
                if head == "Nat.ble":
                    return ln <= rn
                return ln < rn
            return None
        ln = _eval_nat_expr(lhs, _depth + 1)
        if ln is None:
            ln = _eval_collection_len_expr(lhs)
        rn = _eval_nat_expr(rhs, _depth + 1)
        if rn is None:
            rn = _eval_collection_len_expr(rhs)
        if ln is not None and rn is not None:
            return (ln != rn) if head == "bne" else (ln == rn)
        lb = _eval_bool_expr(lhs, _depth + 1)
        rb = _eval_bool_expr(rhs, _depth + 1)
        if lb is not None and rb is not None:
            return (lb != rb) if head == "bne" else (lb == rb)
        return None

    if s.startswith("!") and not s.startswith("!="):
        inner = _eval_bool_expr(s[1:].strip(), _depth + 1)
        return (not inner) if inner is not None else None

    un_not = _split_unary_type_app(s, ("Bool.not", "not"))
    if un_not is not None:
        inner = _eval_bool_expr(un_not[1], _depth + 1)
        return (not inner) if inner is not None else None

    return None


def _min_nat_expr(expr: str, _depth: int = 0) -> int:
    """Return a sound lower bound (>= 0) on Nat expression `expr` (e.g. `n + 1` -> >= 1, `Nat.succ n` -> >= 1)."""
    if _depth > 12:
        return 0
    val = _eval_nat_expr(expr, _depth + 1)
    if val is not None:
        return max(0, val)
    s = _strip_nat_ascription(_normalize_ret_prop(expr, allow_type_ascriptions=True))
    if not s:
        return 0
    s_core = _ROOT_PREFIX_RE.sub("", s).strip()
    if s_core.endswith(".succ") and len(s_core) > 5:
        recv = s_core[:-5].strip()
        if recv and recv[-1] != ".":
            return _min_nat_expr(recv, _depth + 1) + 1
    m_succ = re.match(r"^(?:«Nat»|Nat)\.(?:«succ»|succ)\s+(.+)$", s_core, re.DOTALL)
    if m_succ:
        tail = m_succ.group(1).strip()
        if tail.startswith("<|"):
            tail = tail[2:].strip()
        elif tail.startswith("$"):
            tail = tail[1:].strip()
        res = _read_one_lean_term_arg(tail, 0)
        if res is not None and not tail[res[1] :].strip():
            return _min_nat_expr(res[0], _depth + 1) + 1

    add_sub = _split_depth0_arith(s, ("+", "-"))
    if add_sub is not None:
        op, lhs, rhs = add_sub
        ml = _min_nat_expr(lhs, _depth + 1)
        if op == "+":
            return ml + _min_nat_expr(rhs, _depth + 1)
        rv = _eval_nat_expr(rhs, _depth + 1)
        return max(0, ml - rv) if rv is not None else 0

    mul_div = _split_depth0_arith(s, ("*", "/", "%"))
    if mul_div is not None:
        op, lhs, rhs = mul_div
        if op == "*":
            return _min_nat_expr(lhs, _depth + 1) * _min_nat_expr(rhs, _depth + 1)
        return 0

    bin_nat = _split_prefix_binary_app(s, ("Nat.add", "Nat.sub", "Nat.mul", "min", "max"))
    if bin_nat is not None:
        head, lhs, rhs = bin_nat
        ml = _min_nat_expr(lhs, _depth + 1)
        mr = _min_nat_expr(rhs, _depth + 1)
        if head == "Nat.add":
            return ml + mr
        if head == "Nat.mul":
            return ml * mr
        if head == "max":
            return max(ml, mr)
        if head == "min":
            return min(ml, mr)
        if head == "Nat.sub":
            rv = _eval_nat_expr(rhs, _depth + 1)
            return max(0, ml - rv) if rv is not None else 0
    return 0


def _read_one_lean_term_arg(s: str, pos: int) -> tuple[str, int] | None:
    """Read one Lean 4 function-application argument atom starting at/after `pos` (including `.ctor` & `.{u}`)."""
    n = len(s)
    while pos < n and s[pos].isspace():
        pos += 1
    if pos >= n:
        return None
    start = pos
    ch = s[pos]
    if ch in _OPEN_BRACKETS:
        close = _find_matching_bracket(s, pos)
        if close is None:
            return None
        end = close + 1
    elif ch == "#" and pos + 1 < n and s[pos + 1] == "[":
        close = _find_matching_bracket(s, pos + 1)
        if close is None:
            return None
        end = close + 1
    elif ch == "⟨":
        ang_d = 0
        end = pos
        while end < n:
            ac = s[end]
            if ac == "«":
                cl = s.find("»", end + 1)
                if cl == -1:
                    return None
                end = cl + 1
                continue
            if ac == "⟨":
                ang_d += 1
            elif ac == "⟩":
                ang_d -= 1
                if ang_d == 0:
                    end += 1
                    break
            end += 1
        else:
            return None
        if ang_d != 0:
            return None
    elif ch == "!" and s[pos : pos + 2] != "!=":
        sub = _read_one_lean_term_arg(s, pos + 1)
        if sub is None:
            return None
        return (s[start : sub[1]], sub[1])
    elif ch == "«":
        close = s.find("»", pos + 1)
        if close == -1:
            return None
        end = close + 1
    elif ch == "." and pos + 1 < n:
        if s[pos + 1] == "«":
            close = s.find("»", pos + 2)
            if close == -1:
                return None
            end = close + 1
        elif _is_lean_ident_prefix_char(s[pos + 1]):
            end = pos + 2
            while end < n and _is_lean_ident_prefix_char(s[end]):
                end += 1
        else:
            return None
    elif ch.isalnum() or ch == "_":
        end = pos + 1
        while end < n and _is_lean_ident_prefix_char(s[end]):
            end += 1
    else:
        return None

    while end < n and s[end] == ".":
        if end + 1 >= n:
            return None
        if s[end + 1] == "{" and (end == start or s[end - 1] != "."):
            close = _find_matching_bracket(s, end + 1)
            if close is None:
                return None
            end = close + 1
        elif s[end + 1] == "«":
            close = s.find("»", end + 2)
            if close == -1:
                return None
            end = close + 1
        elif _is_lean_ident_prefix_char(s[end + 1]):
            end += 1
            while end < n and _is_lean_ident_prefix_char(s[end]):
                end += 1
        else:
            return None
    return (s[start:end], end)


def _parse_named_arg(arg: str) -> tuple[str, str] | None:
    """If `arg` is wrapped in `(...)` as `(name := val)` at depth 0, return `(name, val)`; else None."""
    s = arg.strip()
    if not (s.startswith("(") and s.endswith(")")):
        return None
    unwrapped = _unwrap_outer_parens(s)
    if len(unwrapped) >= len(s):
        return None
    depth = 0
    i = 0
    n = len(unwrapped)
    while i < n:
        ch = unwrapped[i]
        if ch == "«":
            close = unwrapped.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and unwrapped[i : i + 2] == ":=":
            name = _canonicalize_simple_atom(unwrapped[:i].strip())
            if _is_lean_simple_ident(name):
                val = unwrapped[i + 2 :].strip()
                if val:
                    return (name, _unwrap_outer_parens(val))
            return None
        i += 1
    return None


def _unwrap_named_arg(arg: str) -> str:
    """If `arg` is wrapped in `(...)` as `(name := val)`, return `val`; otherwise return `arg`."""
    parsed = _parse_named_arg(arg)
    return parsed[1] if parsed is not None else arg.strip()


def _collect_head_app_args(rest: str) -> list[str] | None:
    """
    Collect Lean application arguments from `rest` (handling `<|` / `$` tail application).
    Returns list of raw arg strings or None if `rest` cannot be parsed cleanly.
    """
    args: list[str] = []
    pos = 0
    n = len(rest)
    while True:
        while pos < n and rest[pos].isspace():
            pos += 1
        if pos >= n:
            return args
        if rest.startswith("<|", pos):
            tail = rest[pos + 2 :].strip()
            if not tail:
                return None
            args.append(tail)
            return args
        if rest[pos] == "$":
            tail = rest[pos + 1 :].strip()
            if not tail:
                return None
            args.append(tail)
            return args
        res = _read_one_lean_term_arg(rest, pos)
        if res is None:
            return None
        arg_str, pos = res
        args.append(arg_str)
        if pos < n and not rest[pos].isspace():
            return None


def _split_prefix_binary_app(
    expr: str, head_names: tuple[str, ...]
) -> tuple[str, str, str] | None:
    """
    Parse a full prefix binary application `Head ... arg1 arg2` (including `<|` / `$`,
    optional `@`, `_root_.`, `«...»`, `{...}` / `[...]` implicits, and named `(α := ...)` /
    `(β := ...)` / `(a := ...)` / `(b := ...)` args), ensuring NO trailing tokens remain and
    dot-projections like `Or.inl` are excluded.
    """
    s = expr.strip()
    if not s:
        return None
    has_at = s.startswith("@")
    work = s[1:].strip() if has_at else s
    work = _ROOT_PREFIX_RE.sub("", work).strip()

    matched_head: str | None = None
    rest = ""
    for name in head_names:
        segs = name.split(".")
        pat = r"\s*\.\s*".join(rf"(?:«{re.escape(seg)}»|{re.escape(seg)})" for seg in segs)
        m = re.match(rf"^(?:{pat})(?![A-Za-z0-9_'.])", work)
        if m:
            matched_head = name
            rest = work[m.end() :]
            break
    if matched_head is None or not rest or not rest[0].isspace():
        return None

    raw_args = _collect_head_app_args(rest)
    if not raw_args:
        return None

    if has_at:
        if matched_head in ("Eq", "Ne") and len(raw_args) == 3:
            return (matched_head, _unwrap_named_arg(raw_args[1]), _unwrap_named_arg(raw_args[2]))
        if matched_head == "HEq" and len(raw_args) == 4:
            return (matched_head, _unwrap_named_arg(raw_args[1]), _unwrap_named_arg(raw_args[3]))
        if matched_head in ("LT.lt", "LE.le", "GT.gt", "GE.ge", "BEq.beq", "bne") and len(raw_args) == 4:
            return (matched_head, _unwrap_named_arg(raw_args[2]), _unwrap_named_arg(raw_args[3]))
        if matched_head in ("Prod.mk", "PProd.mk", "And.intro") and len(raw_args) == 4:
            return (matched_head, _unwrap_named_arg(raw_args[2]), _unwrap_named_arg(raw_args[3]))
        if len(raw_args) == 2:
            return (matched_head, _unwrap_named_arg(raw_args[0]), _unwrap_named_arg(raw_args[1]))
        return None

    named_vals: dict[str, str] = {}
    pos_vals: list[str] = []
    implicit_names = {"α", "β", "self", "inst"}
    for raw in raw_args:
        if raw.startswith(("{", "[", "\u2983")):
            continue
        parsed = _parse_named_arg(raw)
        if parsed is not None:
            k, v = parsed
            if k in implicit_names:
                continue
            named_vals[k] = v
        else:
            pos_vals.append(raw)

    if len(pos_vals) == 2 and not named_vals:
        return (matched_head, pos_vals[0], pos_vals[1])

    # Support explicit named value arguments e.g. `(a := ...) (b := ...)`
    if matched_head in ("Eq", "Ne", "HEq", "Or", "And", "Iff", "LT.lt", "LE.le", "GT.gt", "GE.ge", "Prod", "PProd", "Sum", "PSum", "BEq.beq", "bne"):
        a_val = named_vals.pop("a", None)
        b_val = named_vals.pop("b", None)
        if not named_vals:
            if a_val is not None and b_val is not None and not pos_vals:
                return (matched_head, a_val, b_val)
            if a_val is not None and b_val is None and len(pos_vals) == 1:
                return (matched_head, a_val, pos_vals[0])
            if b_val is not None and a_val is None and len(pos_vals) == 1:
                return (matched_head, pos_vals[0], b_val)
    return None


def _is_zero_universe_level(u_expr: str, _depth: int = 0) -> bool:
    """Return True if Lean 4 universe level `u_expr` is structurally zero (`0`, `0 + 0`, `max 0 0`, `imax u 0`, `((0))`)."""
    if _depth > 8:
        return False
    u = _unwrap_outer_parens(u_expr)
    if not u:
        return False
    u_canon = _canonicalize_simple_atom(u)
    if u_canon in {"0", "Nat.zero", "Level.zero"} or _parse_nat_literal(u_canon) == 0:
        return True

    add_parts = _split_depth0_connective(u, ("+",))
    if len(add_parts) > 1:
        return all(_is_zero_universe_level(part, _depth + 1) for part in add_parts)

    max_app = _split_prefix_binary_app(u, ("max",))
    if max_app is not None:
        _, a, b = max_app
        return _is_zero_universe_level(a, _depth + 1) and _is_zero_universe_level(b, _depth + 1)

    imax_app = _split_prefix_binary_app(u, ("imax",))
    if imax_app is not None:
        _, _a, b = imax_app
        return _is_zero_universe_level(b, _depth + 1)
    return False


def _strip_show_prefix(expr: str) -> str | None:
    """If `expr` starts with `show <T> from <body>`, return `<body>`."""
    s = expr.strip()
    m_show = re.match(r"^(?:«show»|show(?![A-Za-z0-9_'.]))", s)
    if not m_show:
        return None
    depth = 0
    show_depth = 1
    i = m_show.end()
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            left_ok = i == 0 or (not _is_lean_ident_prefix_char(s[i - 1]) and s[i - 1] != ".")
            if left_ok:
                if re.match(r"^(?:«show»|show(?![A-Za-z0-9_'.]))", s[i:]):
                    show_depth += 1
                    i += 4
                    continue
                m_from = re.match(r"^(?:«from»|from(?![A-Za-z0-9_'.]))", s[i:])
                if m_from:
                    show_depth -= 1
                    if show_depth == 0:
                        body = s[i + m_from.end() :].strip()
                        return body or None
                    i += m_from.end()
                    continue
        i += 1
    return None


def _is_prop_ascription_rhs(rhs: str, *, allow_type_ascriptions: bool) -> bool:
    """Return True iff `rhs` is a `Prop` / `Sort 0` (or `id Prop` / `show ... from Prop`) ascription target."""
    r = _unwrap_outer_parens(rhs)
    for _ in range(8):
        if not r:
            return False
        show_body = _strip_show_prefix(r)
        if show_body is not None:
            r = _unwrap_outer_parens(show_body)
            continue
        r_un_id = _unwrap_id_app(r)
        if r_un_id is not None:
            r = _unwrap_outer_parens(r_un_id)
            continue
        break
    if not r:
        return False
    if _find_top_level_arrow(r) is not None or _has_depth0_binary_connective(r):
        return False
    r_core = _canonicalize_simple_atom(_ROOT_PREFIX_RE.sub("", r).strip())
    if r_core == "Prop":
        return True
    m_sort = re.match(r"^(?:«Sort»|Sort(?![A-Za-z0-9_'.]))(?:\s+(.*))?$", r_core, re.DOTALL)
    if m_sort:
        u_arg = (m_sort.group(1) or "").strip()
        if not u_arg:
            return False
        return True if allow_type_ascriptions else _is_zero_universe_level(u_arg)
    if allow_type_ascriptions and re.match(
        r"^(?:«Type»|Type(?![A-Za-z0-9_'.]))(?:\s+.*)?$", r_core, re.DOTALL
    ):
        return True
    return False


def _extract_ident_tokens(text: str) -> list[str]:
    """Extract Unicode-aware Lean identifier tokens from binder LHS text."""
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isalpha() or ch == "_":
            end = i + 1
            while end < n and _is_lean_ident_prefix_char(text[end]):
                end += 1
            tok = text[i:end]
            if tok not in _LEAN_RESERVED_KWS:
                tokens.append(tok)
            i = end
            continue
        i += 1
    return tokens


def _extract_binder_var_names(span: str) -> set[str]:
    """Extract bound variable identifier names from a Lean binder span (`∀`/`∃`/`fun`/`(x : T)`)."""
    names: set[str] = set()
    pre = span.strip()
    if not pre:
        return names
    binders = _extract_pre_colon_binders(pre, has_ret_type=False)
    if binders:
        depth = 0
        bare_chunks: list[str] = []
        i = 0
        n_p = len(pre)
        while i < n_p:
            ch = pre[i]
            if ch == "«":
                close = pre.find("»", i + 1)
                i = close + 1 if close != -1 else n_p
                bare_chunks.append(" ")
                continue
            if pre[i : i + 2] == "@[":
                close = _find_matching_bracket(pre, i + 1)
                if close is not None:
                    i = close + 1
                    bare_chunks.append(" ")
                    continue
            if ch in _OPEN_BRACKETS:
                depth += 1
                bare_chunks.append(" ")
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
                bare_chunks.append(" ")
            elif depth == 0:
                bare_chunks.append(ch)
            i += 1
        for tok in _extract_ident_tokens("".join(bare_chunks)):
            if tok != "_":
                names.add(tok)
        for k, inner in binders:
            if k == "[" and not _has_depth0_colon(inner):
                continue
            names.update(_extract_binder_var_names(inner))
        return names
    # Single binder span `a b : T` or `a`
    depth = 0
    lhs = pre
    for idx, ch in enumerate(pre):
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and pre[idx : idx + 2] != ":=":
            lhs = pre[:idx]
            break
    for tok in _extract_ident_tokens(lhs):
        if tok != "_":
            names.add(tok)
    return names


def _extract_typed_binders(span: str) -> list[tuple[str, str]]:
    """Extract `[(var_name, type_expr), ...]` pairs from a quantifier binder span."""
    out: list[tuple[str, str]] = []
    pre = span.strip()
    if not pre:
        return out
    binders = _extract_pre_colon_binders(pre, has_ret_type=False)
    targets = binders if binders else [("(", pre)]
    for kind, inner in targets:
        tpart = _binder_type_part(kind, inner)
        if not tpart:
            continue
        depth = 0
        lhs = ""
        for idx, ch in enumerate(inner):
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":" and inner[idx : idx + 2] != ":=":
                lhs = inner[:idx].strip()
                break
        if lhs:
            for tok in _extract_ident_tokens(lhs):
                if tok != "_":
                    out.append((tok, tpart))
    return out


def _split_typed_binder_entries(span: str) -> list[tuple[str, str, str]]:
    """
    Return `[(raw_binder, var_name, type_expr), ...]` for `span` if EVERY binder in `span`
    is explicitly typed with zero bare unannotated identifiers; otherwise return `[]`.
    """
    pre = span.strip()
    if not pre:
        return []
    out: list[tuple[str, str, str]] = []
    if _has_depth0_colon(pre):
        targets: list[tuple[str, str]] = [("(", pre)]
    else:
        matched_spans: list[tuple[int, int]] = []
        binders: list[tuple[str, str]] = []
        i = 0
        n = len(pre)
        while i < n:
            ch = pre[i]
            if ch == "«":
                close = pre.find("»", i + 1)
                if close == -1:
                    return []
                i = close + 1
                continue
            if ch in _OPEN_BRACKETS:
                close = _find_matching_bracket(pre, i)
                if close is None:
                    return []
                matched_spans.append((i, close + 1))
                binders.append((ch, pre[i + 1 : close]))
                i = close + 1
                continue
            i += 1
        if not binders:
            return []
        pos = 0
        for s_idx, e_idx in matched_spans:
            if pre[pos:s_idx].strip():
                return []
            pos = e_idx
        if pre[pos:].strip():
            return []
        targets = binders

    for kind, inner in targets:
        tpart = _binder_type_part(kind, inner)
        if not tpart:
            return []
        depth = 0
        colon_idx: int | None = None
        for idx, ch in enumerate(inner):
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":" and inner[idx : idx + 2] != ":=":
                colon_idx = idx
                break
        close_ch = _BRACKET_PAIRS.get(kind, ")")
        if colon_idx is not None:
            lhs = inner[:colon_idx].strip()
            toks = _extract_ident_tokens(lhs)
            if not toks:
                return []
            for tok in toks:
                out.append((f"{kind}{tok} : {tpart}{close_ch}", tok, tpart))
        elif kind == "[":
            out.append((f"[{tpart}]", "_", tpart))
        else:
            return []
    return out


def _is_type_universe_expr(btype: str) -> str | None:
    """Return `'Prop'` if `btype` is `Prop`/`Sort 0`, `'Type'` if `Type*`/`Sort (>=1)`, else None."""
    bt = _normalize_ret_prop(btype, allow_type_ascriptions=True)
    bt_core = _canonicalize_simple_atom(_ROOT_PREFIX_RE.sub("", bt).strip())
    if bt_core == "Prop":
        return "Prop"
    if re.match(r"^(?:«Type»|Type(?![A-Za-z0-9_'.]))(?:\s+.*)?$", bt_core, re.DOTALL):
        return "Type"
    m_sort = re.match(r"^(?:«Sort»|Sort(?![A-Za-z0-9_'.]))\s+(.+)$", bt_core, re.DOTALL)
    if m_sort:
        u_arg = m_sort.group(1).strip()
        if _is_zero_universe_level(u_arg):
            return "Prop"
        u_nat = _eval_nat_expr(u_arg)
        if (u_nat is not None and u_nat >= 1) or _min_nat_expr(u_arg) >= 1:
            return "Type"
    return None


def _substitute_free_vars(body: str, subst_map: dict[str, str]) -> str:
    """
    Scope-aware substitution of free simple identifiers in `subst_map` across Lean 4 code:
      - Respects shadowing by inner `∀`/`forall`/`∃`/`fun`/`λ`/`let`/`have`/`letI`/`haveI`
        (both semicolon- and newline-terminated `let`s), Pi-binders `(x : T) → ...`,
        `{ x : T // ... }`, and `Σ x : A, ...`.
      - Skips `«...»` guillemets, `@[...]` attributes, `.field` projections, and `(name := ...)` labels.
    """
    clean_map = {
        k: v
        for k, v in subst_map.items()
        if k and k != "_" and _is_lean_simple_ident(k) and v and len(v) <= 512
    }
    if not clean_map or not body:
        return body

    out: list[str] = []
    scope_stack: list[tuple[int, set[str]]] = []
    # Pending binder waiting for its delimiter (`,`, `=>`, `↦`, `:=`/`;`/`\n` body, `//`)
    pending_binder: list[dict[str, Any]] = []
    depth = 0
    last_nl = -1
    i = 0
    n = len(body)

    def _is_shadowed(name: str) -> bool:
        if any(name in frame[1] for frame in scope_stack):
            return True
        for pb in pending_binder:
            if pb["kind"] == "let" and pb["stage"] == "in_rhs" and name in pb["rhs_names"]:
                return True
            if (
                pb["kind"] in ("quant", "fun")
                and depth > pb["depth"]
                and name in pb["bound_sub_names"]
            ):
                return True
        return False

    while i < n:
        ch = body[i]
        if ch == "«":
            close = body.find("»", i + 1)
            end = close + 1 if close != -1 else n
            seg = body[i:end]
            nl_off = seg.rfind("\n")
            if nl_off != -1:
                last_nl = i + nl_off
            out.append(seg)
            i = end
            continue

        if body[i : i + 2] == "@[":
            close = _find_matching_bracket(body, i + 1)
            if close is not None:
                seg = body[i : close + 1]
                nl_off = seg.rfind("\n")
                if nl_off != -1:
                    last_nl = i + nl_off
                out.append(seg)
                i = close + 1
                continue

        if ch in _OPEN_BRACKETS:
            if ch in ("(", "{", "\u2983"):
                close = _find_matching_bracket(body, i)
                is_subtype_brace = False
                if close is not None:
                    inner = body[i + 1 : close]
                    if ch == "{":
                        sub_d = 0
                        slash_idx: int | None = None
                        for k_i, k_c in enumerate(inner):
                            if k_c in _OPEN_BRACKETS:
                                sub_d += 1
                            elif k_c in _CLOSE_BRACKETS:
                                sub_d = max(0, sub_d - 1)
                            elif sub_d == 0 and inner[k_i : k_i + 2] == "//":
                                slash_idx = k_i
                                break
                        if slash_idx is not None:
                            is_subtype_brace = True
                            bnames = _extract_binder_var_names(inner[:slash_idx])
                            if bnames:
                                pending_binder.append(
                                    {
                                        "kind": "subtype",
                                        "depth": depth + 1,
                                        "names": bnames,
                                        "delim": "//",
                                        "seen_colon": False,
                                        "sub_seen_colon": False,
                                        "pending_sub_names": set(),
                                        "bound_sub_names": set(),
                                    }
                                )
                    if not is_subtype_brace:
                        after = body[close + 1 :].lstrip()
                        if after.startswith(("→", "->")):
                            tpart = _binder_type_part(ch, inner)
                            if tpart:
                                bnames = _extract_binder_var_names(inner)
                                if bnames:
                                    scope_stack.append((depth, bnames))
                    if (
                        pending_binder
                        and pending_binder[-1]["kind"] in ("quant", "fun")
                        and pending_binder[-1]["depth"] == depth
                        and not pending_binder[-1]["seen_colon"]
                    ):
                        pending_binder[-1]["sub_seen_colon"] = False
                        pending_binder[-1]["pending_sub_names"] = _extract_binder_var_names(inner)
            depth += 1
            out.append(ch)
            i += 1
            continue

        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            while scope_stack and scope_stack[-1][0] > depth:
                scope_stack.pop()
            while pending_binder and pending_binder[-1]["depth"] > depth:
                pending_binder.pop()
            if (
                pending_binder
                and pending_binder[-1]["kind"] in ("quant", "fun")
                and pending_binder[-1]["depth"] == depth
                and pending_binder[-1]["pending_sub_names"]
            ):
                pending_binder[-1]["bound_sub_names"].update(
                    pending_binder[-1]["pending_sub_names"]
                )
                pending_binder[-1]["pending_sub_names"] = set()
            out.append(ch)
            i += 1
            continue

        if pending_binder:
            top_b = pending_binder[-1]
            if (
                depth == top_b["depth"] + 1
                and top_b["kind"] in ("quant", "fun")
                and not top_b["seen_colon"]
                and ch == ":"
                and body[i : i + 2] != ":="
            ):
                top_b["sub_seen_colon"] = True
            elif depth == top_b["depth"]:
                if (
                    top_b["kind"] in ("quant", "fun", "subtype")
                    and ch == ":"
                    and body[i : i + 2] != ":="
                ):
                    top_b["seen_colon"] = True
                elif top_b["kind"] == "quant" and ch == ",":
                    scope_stack.append((depth, top_b["names"]))
                    pending_binder.pop()
                    out.append(ch)
                    i += 1
                    continue
                elif top_b["kind"] == "fun" and (body[i : i + 2] == "=>" or ch == "↦"):
                    scope_stack.append((depth, top_b["names"]))
                    pending_binder.pop()
                    step = 2 if body[i : i + 2] == "=>" else 1
                    out.append(body[i : i + step])
                    i += step
                    continue
                elif top_b["kind"] == "subtype" and body[i : i + 2] == "//":
                    scope_stack.append((depth, top_b["names"]))
                    pending_binder.pop()
                    out.append("//")
                    i += 2
                    continue
                elif top_b["kind"] == "let":
                    if top_b["stage"] == "await_assign" and ch == ":" and body[i : i + 2] != ":=":
                        top_b["seen_ret_colon"] = True
                    elif top_b["stage"] == "await_assign" and body[i : i + 2] == ":=":
                        top_b["stage"] = "in_rhs"
                        top_b["rhs_start"] = i + 2
                        top_b["cur_frag_start"] = i + 2
                        top_b["rhs_scope_mark"] = len(scope_stack)
                        out.append(":=")
                        i += 2
                        continue
                    elif (
                        top_b["stage"] == "await_assign"
                        and ch == "|"
                        and body[i : i + 2] not in ("||", "|>")
                        and not (i > 0 and body[i - 1] == "<")
                    ):
                        top_b["stage"] = "in_rhs"
                        top_b["in_match"] = True
                        top_b["rhs_start"] = i
                        top_b["cur_frag_start"] = i
                        top_b["rhs_scope_mark"] = len(scope_stack)
                        out.append("|")
                        i += 1
                        continue
                    elif top_b["stage"] == "in_rhs" and ch == ";":
                        del scope_stack[top_b["rhs_scope_mark"] :]
                        if top_b["names"]:
                            scope_stack.append((depth, top_b["names"]))
                        pending_binder.pop()
                        out.append(";")
                        i += 1
                        continue
                    elif top_b["stage"] == "in_rhs" and ch == "\n":
                        scan_pos = i + 1
                        nxt_line = ""
                        while scan_pos < n:
                            le = body.find("\n", scan_pos)
                            if le == -1:
                                le = n
                            cand = body[scan_pos:le]
                            if cand.strip():
                                nxt_line = cand
                                break
                            scan_pos = le + 1
                        if nxt_line:
                            nxt_indent = len(nxt_line) - len(nxt_line.lstrip(" \t"))
                            nxt_stripped = nxt_line.lstrip(" \t\r")
                            popped_inner = False
                            while (
                                pending_binder
                                and pending_binder[-1]["kind"] == "let"
                                and pending_binder[-1]["depth"] == depth
                                and pending_binder[-1]["stage"] == "in_rhs"
                            ):
                                top = pending_binder[-1]
                                if popped_inner:
                                    if top["rhs_multiline"] is None:
                                        top["rhs_multiline"] = True
                                        top["rhs_block_indent"] = nxt_indent
                                    top["cur_frag_start"] = i + 1
                                    break
                                if top["rhs_multiline"] is None:
                                    first_frag = body[top["rhs_start"] : i].strip()
                                    incomplete = (
                                        not first_frag
                                        or any(first_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS)
                                        or bool(_LINE_END_INCOMPLETE_KWS.search(first_frag))
                                    )
                                    if incomplete:
                                        top["rhs_multiline"] = True
                                        top["rhs_block_indent"] = nxt_indent
                                        top["cur_frag_start"] = i + 1
                                        break
                                    top["rhs_multiline"] = False

                                is_cont = bool(_LINE_START_CONTINUATION_RE.match(nxt_stripped))
                                is_match_arm = bool(
                                    top["in_match"]
                                    and nxt_stripped.startswith("|")
                                    and not nxt_stripped.startswith(("||", "|>"))
                                )
                                prev_frag = body[top["cur_frag_start"] : i].strip()
                                prev_complete = bool(
                                    prev_frag
                                    and not any(prev_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS)
                                    and not _LINE_END_INCOMPLETE_KWS.search(prev_frag)
                                )
                                if not top["rhs_multiline"]:
                                    if not prev_complete or is_cont or is_match_arm:
                                        top["rhs_multiline"] = True
                                        top["rhs_block_indent"] = nxt_indent
                                        top["cur_frag_start"] = i + 1
                                        break
                                    del scope_stack[top["rhs_scope_mark"] :]
                                    if top["names"]:
                                        scope_stack.append((depth, top["names"]))
                                    pending_binder.pop()
                                    popped_inner = True
                                    continue

                                rbi = top["rhs_block_indent"]
                                should_pop = False
                                if prev_complete and not is_cont and not is_match_arm and rbi is not None:
                                    if top["in_match"]:
                                        should_pop = nxt_indent <= rbi
                                    else:
                                        should_pop = nxt_indent < rbi or (
                                            nxt_indent <= rbi and nxt_indent <= top["let_col"]
                                        )
                                if should_pop:
                                    del scope_stack[top["rhs_scope_mark"] :]
                                    if top["names"]:
                                        scope_stack.append((depth, top["names"]))
                                    pending_binder.pop()
                                    popped_inner = True
                                    continue
                                top["cur_frag_start"] = i + 1
                                break
                        last_nl = i
                        out.append("\n")
                        i += 1
                        continue

        if ch == "\n":
            last_nl = i
            out.append("\n")
            i += 1
            continue

        left_ok = i == 0 or (not _is_lean_ident_prefix_char(body[i - 1]) and body[i - 1] != ".")
        if left_ok:
            if body[i] in ("∀", "∃", "Σ"):
                scan_d = depth
                j = i + 1
                comma_pos: int | None = None
                while j < n:
                    jc = body[j]
                    if jc == "«":
                        cl = body.find("»", j + 1)
                        j = cl + 1 if cl != -1 else n
                        continue
                    if jc in _OPEN_BRACKETS:
                        scan_d += 1
                    elif jc in _CLOSE_BRACKETS:
                        if scan_d <= depth:
                            break
                        scan_d -= 1
                    elif scan_d == depth and jc == ",":
                        comma_pos = j
                        break
                    j += 1
                if comma_pos is not None:
                    bnames = _extract_binder_var_names(body[i + 1 : comma_pos])
                    if bnames:
                        pending_binder.append(
                            {
                                "kind": "quant",
                                "depth": depth,
                                "names": bnames,
                                "seen_colon": False,
                                "sub_seen_colon": False,
                                "pending_sub_names": set(),
                                "bound_sub_names": set(),
                            }
                        )
                out.append(ch)
                i += 1
                continue

            m_forall_kw = re.match(r"^forall(?![A-Za-z0-9_'])", body[i:])
            if m_forall_kw:
                scan_d = depth
                j = i + m_forall_kw.end()
                comma_pos = None
                while j < n:
                    jc = body[j]
                    if jc == "«":
                        cl = body.find("»", j + 1)
                        j = cl + 1 if cl != -1 else n
                        continue
                    if jc in _OPEN_BRACKETS:
                        scan_d += 1
                    elif jc in _CLOSE_BRACKETS:
                        if scan_d <= depth:
                            break
                        scan_d -= 1
                    elif scan_d == depth and jc == ",":
                        comma_pos = j
                        break
                    j += 1
                if comma_pos is not None:
                    bnames = _extract_binder_var_names(body[i + m_forall_kw.end() : comma_pos])
                    if bnames:
                        pending_binder.append(
                            {
                                "kind": "quant",
                                "depth": depth,
                                "names": bnames,
                                "seen_colon": False,
                                "sub_seen_colon": False,
                                "pending_sub_names": set(),
                                "bound_sub_names": set(),
                            }
                        )
                out.append(m_forall_kw.group(0))
                i += m_forall_kw.end()
                continue

            if re.match(r"^match(?![A-Za-z0-9_'])", body[i:]):
                if (
                    pending_binder
                    and pending_binder[-1]["kind"] == "let"
                    and pending_binder[-1]["depth"] == depth
                    and pending_binder[-1]["stage"] == "in_rhs"
                ):
                    pending_binder[-1]["in_match"] = True
                out.append("match")
                i += 5
                continue

            if body[i] == "λ" or re.match(r"^fun(?![A-Za-z0-9_'])", body[i:]):
                if (
                    pending_binder
                    and pending_binder[-1]["kind"] == "let"
                    and pending_binder[-1]["depth"] == depth
                    and pending_binder[-1]["stage"] == "in_rhs"
                ):
                    pending_binder[-1]["in_match"] = True
                kw_len = 1 if body[i] == "λ" else 3
                scan_d = depth
                j = i + kw_len
                arrow_pos: int | None = None
                while j < n:
                    jc = body[j]
                    if jc == "«":
                        cl = body.find("»", j + 1)
                        j = cl + 1 if cl != -1 else n
                        continue
                    if jc in _OPEN_BRACKETS:
                        scan_d += 1
                    elif jc in _CLOSE_BRACKETS:
                        if scan_d <= depth:
                            break
                        scan_d -= 1
                    elif scan_d == depth:
                        if jc == "|" and body[j : j + 2] not in ("||", "|>") and not (j > 0 and body[j - 1] == "<"):
                            break
                        if body[j : j + 2] == "=>" or jc == "↦":
                            arrow_pos = j
                            break
                    j += 1
                if arrow_pos is not None:
                    bnames = _extract_binder_var_names(body[i + kw_len : arrow_pos])
                    if bnames:
                        pending_binder.append(
                            {
                                "kind": "fun",
                                "depth": depth,
                                "names": bnames,
                                "seen_colon": False,
                                "sub_seen_colon": False,
                                "pending_sub_names": set(),
                                "bound_sub_names": set(),
                            }
                        )
                out.append(body[i : i + kw_len])
                i += kw_len
                continue

            m_let_kw = _LET_HAVE_KW_RE.match(body[i:])
            if m_let_kw:
                let_col = i - last_nl - 1
                scan_d = depth
                j = i + m_let_kw.end()
                assign_pos: int | None = None
                while j < n:
                    jc = body[j]
                    if jc == "«":
                        cl = body.find("»", j + 1)
                        j = cl + 1 if cl != -1 else n
                        continue
                    if jc in _OPEN_BRACKETS:
                        scan_d += 1
                    elif jc in _CLOSE_BRACKETS:
                        if scan_d <= depth:
                            break
                        scan_d -= 1
                    elif scan_d == depth:
                        if body[j : j + 2] in ("<|", "|>", "||"):
                            j += 2
                            continue
                        if body[j : j + 2] == ":=" or jc == "|":
                            assign_pos = j
                            break
                    j += 1
                if assign_pos is not None:
                    lhs_seg = body[i + m_let_kw.end() : assign_pos]
                    # Split lhs_seg ONLY at depth-0 `:` (not `:=` and not inside `(...)`)
                    lhs_head = lhs_seg
                    sd = 0
                    si = 0
                    sn = len(lhs_seg)
                    while si < sn:
                        sc = lhs_seg[si]
                        if sc == "«":
                            cl = lhs_seg.find("»", si + 1)
                            si = cl + 1 if cl != -1 else sn
                            continue
                        if sc in _OPEN_BRACKETS:
                            sd += 1
                        elif sc in _CLOSE_BRACKETS:
                            sd = max(0, sd - 1)
                        elif sd == 0 and sc == ":" and lhs_seg[si : si + 2] != ":=":
                            lhs_head = lhs_seg[:si]
                            break
                        si += 1
                    lhs_head_s = lhs_head.strip()
                    bnames: set[str] = set()
                    rhs_names: set[str] = set()
                    if lhs_head_s:
                        if _parse_tuple_or_anon_ctor(lhs_head_s) is not None:
                            bnames = _extract_binder_var_names(lhs_head_s)
                        else:
                            ftok = _read_one_lean_term_arg(lhs_head_s, 0)
                            if ftok is not None and lhs_head_s[ftok[1] :].strip():
                                fn_atom = _canonicalize_simple_atom(_unwrap_outer_parens(ftok[0]))
                                if _is_lean_simple_ident(fn_atom):
                                    if fn_atom != "_":
                                        bnames = {fn_atom}
                                    rhs_names = _extract_binder_var_names(lhs_head_s[ftok[1] :].strip())
                                else:
                                    bnames = _extract_binder_var_names(lhs_head_s)
                            else:
                                bnames = _extract_binder_var_names(lhs_head_s)
                    pending_binder.append(
                        {
                            "kind": "let",
                            "stage": "await_assign",
                            "depth": depth,
                            "names": bnames,
                            "rhs_names": rhs_names,
                            "seen_ret_colon": False,
                            "in_match": False,
                            "let_col": let_col,
                            "rhs_start": None,
                            "cur_frag_start": None,
                            "rhs_multiline": None,
                            "rhs_block_indent": None,
                            "rhs_scope_mark": len(scope_stack),
                        }
                    )
                out.append(m_let_kw.group(0))
                i += m_let_kw.end()
                continue

        # Simple identifier token outside `.` / binder LHS / named arg label
        if ch.isalpha() or ch == "_":
            end = i + 1
            while end < n and _is_lean_ident_prefix_char(body[end]):
                end += 1
            ident = body[i:end]
            prev_c = body[i - 1] if i > 0 else ""
            in_binder_lhs = False
            if pending_binder:
                pb = pending_binder[-1]
                if pb["kind"] in ("quant", "fun", "subtype"):
                    if pb["depth"] == depth and not pb["seen_colon"]:
                        in_binder_lhs = True
                    elif (
                        pb["depth"] + 1 == depth
                        and pb["kind"] in ("quant", "fun")
                        and not pb["seen_colon"]
                        and not pb["sub_seen_colon"]
                        and ident in pb["names"]
                    ):
                        in_binder_lhs = True
                elif pb["kind"] == "let" and pb["stage"] == "await_assign":
                    if pb["depth"] == depth and not pb["seen_ret_colon"]:
                        in_binder_lhs = True
                    elif pb["depth"] < depth and not pb["seen_ret_colon"] and ident in pb["rhs_names"]:
                        in_binder_lhs = True
            after_ws = body[end:].lstrip()
            is_named_label = after_ws.startswith(":=") and depth > 0
            if (
                ident in clean_map
                and prev_c != "."
                and not in_binder_lhs
                and not is_named_label
                and not _is_shadowed(ident)
            ):
                out.append(clean_map[ident])
            else:
                out.append(ident)
            i = end
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _split_depth0_comma_list(text: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    ang_depth = 0
    start = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "«":
            close = text.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif ch == "⟨":
            ang_depth += 1
        elif ch == "⟩":
            ang_depth = max(0, ang_depth - 1)
        elif depth == 0 and ang_depth == 0 and ch == ",":
            parts.append(text[start:i].strip())
            start = i + 1
        i += 1
    parts.append(text[start:].strip())
    return parts


def _parse_tuple_or_anon_ctor(text: str) -> list[str] | None:
    """
    Parse `⟨a, b, ...⟩` or `(a, b, ...)` (stripping outer redundant parens and `: T` type
    ascriptions) or `Prod.mk a b` / `PProd.mk a b` / `And.intro a b` into component expressions.
    """
    s = text.strip()
    if not s:
        return None
    for _ in range(8):
        # Unwrap outer `(...)` ONLY when it has no depth-1 `,` (which would indicate a tuple!)
        if s.startswith("(") and s.endswith(")") and _find_matching_bracket(s, 0) == len(s) - 1:
            inner = s[1:-1].strip()
            if len(_split_depth0_comma_list(inner)) == 1:
                s = inner
                continue
        # Strip trailing depth-0 `: T` ascription (not `:=`)
        depth = 0
        ang_depth = 0
        last_colon: int | None = None
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "«":
                close = s.find("»", i + 1)
                if close == -1:
                    break
                i = close + 1
                continue
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif ch == "⟨":
                ang_depth += 1
            elif ch == "⟩":
                ang_depth = max(0, ang_depth - 1)
            elif depth == 0 and ang_depth == 0 and ch == ":":
                if s[i : i + 2] == ":=":
                    i += 2
                    continue
                last_colon = i
            i += 1
        if last_colon is not None:
            s = s[:last_colon].strip()
            continue
        break

    if s.startswith("⟨") and s.endswith("⟩"):
        # Check matching angle bracket
        ang_d = 0
        wraps = True
        for idx, ch in enumerate(s):
            if ch == "⟨":
                ang_d += 1
            elif ch == "⟩":
                ang_d -= 1
                if ang_d == 0 and idx < len(s) - 1:
                    wraps = False
                    break
        if wraps and ang_d == 0:
            items = _split_depth0_comma_list(s[1:-1])
            if len(items) >= 2 and all(items):
                return items

    if s.startswith("(") and s.endswith(")") and _find_matching_bracket(s, 0) == len(s) - 1:
        items = _split_depth0_comma_list(s[1:-1])
        if len(items) >= 2 and all(items):
            return items

    mk_app = _split_prefix_binary_app(s, ("Prod.mk", "PProd.mk", "And.intro"))
    if mk_app is not None:
        return [mk_app[1], mk_app[2]]
    return None


def _collect_pattern_subst_map(
    lhs_pat: str, rhs_val: str, out: dict[str, str], _depth: int = 0
) -> None:
    if _depth > 6:
        return
    l_tup = _parse_tuple_or_anon_ctor(lhs_pat)
    r_tup = _parse_tuple_or_anon_ctor(rhs_val)
    if l_tup is not None and r_tup is not None and len(l_tup) == len(r_tup):
        for lp, rp in zip(l_tup, r_tup):
            _collect_pattern_subst_map(lp, rp, out, _depth + 1)
        return
    name = _canonicalize_simple_atom(_unwrap_outer_parens(lhs_pat))
    if _is_lean_simple_ident(name) and name != "_" and len(rhs_val) <= 256:
        out[name] = f"({rhs_val})"


def _build_pattern_match_let_lambda(
    params_prefix: str, rhs: str
) -> str | None:
    """Convert pattern-matching `let` RHS (`| p1 => r1 | ...`) into a `fun ... => match ... with ...` lambda."""
    arms = _split_pipe_match_arms(rhs)
    if not arms:
        return None
    arities = {len(_split_depth0_comma_list(p)) for p, _ in arms}
    if arities == {1}:
        idx = 0
        while re.search(rf"\b_m_arg{idx}\b", rhs):
            idx += 1
        arg_var = f"_m_arg{idx}"
        arms_str = " ".join(f"| {p} => {r}" for p, r in arms)
        return f"(fun {params_prefix}{arg_var} => match {arg_var} with {arms_str})"
    if len(arities) == 1:
        k = next(iter(arities))
        if 2 <= k <= 8:
            arg_vars: list[str] = []
            idx = 0
            while len(arg_vars) < k:
                cand = f"_m_arg{idx}"
                idx += 1
                if not re.search(rf"\b{cand}\b", rhs):
                    arg_vars.append(cand)
            tuple_scrut = "(" + ", ".join(arg_vars) + ")"
            arms_str = " ".join(f"| ({p}) => {r}" for p, r in arms)
            return f"(fun {params_prefix}{' '.join(arg_vars)} => match {tuple_scrut} with {arms_str})"
    return None


def _apply_let_substitution(kw: str, outer_lhs: str, rhs: str, body: str) -> str:
    """
    For zeta-reducible `let`/`letI`:
      - Simple identifier `ident [: T] := rhs`: scope-aware substitution of free `ident` with `(rhs)`.
      - Function definition `f <params> [: T] := rhs`: substitute `f` with `(fun <params> => rhs)`.
      - Pattern-matching `f [<params>] [: T] | p1 => r1 ...`: substitute `f` with `(fun ... => match ... with ...)`.
      - Tuple / anonymous constructor pattern `⟨a, b⟩ := ⟨v1, v2⟩` / `(a, b) := (v1, v2)`: destructure and substitute.
    """
    if kw not in ("let", "letI") or not rhs or not body:
        return body
    lhs_work = outer_lhs.strip()
    if ":" in lhs_work:
        depth = 0
        for idx, ch in enumerate(lhs_work):
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":" and lhs_work[idx : idx + 2] != ":=":
                lhs_work = lhs_work[:idx].strip()
                break

    # Tuple / anonymous constructor destructuring pattern
    subst_map: dict[str, str] = {}
    if _parse_tuple_or_anon_ctor(lhs_work) is not None:
        _collect_pattern_subst_map(lhs_work, rhs, subst_map)
        return _substitute_free_vars(body, subst_map) if subst_map else body

    is_pipe_match = rhs.lstrip().startswith("|")

    # Function `let f params... := rhs` (or `| ...`)
    first_tok = _read_one_lean_term_arg(lhs_work, 0)
    if first_tok is not None:
        fn_raw, pos_after = first_tok
        params_tail = lhs_work[pos_after:].strip()
        if params_tail:
            fn_name = _canonicalize_simple_atom(_unwrap_outer_parens(fn_raw))
            if _is_lean_simple_ident(fn_name) and fn_name != "_" and len(rhs) <= 256:
                if is_pipe_match:
                    lam_rhs = _build_pattern_match_let_lambda(f"{params_tail} ", rhs)
                    return _substitute_free_vars(body, {fn_name: lam_rhs}) if lam_rhs else body
                lam_rhs = f"(fun {params_tail} => {rhs})"
                return _substitute_free_vars(body, {fn_name: lam_rhs})
            return body

    lhs_name = _canonicalize_simple_atom(_unwrap_outer_parens(lhs_work))
    if not _is_lean_simple_ident(lhs_name) or lhs_name == "_" or len(rhs) > 256:
        return body
    if is_pipe_match:
        lam_rhs = _build_pattern_match_let_lambda("", rhs)
        return _substitute_free_vars(body, {lhs_name: lam_rhs}) if lam_rhs else body
    return _substitute_free_vars(body, {lhs_name: f"({rhs})"})


def _peel_leading_let_or_have(expr: str) -> str | None:
    """
    If `expr` starts with a leading `let` / `have` / `letI` / `haveI` binding (semicolon
    or newline-layout separated), strip one binding layer and return the body.
    """
    s = expr.strip()
    m_kw = _LET_HAVE_KW_RE.match(s)
    if not m_kw:
        return None
    kw = m_kw.group(0)
    depth = 0
    i = m_kw.end()
    n = len(s)
    outer_assign_idx: int | None = None
    outer_rhs_start: int | None = None
    outer_lhs = ""
    outer_in_match = False
    inner_let_stack: list[dict[str, Any]] = []
    depth0_newlines: list[tuple[int, bool, bool]] = []
    last_nl = -1

    while i < n:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            nl_off = s[i : close + 1].rfind("\n")
            if nl_off != -1:
                last_nl = i + nl_off
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue

        if depth == 0:
            if ch == "\n" and outer_rhs_start is not None:
                # Pop inner newline-terminated lets if complete before deciding outer newline status
                popped_inner = False
                scan_pos = i + 1
                nxt_line = ""
                while scan_pos < n:
                    le = s.find("\n", scan_pos)
                    if le == -1:
                        le = n
                    cand = s[scan_pos:le]
                    if cand.strip():
                        nxt_line = cand
                        break
                    scan_pos = le + 1
                if nxt_line:
                    nxt_indent = len(nxt_line) - len(nxt_line.lstrip(" \t"))
                    nxt_stripped = nxt_line.lstrip(" \t\r")
                    while inner_let_stack and inner_let_stack[-1]["state"] == "in_rhs":
                        top = inner_let_stack[-1]
                        if popped_inner:
                            if top["rhs_multiline"] is None:
                                top["rhs_multiline"] = True
                                top["rhs_block_indent"] = nxt_indent
                            top["cur_frag_start"] = i + 1
                            break
                        if top["rhs_multiline"] is None:
                            first_frag = s[top["rhs_start"] : i].strip()
                            incomplete = (
                                not first_frag
                                or any(first_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS)
                                or bool(_LINE_END_INCOMPLETE_KWS.search(first_frag))
                            )
                            if incomplete:
                                top["rhs_multiline"] = True
                                top["rhs_block_indent"] = nxt_indent
                                top["cur_frag_start"] = i + 1
                                break
                            top["rhs_multiline"] = False

                        is_cont = bool(_LINE_START_CONTINUATION_RE.match(nxt_stripped))
                        is_match_arm = bool(
                            top["in_match"]
                            and nxt_stripped.startswith("|")
                            and not nxt_stripped.startswith(("||", "|>"))
                        )
                        prev_frag = s[top["cur_frag_start"] : i].strip()
                        prev_complete = bool(
                            prev_frag
                            and not any(prev_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS)
                            and not _LINE_END_INCOMPLETE_KWS.search(prev_frag)
                        )
                        if not top["rhs_multiline"]:
                            if not prev_complete or is_cont or is_match_arm:
                                top["rhs_multiline"] = True
                                top["rhs_block_indent"] = nxt_indent
                                top["cur_frag_start"] = i + 1
                                break
                            inner_let_stack.pop()
                            popped_inner = True
                            continue

                        rbi = top["rhs_block_indent"]
                        should_pop = False
                        if prev_complete and not is_cont and not is_match_arm and rbi is not None:
                            if top["in_match"]:
                                should_pop = nxt_indent <= rbi
                            else:
                                should_pop = nxt_indent < rbi or (
                                    nxt_indent <= rbi and nxt_indent <= top["let_col"]
                                )
                        if should_pop:
                            inner_let_stack.pop()
                            popped_inner = True
                            continue
                        top["cur_frag_start"] = i + 1
                        break
                awaiting = bool(inner_let_stack) or popped_inner
                depth0_newlines.append((i, awaiting, outer_in_match))
                last_nl = i
                i += 1
                continue

            if ch == "\n":
                last_nl = i
                i += 1
                continue

            if outer_assign_idx is None:
                if s[i : i + 2] in ("<|", "|>", "||"):
                    i += 2
                    continue
                if s[i : i + 2] == ":=":
                    outer_assign_idx = i
                    outer_rhs_start = i + 2
                    outer_lhs = s[m_kw.end() : i].strip()
                    i += 2
                    continue
                if ch == "|":
                    outer_assign_idx = i
                    outer_rhs_start = i
                    outer_lhs = s[m_kw.end() : i].strip()
                    outer_in_match = True
                    i += 1
                    continue
            else:
                left_ok = i == 0 or (
                    not _is_lean_ident_prefix_char(s[i - 1]) and s[i - 1] != "."
                )
                if left_ok and _LET_HAVE_KW_RE.match(s[i:]):
                    let_col = i - last_nl - 1
                    inner_let_stack.append(
                        {
                            "state": "await_assign",
                            "in_match": False,
                            "let_col": let_col,
                            "rhs_start": None,
                            "cur_frag_start": None,
                            "rhs_multiline": None,
                            "rhs_block_indent": None,
                        }
                    )
                elif left_ok and (ch == "λ" or _MATCH_OR_FUN_KW_RE.match(s[i:])):
                    if inner_let_stack:
                        inner_let_stack[-1]["in_match"] = True
                    else:
                        outer_in_match = True
                elif s[i : i + 2] in ("<|", "|>", "||"):
                    i += 2
                    continue
                elif s[i : i + 2] == ":=":
                    if inner_let_stack and inner_let_stack[-1]["state"] == "await_assign":
                        inner_let_stack[-1]["state"] = "in_rhs"
                        inner_let_stack[-1]["rhs_start"] = i + 2
                        inner_let_stack[-1]["cur_frag_start"] = i + 2
                    i += 2
                    continue
                elif ch == "|":
                    if inner_let_stack and inner_let_stack[-1]["state"] == "await_assign":
                        inner_let_stack[-1]["state"] = "in_rhs"
                        inner_let_stack[-1]["in_match"] = True
                        inner_let_stack[-1]["rhs_start"] = i
                        inner_let_stack[-1]["cur_frag_start"] = i
                elif ch == ";":
                    if inner_let_stack:
                        if inner_let_stack[-1]["state"] == "in_rhs":
                            inner_let_stack.pop()
                    else:
                        rhs = s[outer_rhs_start:i].strip() if outer_rhs_start is not None else ""
                        body = s[i + 1 :].strip()
                        return _apply_let_substitution(kw, outer_lhs, rhs, body)
        elif ch == "\n":
            last_nl = i
        i += 1

    if outer_rhs_start is None or not depth0_newlines:
        return None

    first_nl = depth0_newlines[0][0]
    first_rhs_frag = s[outer_rhs_start:first_nl].strip()

    if not first_rhs_frag or any(
        first_rhs_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS
    ) or _LINE_END_INCOMPLETE_KWS.search(first_rhs_frag):
        # Multi-line indented RHS block: body starts at first depth-0 line leaving block
        rhs_block_indent: int | None = None
        for idx_nl, (nl_pos, awaiting, in_match_at_nl) in enumerate(depth0_newlines):
            # Look ahead to next non-empty line
            scan_pos = nl_pos + 1
            nxt_line = ""
            while scan_pos < n:
                le = s.find("\n", scan_pos)
                if le == -1:
                    le = n
                cand = s[scan_pos:le]
                if cand.strip():
                    nxt_line = cand
                    break
                scan_pos = le + 1
            if not nxt_line.strip():
                continue
            indent = len(nxt_line) - len(nxt_line.lstrip(" \t"))
            nxt_stripped = nxt_line.lstrip(" \t\r")
            if rhs_block_indent is None:
                rhs_block_indent = indent
                continue
            if awaiting:
                continue
            if _LINE_START_CONTINUATION_RE.match(nxt_stripped):
                continue
            if in_match_at_nl and nxt_stripped.startswith("|") and not nxt_stripped.startswith(("||", "|>")):
                continue
            prev_start = depth0_newlines[idx_nl - 1][0] + 1 if idx_nl > 0 else outer_rhs_start
            prev_frag = s[prev_start:nl_pos].strip()
            prev_complete = bool(
                prev_frag
                and not any(prev_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS)
                and not _LINE_END_INCOMPLETE_KWS.search(prev_frag)
            )
            if indent < rhs_block_indent or (indent == rhs_block_indent and prev_complete):
                rhs = s[outer_rhs_start:nl_pos].strip()
                body = s[nl_pos + 1 :].strip()
                if rhs and body:
                    return _apply_let_substitution(kw, outer_lhs, rhs, body)
        return None

    # Same-line RHS fragment: body starts at the first complete depth-0 newline boundary
    for idx_nl, (nl_pos, awaiting, in_match_at_nl) in enumerate(depth0_newlines):
        if awaiting:
            continue
        prev_start = depth0_newlines[idx_nl - 1][0] + 1 if idx_nl > 0 else outer_rhs_start
        prev_frag = s[prev_start:nl_pos].strip()
        if not prev_frag:
            continue
        if any(prev_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS) or _LINE_END_INCOMPLETE_KWS.search(prev_frag):
            continue
        scan_pos = nl_pos + 1
        nxt_stripped = ""
        while scan_pos < n:
            le = s.find("\n", scan_pos)
            if le == -1:
                le = n
            cand = s[scan_pos:le].lstrip(" \t\r")
            if cand:
                nxt_stripped = cand
                break
            scan_pos = le + 1
        if not nxt_stripped:
            continue
        if _LINE_START_CONTINUATION_RE.match(nxt_stripped):
            continue
        if in_match_at_nl and nxt_stripped.startswith("|") and not nxt_stripped.startswith(("||", "|>")):
            continue
        rhs = s[outer_rhs_start:nl_pos].strip()
        body = s[nl_pos + 1 :].strip()
        if rhs and body:
            return _apply_let_substitution(kw, outer_lhs, rhs, body)
    return None


def _unwrap_id_app(expr: str) -> str | None:
    """If `expr` is `id <arg>` / `_root_.id <arg>` / `id (α := ...) <arg>` / `@id _ <arg>`, return inner expr."""
    s = expr.strip()
    if not s:
        return None
    has_at = s.startswith("@")
    work = s[1:].strip() if has_at else s
    work = _ROOT_PREFIX_RE.sub("", work).strip()
    m_id = re.match(r"^(?:«id»|id(?![A-Za-z0-9_'.]))", work)
    if not m_id:
        return None
    rest = work[m_id.end() :]
    if not rest or not rest[0].isspace():
        return None
    args = _collect_head_app_args(rest)
    if not args:
        return None
    pos_args: list[str] = []
    for raw in args:
        if raw.startswith(("{", "[", "\u2983")):
            continue
        parsed = _parse_named_arg(raw)
        if parsed is not None and parsed[0] in {"α", "β"}:
            continue
        pos_args.append(_unwrap_named_arg(raw))
    if has_at:
        if len(pos_args) < 2:
            return None
        pos_args = pos_args[1:]
    if not pos_args:
        return None
    if len(pos_args) == 1:
        return pos_args[0]
    return f"({pos_args[0]}) " + " ".join(pos_args[1:])


def _split_top_level_lambda(expr: str) -> tuple[str, str] | None:
    """If `expr` is `fun <binders> =>|↦ <body>` or `λ <binders> =>|↦ <body>`, return `(binders, body)`."""
    s = _unwrap_outer_parens(expr)
    m_fun = re.match(r"^(?:λ|fun(?![A-Za-z0-9_']))", s)
    if not m_fun:
        return None
    depth = 0
    idx = m_fun.end()
    n = len(s)
    while idx < n:
        ch = s[idx]
        if ch == "«":
            close = s.find("»", idx + 1)
            if close == -1:
                break
            idx = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            if s[idx : idx + 2] == "=>":
                return (s[m_fun.end() : idx].strip(), s[idx + 2 :].strip())
            if ch == "↦":
                return (s[m_fun.end() : idx].strip(), s[idx + 1 :].strip())
        idx += 1
    return None


def _split_binder_pat_items(pat_str: str) -> list[str] | None:
    """Split space-separated binder patterns (`_ _`, `x y`, `(a, b) c`, `⟨a, b⟩`) at depth 0."""
    s = pat_str.strip()
    if not s:
        return None
    items: list[str] = []
    i = 0
    n = len(s)
    while i < n:
        while i < n and s[i].isspace():
            i += 1
        if i >= n:
            break
        start = i
        d = 0
        ad = 0
        while i < n:
            ch = s[i]
            if ch == "«":
                cl = s.find("»", i + 1)
                if cl == -1:
                    return None
                i = cl + 1
                continue
            if ch in _OPEN_BRACKETS:
                d += 1
            elif ch in _CLOSE_BRACKETS:
                d = max(0, d - 1)
            elif ch == "⟨":
                ad += 1
            elif ch == "⟩":
                ad = max(0, ad - 1)
            elif d == 0 and ad == 0 and ch.isspace():
                break
            i += 1
        tok = s[start:i].strip()
        if not tok:
            return None
        items.append(tok)
    return items or None


def _beta_reduce_lambda_app(fn_expr: str, app_args: list[str]) -> str | None:
    """
    Beta-reduce `(fun <binders> =>|↦ <body>) <arg1> [rest...]` for explicit `_`, simple ident,
    multi-var `(x y : T)`, or tuple/anonymous-constructor binders.
    """
    lam = _split_top_level_lambda(fn_expr)
    if lam is None or not app_args:
        return None
    span, body = lam
    if not span or not body:
        return None

    # Parse individual binder items in `span`
    depth = 0
    colon_idx: int | None = None
    i = 0
    n = len(span)
    while i < n:
        ch = span[i]
        if ch == "«":
            close = span.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and span[i : i + 2] != ":=":
            colon_idx = i
            break
        i += 1

    binder_items: list[tuple[bool, str, str]] = []  # (is_explicit, raw_text, pat_text)
    if colon_idx is not None:
        lhs_part = span[:colon_idx].strip()
        type_part = span[colon_idx:]
        raw_items = _split_binder_pat_items(lhs_part)
        if not raw_items:
            return None
        for idx_r, tok in enumerate(raw_items):
            raw_txt = f"({tok} {type_part})" if idx_r > 0 or len(raw_items) > 1 else span
            binder_items.append((True, raw_txt, tok))
    else:
        pos = 0
        while pos < len(span):
            while pos < len(span) and span[pos].isspace():
                pos += 1
            if pos >= len(span):
                break
            res = _read_one_lean_term_arg(span, pos)
            if res is None:
                return None
            tok, pos = res
            if tok.startswith(("{", "[", "\u2983")):
                binder_items.append((False, tok, tok))
            elif tok.startswith("(") and tok.endswith(")"):
                # Could be `(x : T)` / `(x y : T)` binder OR `(a, b)` tuple pattern!
                inner = tok[1:-1].strip()
                in_d = 0
                has_c = False
                for k_i, k_c in enumerate(inner):
                    if k_c in _OPEN_BRACKETS:
                        in_d += 1
                    elif k_c in _CLOSE_BRACKETS:
                        in_d = max(0, in_d - 1)
                    elif in_d == 0 and k_c == ":" and inner[k_i : k_i + 2] != ":=":
                        pat_names = inner[:k_i].strip()
                        type_part = inner[k_i:]
                        sub_items = _split_binder_pat_items(pat_names)
                        if not sub_items:
                            return None
                        for p_item in sub_items:
                            binder_items.append((True, f"({p_item} {type_part})", p_item))
                        has_c = True
                        break
                if not has_c:
                    binder_items.append((True, tok, tok))
            else:
                binder_items.append((True, tok, tok))

    # Consume explicit binders + leading/interleaved implicit binders `{...}` / `[...]` (unless `@`)
    explicit_indices = [idx for idx, (is_exp, _, _) in enumerate(binder_items) if is_exp]
    if not explicit_indices:
        return None

    consume_count = min(len(explicit_indices), len(app_args))
    last_consumed_idx = explicit_indices[consume_count - 1]
    rem_binders = [raw for _, raw, _ in binder_items[last_consumed_idx + 1 :]]
    rem_names = _extract_binder_var_names(" ".join(rem_binders)) if rem_binders else set()

    smap: dict[str, str] = {}
    for b_pos in range(consume_count):
        _, _, pat = binder_items[explicit_indices[b_pos]]
        arg_i = app_args[b_pos]
        if len(arg_i) > 256:
            return None
        pat_clean = pat.strip()
        if pat_clean == "_":
            continue
        if _parse_tuple_or_anon_ctor(pat_clean) is not None:
            pat_map: dict[str, str] = {}
            _collect_pattern_subst_map(pat_clean, arg_i, pat_map)
            if not pat_map:
                return None
            if rem_names and any(
                re.search(rf"\b{re.escape(rn)}\b", pv) for pv in pat_map.values() for rn in rem_names
            ):
                return None
            smap.update(pat_map)
        else:
            ident = _canonicalize_simple_atom(_unwrap_outer_parens(pat_clean))
            if not _is_lean_simple_ident(ident):
                return None
            if rem_names and any(re.search(rf"\b{re.escape(rn)}\b", arg_i) for rn in rem_names):
                return None
            smap[ident] = f"({arg_i})"

    new_body = _substitute_free_vars(body, smap) if smap else body
    rest_args = app_args[consume_count:]
    if rem_binders:
        lam_str = f"(fun {' '.join(rem_binders)} => {new_body})"
        return f"{lam_str} {' '.join(rest_args)}".strip()
    if rest_args:
        return f"({new_body}) {' '.join(rest_args)}"
    return new_body


def _desugar_top_level_app(s: str) -> str | None:
    """
    Simplify top-level Lean 4 combinator forms at depth 0:
      - `show <T> from <body>` -> `<body>`
      - `f $ a` / `f <| a` -> `f (a)` and `a |> f` -> `f (a)`
      - `id <arg>` -> `<arg>`
      - `(f ∘ g) <arg> [rest]` -> `f (g (<arg>)) [rest]`
      - `(fun <binders> => <body>) <arg> [rest]` -> beta-reduced body
    """
    if not s:
        return None
    show_body = _strip_show_prefix(s)
    if show_body is not None:
        return show_body

    # 1. Top-level `$`, `<|`, `|>` (when `s` does not start with an open-right binder/kw)
    if not _starts_quantifier_or_binder_at(s, 0):
        depth = 0
        i = 0
        n = len(s)
        first_dollar: int | None = None
        first_lpipe: int | None = None
        last_rpipe: int | None = None
        while i < n:
            ch = s[i]
            if ch == "«":
                close = s.find("»", i + 1)
                if close == -1:
                    break
                i = close + 1
                continue
            if ch in _OPEN_BRACKETS:
                depth += 1
                i += 1
                continue
            if ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
                i += 1
                continue
            if depth == 0:
                if ch == "$":
                    if first_dollar is None:
                        first_dollar = i
                    break
                if s[i : i + 2] == "<|":
                    if first_lpipe is None:
                        first_lpipe = i
                elif s[i : i + 2] == "|>":
                    last_rpipe = i
                elif _starts_quantifier_or_binder_at(s, i):
                    break
            i += 1

        if first_dollar is not None:
            fn = s[:first_dollar].strip()
            arg = s[first_dollar + 1 :].strip()
            if fn and arg:
                fn_wrap = f"({fn})" if (
                    _starts_quantifier_or_binder_at(fn, 0)
                    or len(_split_depth0_connective(fn, ("∘",))) > 1
                ) else fn
                return f"{fn_wrap} ({arg})"
        elif first_lpipe is not None or last_rpipe is not None:
            # `<|` is prec 10 right-assoc; `|>` is prec 10 left-assoc
            if first_lpipe is not None and (last_rpipe is None or first_lpipe < last_rpipe):
                fn = s[:first_lpipe].strip()
                arg = s[first_lpipe + 2 :].strip()
                if fn and arg:
                    fn_wrap = f"({fn})" if (
                        _starts_quantifier_or_binder_at(fn, 0)
                        or len(_split_depth0_connective(fn, ("∘",))) > 1
                    ) else fn
                    return f"{fn_wrap} ({arg})"
            elif last_rpipe is not None:
                arg = s[:last_rpipe].strip()
                fn = s[last_rpipe + 2 :].strip()
                if fn and arg:
                    fn_wrap = f"({fn})" if (
                        _starts_quantifier_or_binder_at(fn, 0)
                        or len(_split_depth0_connective(fn, ("∘",))) > 1
                    ) else fn
                    return f"{fn_wrap} ({arg})"

    # 2. Prefix `id`
    id_inner = _unwrap_id_app(s)
    if id_inner is not None:
        return id_inner

    # 2b. Prefix `Function.comp` / `_root_.Function.comp` / `@Function.comp`
    s_no_at = s[1:].strip() if s.startswith("@") else s
    s_fc = _ROOT_PREFIX_RE.sub("", s_no_at).strip()
    m_fc = re.match(
        r"^(?:«Function»|Function)\s*\.\s*(?:«comp»|comp(?![A-Za-z0-9_'.]))",
        s_fc,
    )
    if m_fc and len(s_fc) > m_fc.end() and s_fc[m_fc.end()].isspace():
        raw_args = _collect_head_app_args(s_fc[m_fc.end() :])
        if raw_args:
            f_fn: str | None = None
            g_fn: str | None = None
            arg0: str | None = None
            rest: list[str] = []
            if s.startswith("@"):
                if len(raw_args) >= 6:
                    f_fn = _unwrap_named_arg(raw_args[3])
                    g_fn = _unwrap_named_arg(raw_args[4])
                    arg0 = _unwrap_named_arg(raw_args[5])
                    rest = raw_args[6:]
            else:
                named_fc: dict[str, str] = {}
                pos_fc: list[str] = []
                for raw in raw_args:
                    if raw.startswith(("{", "[", "\u2983")):
                        continue
                    parsed = _parse_named_arg(raw)
                    if parsed is not None:
                        k, v = parsed
                        if k in {"α", "β", "δ", "γ"}:
                            continue
                        named_fc[k] = v
                    else:
                        pos_fc.append(raw)
                f_fn = named_fc.pop("f", None)
                g_fn = named_fc.pop("g", None)
                if not named_fc:
                    it = iter(pos_fc)
                    if f_fn is None:
                        f_fn = next(it, None)
                    if g_fn is None:
                        g_fn = next(it, None)
                    arg0 = next(it, None)
                    rest = list(it)
            if f_fn and g_fn and arg0:
                f_w = (
                    f"({f_fn})"
                    if (_starts_quantifier_or_binder_at(f_fn, 0) or any(c.isspace() for c in f_fn))
                    else f_fn
                )
                g_w = (
                    f"({g_fn})"
                    if (
                        _starts_quantifier_or_binder_at(g_fn, 0)
                        or len(_split_depth0_connective(g_fn, ("∘",))) > 1
                        or any(c.isspace() for c in g_fn)
                    )
                    else g_fn
                )
                applied = f"{f_w} ({g_w} ({arg0}))"
                return f"({applied}) {' '.join(rest)}" if rest else applied

    # 2c. Prefix `Function.const` / `_root_.Function.const` / `@Function.const`
    m_fk = re.match(
        r"^(?:«Function»|Function)\s*\.\s*(?:«const»|const(?![A-Za-z0-9_'.]))",
        s_fc,
    )
    if m_fk and len(s_fc) > m_fk.end() and s_fc[m_fk.end()].isspace():
        raw_args = _collect_head_app_args(s_fc[m_fk.end() :])
        if raw_args:
            val_arg: str | None = None
            disc_arg: str | None = None
            rest_fk: list[str] = []
            if s.startswith("@"):
                if len(raw_args) >= 4:
                    val_arg = _unwrap_named_arg(raw_args[2])
                    disc_arg = _unwrap_named_arg(raw_args[3])
                    rest_fk = raw_args[4:]
            else:
                named_fk: dict[str, str] = {}
                pos_fk: list[str] = []
                for raw in raw_args:
                    if raw.startswith(("{", "[", "\u2983")):
                        continue
                    parsed = _parse_named_arg(raw)
                    if parsed is not None:
                        k, v = parsed
                        if k == "α":
                            continue
                        named_fk[k] = v
                    else:
                        pos_fk.append(raw)
                b_ty = named_fk.pop("β", None)
                a_val = named_fk.pop("a", None)
                if not named_fk:
                    it = iter(pos_fk)
                    if b_ty is None:
                        b_ty = next(it, None)
                    if a_val is None:
                        a_val = next(it, None)
                    disc_arg = next(it, None)
                    rest_fk = list(it)
                    if b_ty is not None and a_val is not None and disc_arg is not None:
                        val_arg = a_val
            if val_arg is not None and disc_arg is not None:
                return f"({val_arg}) {' '.join(rest_fk)}" if rest_fk else val_arg

    # 2d. Prefix `Prod.fst`/`Prod.snd`/`PProd.fst`/`PProd.snd`/`And.left`/`And.right` on tuple/ctor
    m_proj = re.match(
        r"^(?:(?:«(Prod|PProd)»|(Prod|PProd))\s*\.\s*(?:«(fst|snd)»|(fst|snd))|(?:«And»|And)\s*\.\s*(?:«(left|right)»|(left|right)))(?![A-Za-z0-9_'.])",
        s_fc,
    )
    if m_proj and len(s_fc) > m_proj.end() and s_fc[m_proj.end()].isspace():
        proj_sel = 0 if (m_proj.group(3) or m_proj.group(4) or m_proj.group(5) or m_proj.group(6)) in ("fst", "left") else 1
        raw_args = _collect_head_app_args(s_fc[m_proj.end() :])
        if raw_args:
            pair_expr: str | None = None
            rest_pr: list[str] = []
            if s.startswith("@"):
                if len(raw_args) >= 3:
                    pair_expr = _unwrap_named_arg(raw_args[2])
                    rest_pr = raw_args[3:]
            else:
                pos_pr: list[str] = []
                for raw in raw_args:
                    if raw.startswith(("{", "[", "\u2983")):
                        continue
                    parsed = _parse_named_arg(raw)
                    if parsed is not None:
                        k, v = parsed
                        if k in {"α", "β", "a", "b"}:
                            continue
                        pos_pr.append(v)
                    else:
                        pos_pr.append(raw)
                if pos_pr:
                    pair_expr = pos_pr[0]
                    rest_pr = pos_pr[1:]
            if pair_expr is not None:
                pair_norm = _normalize_ret_prop(pair_expr, allow_type_ascriptions=True)
                items = _parse_tuple_or_anon_ctor(pair_norm)
                if items is not None:
                    elem = (
                        items[0]
                        if proj_sel == 0
                        else (items[1] if len(items) == 2 else f"⟨{', '.join(items[1:])}⟩")
                    )
                    return f"({elem}) {' '.join(rest_pr)}" if rest_pr else elem

    # 2e. Dot-projection `(⟨a, b⟩ : PProd ...).1`/`.2`/`.fst`/`.snd`/`.left`/`.right`
    proj_res = _read_one_lean_term_arg(s, 0)
    if proj_res is not None:
        atom, pos_after_atom = proj_res
        tail_pr = s[pos_after_atom:].strip()
        if not tail_pr or (pos_after_atom < len(s) and s[pos_after_atom].isspace()):
            for suffix, proj_sel in (
                (".1", 0),
                (".fst", 0),
                (".left", 0),
                (".2", 1),
                (".snd", 1),
                (".right", 1),
            ):
                if atom.endswith(suffix) and len(atom) > len(suffix):
                    recv = atom[: -len(suffix)].strip()
                    if recv and not recv.endswith("."):
                        recv_norm = _normalize_ret_prop(recv, allow_type_ascriptions=True)
                        items = _parse_tuple_or_anon_ctor(recv_norm)
                        if items is not None:
                            elem = (
                                items[0]
                                if proj_sel == 0
                                else (items[1] if len(items) == 2 else f"⟨{', '.join(items[1:])}⟩")
                            )
                            return f"({elem}) {tail_pr}" if tail_pr else elem
                    break

    # 3. Parenthesized head application: `(head) arg1 [rest...]`
    if s.startswith("("):
        head_res = _read_one_lean_term_arg(s, 0)
        if head_res is not None:
            head_raw, pos_after_head = head_res
            tail = s[pos_after_head:].strip()
            if tail and pos_after_head < len(s) and s[pos_after_head].isspace():
                tail_args = _collect_head_app_args(tail)
                if tail_args:
                    head_norm = _normalize_ret_prop(head_raw, allow_type_ascriptions=True)
                    comp_parts = _split_depth0_connective(head_norm, ("∘",))
                    if len(comp_parts) > 1:
                        f_fn = comp_parts[0].strip()
                        g_fn = " ∘ ".join(comp_parts[1:]).strip()
                        if f_fn and g_fn:
                            arg0 = tail_args[0]
                            rest = " ".join(tail_args[1:])
                            f_w = f"({f_fn})" if _starts_quantifier_or_binder_at(f_fn, 0) else f_fn
                            g_w = f"({g_fn})" if (
                                _starts_quantifier_or_binder_at(g_fn, 0)
                                or len(_split_depth0_connective(g_fn, ("∘",))) > 1
                            ) else g_fn
                            applied = f"{f_w} ({g_w} ({arg0}))"
                            return f"({applied}) {rest}" if rest else applied
                    if _has_depth0_center_dot(head_norm):
                        cdot_vars: list[str] = []
                        cdot_out: list[str] = []
                        cd_depth = 0
                        ci = 0
                        cn = len(head_norm)
                        while ci < cn:
                            cch = head_norm[ci]
                            if cch == "«":
                                cl = head_norm.find("»", ci + 1)
                                end_g = cl + 1 if cl != -1 else cn
                                cdot_out.append(head_norm[ci:end_g])
                                ci = end_g
                                continue
                            if cch in _OPEN_BRACKETS:
                                cd_depth += 1
                                cdot_out.append(cch)
                            elif cch in _CLOSE_BRACKETS:
                                cd_depth = max(0, cd_depth - 1)
                                cdot_out.append(cch)
                            elif cd_depth == 0 and cch == "\u00b7":
                                vname = f"_cd{len(cdot_vars)}"
                                while re.search(rf"\b{vname}\b", head_norm):
                                    vname = f"_{vname}"
                                cdot_vars.append(vname)
                                cdot_out.append(vname)
                            else:
                                cdot_out.append(cch)
                            ci += 1
                        if cdot_vars:
                            lam_cdot = f"fun {' '.join(cdot_vars)} => {''.join(cdot_out)}"
                            beta_cdot = _beta_reduce_lambda_app(lam_cdot, tail_args)
                            if beta_cdot is not None:
                                return beta_cdot
                    beta = _beta_reduce_lambda_app(head_norm, tail_args)
                    if beta is not None:
                        return beta
                    # Unwrap bare parenthesized atomic/prefix head (`(id)`, `(Exists)`, `(ite)`, `(Function.comp Not id)`, etc.)
                    if head_norm and not _starts_quantifier_or_binder_at(head_norm, 0):
                        head_core = head_norm[1:].strip() if head_norm.startswith("@") else head_norm
                        head_toks: list[str] = []
                        hpos = 0
                        hn = len(head_core)
                        pure_prefix = True
                        while hpos < hn:
                            while hpos < hn and head_core[hpos].isspace():
                                hpos += 1
                            if hpos >= hn:
                                break
                            htok = _read_one_lean_term_arg(head_core, hpos)
                            if htok is None:
                                pure_prefix = False
                                break
                            head_toks.append(htok[0])
                            hpos = htok[1]
                            if hpos < hn and not head_core[hpos].isspace():
                                pure_prefix = False
                                break
                        if pure_prefix and head_toks and not head_toks[0].startswith("!"):
                            first_atom = _canonicalize_simple_atom(
                                _ROOT_PREFIX_RE.sub("", head_toks[0]).strip()
                            )
                            if first_atom not in _LEAN_RESERVED_KWS:
                                return f"{head_norm} {tail}"
                    if head_norm != head_raw and _starts_quantifier_or_binder_at(head_norm, 0):
                        cand = f"({head_norm}) {tail}"
                        if cand != s:
                            return cand
    return None


def _normalize_ret_prop(ret_type: str, *, allow_type_ascriptions: bool = False) -> str:
    """
    Repeatedly unwrap balanced outer `(...)`, strip trailing depth-0 `: Prop` / `: Sort 0`
    type ascriptions (or `: Type*` / `: Sort*` when `allow_type_ascriptions=True`), peel leading
    `let`/`have`/`letI`/`haveI` bindings, and desugar `show`/`$`/`|>`/`<|`/`id`/`∘`/beta-redexes,
    then canonicalize simple atoms.
    """
    s = _unwrap_outer_parens(ret_type)
    steps = 0
    while s and steps < 32:
        steps += 1
        last_colon: int | None = None
        depth = 0
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "«":
                close = s.find("»", i + 1)
                if close == -1:
                    break
                i = close + 1
                continue
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":":
                if s[i : i + 2] == ":=":
                    i += 2
                    continue
                last_colon = i
            i += 1
        if last_colon is not None:
            rhs = s[last_colon + 1 :]
            if _is_prop_ascription_rhs(rhs, allow_type_ascriptions=allow_type_ascriptions):
                s = _unwrap_outer_parens(s[:last_colon])
                continue
        peeled = _peel_leading_let_or_have(s)
        if peeled is not None:
            s = _unwrap_outer_parens(peeled)
            continue
        desugared = _desugar_top_level_app(s)
        if desugared is not None:
            cand = _unwrap_outer_parens(desugared)
            if cand != s:
                s = cand
                continue
        break
    return _canonicalize_simple_atom(s)


def _starts_quantifier_or_binder_at(expr: str, idx: int) -> bool:
    """Return True if `expr[idx:]` begins an open-right Lean binder/construct (`∀`, `forall`, `∃`, `fun`, `λ`, `let`, `have`, `letI`, `haveI`, `if`, `match`, `show`, `<|`, `$`)."""
    if expr[idx : idx + 2] == "<|" or expr[idx] == "$":
        return True
    ch = expr[idx]
    if ch in ("∀", "∃", "λ"):
        return idx == 0 or (
            not _is_lean_ident_prefix_char(expr[idx - 1]) and expr[idx - 1] != "."
        )
    if idx > 0 and (
        _is_lean_ident_prefix_char(expr[idx - 1]) or expr[idx - 1] == "."
    ):
        return False
    return bool(_QUANTIFIER_KW_RE.match(expr[idx:]))


def _split_depth0_connective(expr: str, ops: tuple[str, ...]) -> list[str]:
    """
    Split `expr` on any operator in `ops` at bracket depth 0 outside `«...»`,
    stopping before any depth-0 open-right quantifier/binder/`if`/`match`/`<|`/`$`.
    """
    parts: list[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(expr)
    sorted_ops = tuple(sorted(ops, key=len, reverse=True))
    while i < n:
        ch = expr[i]
        if ch == "«":
            close = expr.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if _starts_quantifier_or_binder_at(expr, i):
                break
            matched_op: str | None = None
            for op in sorted_ops:
                if expr.startswith(op, i):
                    matched_op = op
                    break
            if matched_op is not None:
                parts.append(expr[start:i].strip())
                i += len(matched_op)
                start = i
                continue
        i += 1
    parts.append(expr[start:].strip())
    return parts


def _split_depth0_eq_or_ne(expr: str) -> tuple[str, str, str] | None:
    """
    Split top-level `lhs = rhs`, `lhs ≠ rhs`, `lhs ≍ rhs`, `Eq lhs rhs`, `Ne lhs rhs`,
    or `HEq lhs rhs`, returning `(op, lhs, rhs)` where `op` is `'='`, `'≠'`, or `'≍'`.
    """
    prefix_app = _split_prefix_binary_app(expr, ("Eq", "Ne", "HEq"))
    if prefix_app is not None:
        head, arg1, arg2 = prefix_app
        op_map = {"Eq": "=", "Ne": "≠", "HEq": "≍"}
        return (op_map[head], arg1, arg2)

    hits: list[tuple[int, int, str]] = []
    depth = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch == "«":
            close = expr.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if _starts_quantifier_or_binder_at(expr, i):
                break
            if ch == "≠":
                hits.append((i, 1, "≠"))
            elif ch == "≍":
                hits.append((i, 1, "≍"))
            elif ch == "=":
                prev_c = expr[i - 1] if i > 0 else ""
                next_c = expr[i + 1] if i + 1 < n else ""
                if prev_c not in ":<>!=" and next_c not in ">=":
                    hits.append((i, 1, "="))
        i += 1
    if len(hits) != 1:
        return None
    idx, op_len, op = hits[0]
    lhs = expr[:idx].strip()
    rhs = expr[idx + op_len :].strip()
    if not lhs or not rhs:
        return None
    return (op, lhs, rhs)


def _split_depth0_order(expr: str) -> tuple[str, str, str] | None:
    """
    Split top-level `<`, `≤`, `<=`, `>`, `≥`, `>=`, or `LT.lt` / `LE.le` / `GT.gt` / `GE.ge`,
    returning `(op, lhs, rhs)` where `op` is normalized to `<`, `≤`, `>`, `≥`.
    """
    prefix_app = _split_prefix_binary_app(expr, ("LT.lt", "LE.le", "GT.gt", "GE.ge"))
    if prefix_app is not None:
        head, arg1, arg2 = prefix_app
        op_map = {"LT.lt": "<", "LE.le": "≤", "GT.gt": ">", "GE.ge": "≥"}
        return (op_map[head], arg1, arg2)

    hits: list[tuple[int, int, str]] = []
    depth = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch == "«":
            close = expr.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if _starts_quantifier_or_binder_at(expr, i):
                break
            if expr[i : i + 3] == "<->":
                i += 3
                continue
            if expr[i : i + 2] in ("->", "=>", "|>", "<|", "<<", ">>"):
                i += 2
                continue
            if expr[i : i + 2] == "<=":
                hits.append((i, 2, "≤"))
                i += 2
                continue
            if expr[i : i + 2] == ">=":
                hits.append((i, 2, "≥"))
                i += 2
                continue
            if ch in ("<", "≤", ">", "≥"):
                hits.append((i, 1, ch))
        i += 1
    if len(hits) != 1:
        return None
    idx, op_len, op = hits[0]
    lhs = expr[:idx].strip()
    rhs = expr[idx + op_len :].strip()
    if not lhs or not rhs:
        return None
    return (op, lhs, rhs)


def _extract_dite_branch_body(fn_expr: str) -> str | None:
    """Extract body expression from a `dite` branch (`fun ... =>|↦ body`)."""
    norm = _normalize_ret_prop(fn_expr, allow_type_ascriptions=True)
    lam = _split_top_level_lambda(norm)
    if lam is not None:
        return lam[1] or None
    return None


def _split_top_level_ite(expr: str) -> tuple[str, str, str] | None:
    """
    Parse top-level `if [<ident> :] <cond> then <t> else <e>`, `ite ...`, `dite ...`,
    or `cond ...` / `Bool.cond ...` (with optional `@`, `_root_.`, `{...}`/`[...]`/named args),
    returning `(cond, t_branch, e_branch)`.
    """
    s = expr.strip()
    s_no_at = s[1:].strip() if s.startswith("@") else s
    s_core = _ROOT_PREFIX_RE.sub("", s_no_at).strip()
    m_ite = re.match(
        r"^(?:(?:«Bool»|Bool)\s*\.\s*(?:«cond»|cond(?![A-Za-z0-9_'.]))|«(d?ite|cond)»|(d?ite|cond)(?![A-Za-z0-9_'.]))",
        s_core,
    )
    if m_ite and len(s_core) > m_ite.end() and s_core[m_ite.end()].isspace():
        kind_raw = m_ite.group(1) or m_ite.group(2)
        kind = kind_raw if kind_raw else "cond"
        rest = s_core[m_ite.end() :]
        raw_args = _collect_head_app_args(rest)
        if raw_args:
            if s.startswith("@"):
                if kind == "cond" and len(raw_args) == 4:
                    return (
                        _unwrap_named_arg(raw_args[1]),
                        _unwrap_named_arg(raw_args[2]),
                        _unwrap_named_arg(raw_args[3]),
                    )
                if kind in ("ite", "dite") and len(raw_args) == 5:
                    c_arg, t_arg, e_arg = (
                        _unwrap_named_arg(raw_args[1]),
                        _unwrap_named_arg(raw_args[3]),
                        _unwrap_named_arg(raw_args[4]),
                    )
                    if kind == "dite":
                        tb = _extract_dite_branch_body(t_arg)
                        eb = _extract_dite_branch_body(e_arg)
                        if tb is not None and eb is not None:
                            return (c_arg, tb, eb)
                        return None
                    return (c_arg, t_arg, e_arg)
                return None

            named: dict[str, str] = {}
            pos: list[str] = []
            for raw in raw_args:
                if raw.startswith(("{", "[", "\u2983")):
                    continue
                parsed = _parse_named_arg(raw)
                if parsed is not None:
                    k, v = parsed
                    if k in {"α", "h", "inst"}:
                        continue
                    named[k] = v
                else:
                    pos.append(raw)
            c_arg = named.pop("c", None)
            t_arg = named.pop("t", named.pop("a", None))
            e_arg = named.pop("e", named.pop("b", None))
            if not named:
                it = iter(pos)
                if c_arg is None:
                    c_arg = next(it, None)
                if t_arg is None:
                    t_arg = next(it, None)
                if e_arg is None:
                    e_arg = next(it, None)
                if c_arg is not None and t_arg is not None and e_arg is not None and next(it, None) is None:
                    if kind == "dite":
                        tb = _extract_dite_branch_body(t_arg)
                        eb = _extract_dite_branch_body(e_arg)
                        if tb is not None and eb is not None:
                            return (c_arg, tb, eb)
                        return None
                    return (c_arg, t_arg, e_arg)

    if not re.match(r"^if(?![A-Za-z0-9_'])", s):
        return None

    depth = 0
    i = 2
    n = len(s)
    if_stack: list[str] = ["cond"]
    then_idx: int | None = None
    else_idx: int | None = None

    while i < n:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            left_ok = i == 0 or (
                not _is_lean_ident_prefix_char(s[i - 1]) and s[i - 1] != "."
            )
            if left_ok:
                if re.match(r"^if(?![A-Za-z0-9_'])", s[i:]):
                    if_stack.append("cond")
                    i += 2
                    continue
                if re.match(r"^then(?![A-Za-z0-9_'])", s[i:]):
                    if if_stack and if_stack[-1] == "cond":
                        if_stack[-1] = "then"
                        if len(if_stack) == 1 and then_idx is None:
                            then_idx = i
                    i += 4
                    continue
                if re.match(r"^else(?![A-Za-z0-9_'])", s[i:]):
                    if len(if_stack) > 1:
                        if if_stack[-1] == "then":
                            if_stack.pop()
                    elif len(if_stack) == 1 and if_stack[0] == "then":
                        else_idx = i
                        break
                    i += 4
                    continue
        i += 1

    if then_idx is None or else_idx is None:
        return None
    cond_raw = s[2:then_idx].strip()
    t_branch = s[then_idx + 4 : else_idx].strip()
    e_branch = s[else_idx + 4 :].strip()
    if not cond_raw or not t_branch or not e_branch:
        return None

    # Strip `dite` witness binder `h : P`
    c_depth = 0
    for idx_c, ch_c in enumerate(cond_raw):
        if ch_c == "«":
            close = cond_raw.find("»", idx_c + 1)
            if close == -1:
                break
        elif ch_c in _OPEN_BRACKETS:
            c_depth += 1
        elif ch_c in _CLOSE_BRACKETS:
            c_depth = max(0, c_depth - 1)
        elif c_depth == 0 and ch_c == ":" and cond_raw[idx_c : idx_c + 2] != ":=":
            lhs_h = _canonicalize_simple_atom(cond_raw[:idx_c].strip())
            if _SIMPLE_IDENT_RE.match(lhs_h) or lhs_h == "_":
                cond_raw = cond_raw[idx_c + 1 :].strip()
            break
    return (cond_raw, t_branch, e_branch)


def _split_top_level_match(expr: str) -> tuple[str, list[tuple[str, str]]] | None:
    """
    Parse top-level `match <scrut> with | <p1> => <r1> | ...` into `(scrut, [(pat, rhs), ...])`.
    """
    s = expr.strip()
    m_match = re.match(r"^(?:«match»|match(?![A-Za-z0-9_'.]))", s)
    if not m_match:
        return None

    depth = 0
    i = m_match.end()
    n = len(s)
    with_idx: int | None = None
    while i < n:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            left_ok = i == 0 or (not _is_lean_ident_prefix_char(s[i - 1]) and s[i - 1] != ".")
            if left_ok and re.match(r"^with(?![A-Za-z0-9_'])", s[i:]):
                with_idx = i
                break
        i += 1
    if with_idx is None:
        return None
    scrut = s[m_match.end() : with_idx].strip()
    rest = s[with_idx + 4 :].strip()
    if not scrut or not rest.startswith("|"):
        return None

    arms = _split_pipe_match_arms(rest)
    if not arms:
        return None
    return (scrut, arms)


def _split_pipe_match_arms(rest: str) -> list[tuple[str, str]] | None:
    """
    Split `| p1 => r1 | p2 => r2 ...` (including multi-pattern or-arms `| p1 | p2 => r`)
    at depth 0 into `[(pat, rhs), ...]`, bailing if unparenthesized nested `match` appears.
    """
    s = rest.strip()
    if not s.startswith("|"):
        return None
    arm_starts: list[int] = []
    depth = 0
    i = 0
    rn = len(s)
    while i < rn:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            left_ok = i == 0 or (not _is_lean_ident_prefix_char(s[i - 1]) and s[i - 1] != ".")
            if left_ok and re.match(r"^match(?![A-Za-z0-9_'])", s[i:]):
                return None
            if s[i : i + 2] in ("||", "|>", "<|"):
                i += 2
                continue
            if ch == "|":
                arm_starts.append(i)
        i += 1
    if not arm_starts:
        return None

    arms: list[tuple[str, str]] = []
    pending_pats: list[str] = []
    for k, a_start in enumerate(arm_starts):
        a_end = arm_starts[k + 1] if k + 1 < len(arm_starts) else rn
        arm_body = s[a_start + 1 : a_end].strip()
        ad = 0
        ai = 0
        an = len(arm_body)
        arrow_pos: int | None = None
        while ai < an:
            ac = arm_body[ai]
            if ac == "«":
                cl = arm_body.find("»", ai + 1)
                if cl == -1:
                    break
                ai = cl + 1
                continue
            if ac in _OPEN_BRACKETS:
                ad += 1
            elif ac in _CLOSE_BRACKETS:
                ad = max(0, ad - 1)
            elif ad == 0 and arm_body[ai : ai + 2] == "=>":
                arrow_pos = ai
                break
            ai += 1
        if arrow_pos is None:
            if not arm_body:
                return None
            pending_pats.append(arm_body)
            continue
        pat = arm_body[:arrow_pos].strip()
        rhs = arm_body[arrow_pos + 2 :].strip()
        if not pat or not rhs:
            return None
        for pp in pending_pats:
            arms.append((pp, rhs))
        pending_pats.clear()
        arms.append((pat, rhs))
    if pending_pats:
        return None
    return arms or None


def _select_match_arm_rhss(scrut: str, arms: list[tuple[str, str]]) -> list[str]:
    """Select matching arm RHS list when `scrut` is a constant Nat/Bool literal; otherwise return all RHSs."""
    sc = _normalize_ret_prop(scrut, allow_type_ascriptions=True)
    sc_nat = _eval_nat_expr(sc)
    if sc_nat is not None:
        out: list[str] = []
        for idx, (pat, rhs) in enumerate(arms):
            p_norm = _normalize_ret_prop(pat, allow_type_ascriptions=True)
            p_nat = _eval_nat_expr(p_norm)
            if p_nat is not None:
                if p_nat == sc_nat:
                    return [rhs]
                continue
            if p_norm == "_":
                return [rhs]
            if _SIMPLE_IDENT_RE.match(p_norm) and p_norm[0].islower() and p_norm not in ("true", "false"):
                return [_substitute_free_vars(rhs, {p_norm: f"({sc})"})]
            # Unrecognized constructor pattern: conservatively return all remaining arms
            return [r for _, r in arms[idx:]]
        return out if out else [r for _, r in arms]

    if sc in ("true", "false"):
        for idx, (pat, rhs) in enumerate(arms):
            p_norm = _normalize_ret_prop(pat, allow_type_ascriptions=True)
            if p_norm in ("true", "false"):
                if p_norm == sc:
                    return [rhs]
                continue
            if p_norm == "_":
                return [rhs]
            if _SIMPLE_IDENT_RE.match(p_norm) and p_norm[0].islower():
                return [_substitute_free_vars(rhs, {p_norm: sc})]
            return [r for _, r in arms[idx:]]
    return [r for _, r in arms]


def _unwrap_decide(expr: str) -> str | None:
    """If `expr` is `decide P`, `decide <| P`, or `decide $ P`, return normalized `P`."""
    norm = _normalize_ret_prop(expr, allow_type_ascriptions=True)
    m_dec = _DECIDE_PREFIX_RE.match(norm)
    if not m_dec:
        return None
    tail = norm[m_dec.end() :].strip()
    if tail.startswith("<|"):
        tail = tail[2:].strip()
    elif tail.startswith("$"):
        tail = tail[1:].strip()
    if not tail:
        return None
    return _normalize_ret_prop(tail, allow_type_ascriptions=True)


def _is_concrete_nat_ne_true(expr: str, _depth: int = 0) -> bool:
    """Return True if `expr` is a concrete constant Nat inequality `a ≠ b` with `a != b`."""
    if _depth > 8:
        return False
    norm = _normalize_ret_prop(expr, allow_type_ascriptions=True)
    eq_ne = _split_depth0_eq_or_ne(norm)
    if eq_ne is not None and eq_ne[0] == "≠":
        lv = _eval_nat_expr(eq_ne[1], _depth + 1)
        if lv is None:
            lv = _eval_collection_len_expr(eq_ne[1])
        rv = _eval_nat_expr(eq_ne[2], _depth + 1)
        if rv is None:
            rv = _eval_collection_len_expr(eq_ne[2])
        return lv is not None and rv is not None and lv != rv
    return False


def _eval_cond_truth(cond: str, _depth: int = 0) -> bool | None:
    """Evaluate statically known `Prop` or `Bool` truthiness of `cond`, or None if symbolic."""
    if _depth > 8:
        return None
    norm = _normalize_ret_prop(cond, allow_type_ascriptions=True)
    b_val = _eval_bool_expr(norm, _depth + 1)
    if b_val is not None:
        return b_val
    if _is_vacuous_true_prop(norm, _depth + 1) or _is_concrete_nat_ne_true(norm, _depth + 1):
        return True
    if _is_uninhabited_type(norm, _depth + 1):
        return False
    dec_inner = _unwrap_decide(norm)
    if dec_inner is not None:
        if _is_vacuous_true_prop(dec_inner, _depth + 1) or _is_concrete_nat_ne_true(dec_inner, _depth + 1):
            return True
        if _is_uninhabited_type(dec_inner, _depth + 1):
            return False
    return None


def _strip_neg_prefix(expr: str) -> str | None:
    """
    If `expr` is a top-level negation (`¬ ...`, `Not <| ...`, `Not $ ...`, `Not (...)`, `Not x`),
    return its inner proposition. Excludes `Not lhs = rhs` / `Not lhs ≍ rhs` where `=`/`≠`/`≍` is outer.
    """
    m_not = _NEG_PREFIX_RE.match(expr)
    if not m_not:
        return None
    matched = m_not.group(0)
    rest = expr[m_not.end() :].strip()
    if not rest:
        return None
    if rest.startswith("<|"):
        inner = rest[2:].strip()
        return inner or None
    if rest.startswith("$"):
        inner = rest[1:].strip()
        return inner or None
    if "¬" not in matched and _split_depth0_eq_or_ne(expr) is not None:
        return None
    return rest


def _has_depth0_binary_connective(expr: str) -> bool:
    """Return True iff `expr` has depth-0 infix `∨`/`\\/`/`∧`/`/\\`/`↔`/`<->` or prefix `Or`/`And`/`Iff`."""
    if len(_split_depth0_connective(expr, ("↔", "<->", "∨", "\\/", "∧", "/\\"))) > 1:
        return True
    return _split_prefix_binary_app(expr, ("Or", "And", "Iff")) is not None


def _peel_leading_forall(expr: str) -> tuple[str, str] | None:
    """If `expr` begins with `∀ ... , body` or `forall ... , body`, return `(binder_span, body)`."""
    m_forall = re.match(r"^(?:∀|forall(?![A-Za-z0-9_']))", expr)
    if not m_forall:
        return None
    depth = 0
    idx = m_forall.end()
    n = len(expr)
    while idx < n:
        ch = expr[idx]
        if ch == "«":
            close = expr.find("»", idx + 1)
            if close == -1:
                break
            idx = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ",":
            return (expr[m_forall.end() : idx], expr[idx + 1 :].strip())
        idx += 1
    return None


def _peel_one_exists_with_span(expr: str, _depth: int = 0) -> tuple[bool, str, bool, str] | None:
    """
    If `expr` starts with `∃ ... , body` or `Exists` / `«Exists»` / `_root_.Exists` / `@Exists`
    applied to `(p := ...)` / `(α := ...)` / `<|` / `$` / `fun` / `id` / `Not`,
    return `(has_uninhabited_binder, body, all_binders_known_inhabited, effective_binder_span)`.
    """
    if _depth > 8:
        return None
    s = _normalize_ret_prop(expr)
    if s.startswith("∃"):
        depth = 0
        idx = 1
        n = len(s)
        while idx < n:
            ch = s[idx]
            if ch == "«":
                close = s.find("»", idx + 1)
                if close == -1:
                    break
                idx = close + 1
                continue
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ",":
                span = s[1:idx]
                body = s[idx + 1 :].strip()
                return (
                    _forall_binder_span_has_uninhabited_type(span, _depth + 1),
                    body,
                    _forall_binder_span_all_inhabited_types(span, _depth + 1),
                    span,
                )
            idx += 1
        return None

    has_at = s.startswith("@")
    work = s[1:].strip() if has_at else s
    m_ex = re.match(
        r"^(?:(?:«_root_»|_root_)\s*\.\s*)*(?:«Exists»|Exists(?![A-Za-z0-9_'.]))",
        work,
    )
    if not m_ex:
        return None

    tail = work[m_ex.end() :]
    if not tail or not tail[0].isspace():
        return None

    raw_args = _collect_head_app_args(tail)
    if not raw_args:
        return None

    alpha_expr: str | None = None
    pred_expr: str | None = None
    if has_at:
        if len(raw_args) != 2:
            return None
        alpha_expr = _unwrap_named_arg(raw_args[0])
        pred_expr = _unwrap_named_arg(raw_args[1])
    else:
        for raw in raw_args:
            if raw.startswith(("{", "[", "\u2983")):
                continue
            parsed = _parse_named_arg(raw)
            if parsed is not None:
                k, v = parsed
                if k == "α":
                    alpha_expr = v
                elif k == "p":
                    pred_expr = v
                elif pred_expr is None:
                    pred_expr = v
            else:
                if pred_expr is None:
                    pred_expr = raw
                else:
                    return None

    if pred_expr is None:
        return None

    uninhab_alpha = _is_uninhabited_type(alpha_expr, _depth + 1) if alpha_expr else False
    known_alpha = _is_known_inhabited_type(alpha_expr, _depth + 1) if alpha_expr else False

    rest = _normalize_ret_prop(pred_expr, allow_type_ascriptions=True)
    rest_core = _canonicalize_simple_atom(_ROOT_PREFIX_RE.sub("", rest).strip())
    if rest_core in {"id", "Not"}:
        eff_span = f"(_ : {alpha_expr})" if alpha_expr else "(_ : Prop)"
        if uninhab_alpha:
            return (True, "False", False, eff_span)
        return (False, "True", True, eff_span)

    lam = _split_top_level_lambda(rest)
    if lam is not None:
        span, body = lam
        eff_span = span
        if alpha_expr and not _has_depth0_colon(span) and _is_lean_simple_ident(span.strip()):
            eff_span = f"({span.strip()} : {alpha_expr})"
        uninhab = uninhab_alpha or _forall_binder_span_has_uninhabited_type(eff_span, _depth + 1)
        known_inhab = known_alpha or _forall_binder_span_all_inhabited_types(eff_span, _depth + 1)
        return (uninhab, body, known_inhab, eff_span)
    return None


def _peel_one_exists(expr: str, _depth: int = 0) -> tuple[bool, str, bool] | None:
    """
    If `expr` starts with `∃ ... , body` or `Exists` / `«Exists»` / `_root_.Exists` / `@Exists`,
    return `(has_uninhabited_binder, body, all_binders_known_inhabited)`.
    """
    res = _peel_one_exists_with_span(expr, _depth)
    if res is None:
        return None
    return (res[0], res[1], res[2])


def _split_unary_type_app(expr: str, heads: tuple[str, ...]) -> tuple[str, str] | None:
    """Parse `Head arg` / `Head <| arg` / `Head $ arg` for single-arg type constructors."""
    s = expr.strip()
    if not s:
        return None
    has_at = s.startswith("@")
    work = s[1:].strip() if has_at else s
    work = _ROOT_PREFIX_RE.sub("", work).strip()
    for head in heads:
        m = re.match(rf"^(?:«{re.escape(head)}»|{re.escape(head)}(?![A-Za-z0-9_'.]))", work)
        if m:
            rest = work[m.end() :]
            if not rest or not rest[0].isspace():
                return None
            args = _collect_head_app_args(rest)
            if not args:
                return None
            pos = [
                _unwrap_named_arg(a)
                for a in args
                if not a.startswith(("{", "[", "\u2983"))
            ]
            if len(pos) == 1:
                return (head, pos[0])
            return None
    return None


def _split_subtype_or_sigma(expr: str) -> tuple[str, str | None, str] | None:
    """
    Parse `{ x : A // P }`, `Subtype ...`, `Σ x : A, B`, `Sigma ...`, or `PSigma ...`
    into `(kind, domain_or_none, body)`.
    """
    s = expr.strip()
    # { x : A // P }
    if s.startswith("{") and s.endswith("}") and _find_matching_bracket(s, 0) == len(s) - 1:
        inner = s[1:-1]
        d = 0
        i = 0
        ni = len(inner)
        while i < ni:
            ch = inner[i]
            if ch == "«":
                cl = inner.find("»", i + 1)
                if cl == -1:
                    break
                i = cl + 1
                continue
            if ch in _OPEN_BRACKETS:
                d += 1
            elif ch in _CLOSE_BRACKETS:
                d = max(0, d - 1)
            elif d == 0 and inner[i : i + 2] == "//":
                lhs = inner[:i].strip()
                rhs = inner[i + 2 :].strip()
                dom = _binder_type_part("(", lhs)
                if rhs:
                    return ("Subtype", dom, rhs)
                return None
            i += 1

    # Σ x : A, B
    if s.startswith("Σ"):
        d = 0
        i = 1
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "«":
                cl = s.find("»", i + 1)
                if cl == -1:
                    break
                i = cl + 1
                continue
            if ch in _OPEN_BRACKETS:
                d += 1
            elif ch in _CLOSE_BRACKETS:
                d = max(0, d - 1)
            elif d == 0 and ch == ",":
                span = s[1:i].strip()
                body = s[i + 1 :].strip()
                dom = _binder_type_part("(", span)
                if body:
                    return ("Sigma", dom, body)
                return None
            i += 1

    has_at = s.startswith("@")
    work = s[1:].strip() if has_at else s
    work = _ROOT_PREFIX_RE.sub("", work).strip()
    m_head = re.match(
        r"^(?:«(Subtype|Sigma|PSigma)»|(Subtype|Sigma|PSigma)(?![A-Za-z0-9_'.]))",
        work,
    )
    if m_head:
        kind = m_head.group(1) or m_head.group(2)
        rest = work[m_head.end() :]
        if not rest or not rest[0].isspace():
            return None
        raw_args = _collect_head_app_args(rest)
        if not raw_args:
            return None
        alpha_expr: str | None = None
        pred_expr: str | None = None
        if has_at and len(raw_args) == 2:
            alpha_expr = _unwrap_named_arg(raw_args[0])
            pred_expr = _unwrap_named_arg(raw_args[1])
        else:
            for raw in raw_args:
                if raw.startswith(("{", "[", "\u2983")):
                    continue
                parsed = _parse_named_arg(raw)
                if parsed is not None:
                    k, v = parsed
                    if k == "α":
                        alpha_expr = v
                    else:
                        pred_expr = v
                elif pred_expr is None:
                    pred_expr = raw
        if pred_expr is not None:
            lam = _split_top_level_lambda(_normalize_ret_prop(pred_expr, allow_type_ascriptions=True))
            if lam is not None:
                span, body = lam
                dom = alpha_expr or _binder_type_part("(", span)
                return (kind, dom, body)
    return None


def _is_known_inhabited_type(expr: str, _depth: int = 0) -> bool:
    """
    Return True if `expr` is a statically known inhabited Lean 4 Prop or Type
    (`True`, `Nat`, `Unit`, `Prop`, `Type*`, `Sort*`, `Fin (>=1 / n+1)`, `Option/List/Array _`,
    `PLift/ULift/Nonempty/Squash` of inhabited, `A × B` / `A ⊕ B`, `A → B` where `B` inhabited
    or `A` uninhabited, `∀ ..., B`).
    """
    if _depth > 8:
        return False
    norm = _normalize_ret_prop(expr, allow_type_ascriptions=True)
    if not norm:
        return False
    if _is_vacuous_true_prop(norm, _depth + 1):
        return True
    atom = _canonicalize_simple_atom(norm)
    if atom in _KNOWN_INHABITED_ATOMS:
        return True

    forall_pair = _peel_leading_forall(norm)
    if forall_pair is not None:
        span, body = forall_pair
        return _forall_binder_span_has_uninhabited_type(
            span, _depth + 1
        ) or _is_known_inhabited_type(body, _depth + 1)

    arrow = _find_top_level_arrow(norm)
    if arrow is not None:
        arrow_idx, arrow_len = arrow
        lhs = norm[:arrow_idx].strip()
        rhs = norm[arrow_idx + arrow_len :].strip()
        return (
            _is_known_inhabited_type(rhs, _depth + 1)
            or _is_uninhabited_type(lhs, _depth + 1)
            or _forall_binder_span_has_uninhabited_type(lhs, _depth + 1)
        )

    sum_parts = _split_depth0_connective(norm, ("⊕",))
    if len(sum_parts) > 1:
        return any(_is_known_inhabited_type(part, _depth + 1) for part in sum_parts)

    prod_parts = _split_depth0_connective(norm, ("×",))
    if len(prod_parts) > 1:
        return all(_is_known_inhabited_type(part, _depth + 1) for part in prod_parts)

    prefix_sum = _split_prefix_binary_app(norm, ("Sum", "PSum"))
    if prefix_sum is not None:
        return _is_known_inhabited_type(prefix_sum[1], _depth + 1) or _is_known_inhabited_type(
            prefix_sum[2], _depth + 1
        )

    prefix_prod = _split_prefix_binary_app(norm, ("Prod", "PProd"))
    if prefix_prod is not None:
        return _is_known_inhabited_type(prefix_prod[1], _depth + 1) and _is_known_inhabited_type(
            prefix_prod[2], _depth + 1
        )

    unary_lift = _split_unary_type_app(norm, ("PLift", "ULift", "Nonempty", "Squash"))
    if unary_lift is not None:
        return _is_known_inhabited_type(unary_lift[1], _depth + 1)

    unary_fin = _split_unary_type_app(norm, ("Fin",))
    if unary_fin is not None:
        k_expr = unary_fin[1]
        k_val = _eval_nat_expr(k_expr, _depth + 1)
        if k_val is not None:
            return k_val >= 1
        return _min_nat_expr(k_expr, _depth + 1) >= 1

    sig = _split_subtype_or_sigma(norm)
    if sig is not None:
        skind, dom, body = sig
        if skind in ("Sigma", "PSigma"):
            return bool(
                dom
                and _is_known_inhabited_type(dom, _depth + 1)
                and _is_known_inhabited_type(body, _depth + 1)
            )
        if skind == "Subtype":
            return bool(
                dom
                and _is_known_inhabited_type(dom, _depth + 1)
                and _is_vacuous_true_prop(body, _depth + 1)
            )

    if _find_top_level_arrow(norm) is None and not _has_depth0_binary_connective(norm):
        core = _canonicalize_simple_atom(_ROOT_PREFIX_RE.sub("", norm).strip())
        if re.match(r"^(?:«(?:Type|Sort)»|(?:Type|Sort)(?![A-Za-z0-9_'.]))(?:\s+.*)?$", core, re.DOTALL):
            return True
        m_ctr = re.match(
            r"^(?:«(?:Option|List|Array)»|(?:Option|List|Array)(?![A-Za-z0-9_'.]))\s+(.+)$",
            core,
            re.DOTALL,
        )
        if m_ctr:
            ctr_res = _read_one_lean_term_arg(m_ctr.group(1), 0)
            if ctr_res is not None and not m_ctr.group(1)[ctr_res[1] :].strip():
                return True
    return False


def _has_depth0_colon(text: str) -> bool:
    """Return True if `text` contains a depth-0 `:` (excluding `:=`) outside brackets and `«...»`."""
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "«":
            close = text.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if text[i : i + 2] == ":=":
                i += 2
                continue
            return True
        i += 1
    return False


def _forall_binder_span_all_inhabited_types(span: str, _depth: int = 0) -> bool:
    """
    Return True only if EVERY binder in `span` is explicitly typed and every type
    satisfies `_is_known_inhabited_type` (rejecting bare unannotated `x` whose type could be `Empty`).
    """
    if _depth > 8:
        return False
    pre = span.strip()
    if not pre:
        return False

    if _has_depth0_colon(pre):
        tpart = _binder_type_part("(", pre)
        return bool(tpart and _is_known_inhabited_type(tpart, _depth + 1))

    # Verify bracketed binders cover the entire span with no bare unannotated identifiers
    matched_spans: list[tuple[int, int]] = []
    binders: list[tuple[str, str]] = []
    i = 0
    n = len(pre)
    while i < n:
        ch = pre[i]
        if ch == "«":
            close = pre.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            close = _find_matching_bracket(pre, i)
            if close is None:
                return False
            matched_spans.append((i, close + 1))
            binders.append((ch, pre[i + 1 : close]))
            i = close + 1
            continue
        i += 1

    if binders:
        pos = 0
        for s_idx, e_idx in matched_spans:
            if pre[pos:s_idx].strip():
                return False
            pos = e_idx
        if pre[pos:].strip():
            return False
        for kind, inner in binders:
            tpart = _binder_type_part(kind, inner)
            if not tpart or not _is_known_inhabited_type(tpart, _depth + 1):
                return False
        return True

    return False


def _eval_literal_collection_len(expr: str) -> int | None:
    """Return exact static length for literal Lean lists/arrays (`[]`, `[a, b]`, `#[]`, `#[a, b]`, `List.nil`, `Array.empty`)."""
    s = _unwrap_outer_parens(expr)
    for _ in range(4):
        depth = 0
        last_colon: int | None = None
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "«":
                close = s.find("»", i + 1)
                if close == -1:
                    break
                i = close + 1
                continue
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":":
                if s[i : i + 2] in (":=", "::"):
                    i += 2
                    continue
                last_colon = i
            i += 1
        if last_colon is not None:
            s = _unwrap_outer_parens(s[:last_colon])
        else:
            break
    s_core = _ROOT_PREFIX_RE.sub("", s).strip()
    if s_core in {"[]", "#[]", "List.nil", "Array.empty", "«List».«nil»", "«Array».«empty»"}:
        return 0
    if s_core.startswith("#[") and s_core.endswith("]") and _find_matching_bracket(s_core, 1) == len(s_core) - 1:
        inner = s_core[2:-1].strip()
        return 0 if not inner else len(_split_depth0_comma_list(inner))
    if s_core.startswith("[") and s_core.endswith("]") and _find_matching_bracket(s_core, 0) == len(s_core) - 1:
        inner = s_core[1:-1].strip()
        return 0 if not inner else len(_split_depth0_comma_list(inner))
    return None


def _eval_collection_len_expr(expr: str) -> int | None:
    """If `expr` is `List.length <lit>`, `Array.size <lit>`, `Vector.size <lit>`, or `<lit>.length`/`.size`, return exact static length."""
    t = _strip_nat_ascription(_normalize_ret_prop(expr, allow_type_ascriptions=True))
    if not t:
        return None
    t_no_at = t[1:].strip() if t.startswith("@") else t
    t_core = _ROOT_PREFIX_RE.sub("", t_no_at).strip()
    for head in ("List.length", "Array.size", "Vector.size"):
        segs = head.split(".")
        pat = r"\s*\.\s*".join(rf"(?:«{re.escape(seg)}»|{re.escape(seg)})" for seg in segs)
        m = re.match(rf"^(?:{pat})(?![A-Za-z0-9_'.])", t_core)
        if m:
            rest = t_core[m.end() :]
            if not rest or not rest[0].isspace():
                return None
            raw_args = _collect_head_app_args(rest)
            if not raw_args:
                return None
            if t.startswith("@"):
                carrier = _unwrap_named_arg(raw_args[-1])
            else:
                carrier = None
                for raw in raw_args:
                    if raw.startswith(("{", "\u2983")):
                        continue
                    parsed = _parse_named_arg(raw)
                    if parsed is not None:
                        k, v = parsed
                        if k in {"α", "n", "inst", "self"}:
                            continue
                        carrier = v
                        break
                    carrier = raw
                    break
            return _eval_literal_collection_len(carrier) if carrier else None
    res = _read_one_lean_term_arg(t_core, 0)
    if res is not None and not t_core[res[1] :].strip():
        atom = res[0]
        for suffix in (".length", ".size"):
            if atom.endswith(suffix) and len(atom) > len(suffix):
                return _eval_literal_collection_len(atom[: -len(suffix)].strip())
    return None


def _has_depth0_center_dot(expr: str) -> bool:
    """Return True iff `expr` contains Lean center-dot `·` (\\u00b7) at bracket depth 0 outside `«...»`."""
    depth = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch == "«":
            close = expr.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == "\u00b7":
            return True
        i += 1
    return False


def _is_uninhabited_type(expr: str, _depth: int = 0) -> bool:
    """
    Return True if normalized type expression is structurally uninhabited:
    `False`, `Empty`, `PEmpty`, `Fin 0`, `PLift`/`ULift`/`Nonempty`/`Squash` of uninhabited,
    `A × B`/`Prod`/`PProd`, `A ⊕ B`/`Sum`/`PSum`, `Σ`/`Sigma`/`PSigma`, `{ x : A // P }`/`Subtype`,
    `¬ P` for vacuously true `P`, `True → False`, `∀ _ : Nat, False`, `∀ (P : Prop), P → False`,
    `∀ (α : Type), α → False`, `1 < 0`, `0 + 1 = 0`, `(¬ True) = (0 = 0)`, `if`/`dite`/`cond`/`match`, etc.
    """
    if _depth > 8:
        return False
    norm = _normalize_ret_prop(expr, allow_type_ascriptions=True)
    if not norm or _has_depth0_center_dot(norm):
        return False
    if norm in {"False", "Empty", "PEmpty"}:
        return True

    ex = _peel_one_exists(norm, _depth + 1)
    if ex is not None:
        uninhab_binder, body, _ = ex
        return uninhab_binder or _is_uninhabited_type(body, _depth + 1)

    forall_pair = _peel_leading_forall(norm)
    if forall_pair is not None:
        span, body = forall_pair
        if _forall_binder_span_all_inhabited_types(span, _depth + 1):
            if _is_uninhabited_type(body, _depth + 1):
                return True
            for bvar, btype in _extract_typed_binders(span):
                univ = _is_type_universe_expr(btype)
                if univ == "Prop":
                    for lit in ("True", "False"):
                        inst_body = _substitute_free_vars(body, {bvar: lit})
                        if _is_uninhabited_type(inst_body, _depth + 1):
                            return True
                elif univ == "Type":
                    for lit in ("Unit", "PUnit"):
                        inst_body = _substitute_free_vars(body, {bvar: lit})
                        if _is_uninhabited_type(inst_body, _depth + 1):
                            return True
        entries = _split_typed_binder_entries(span)
        if entries:
            for idx_e, (_raw_b, bvar, btype) in enumerate(entries):
                if bvar == "_":
                    continue
                univ = _is_type_universe_expr(btype)
                if univ in ("Prop", "Type"):
                    rem_binders = [entries[k][0] for k in range(len(entries)) if k != idx_e]
                    lits = ("True", "False") if univ == "Prop" else ("Unit", "PUnit")
                    for lit in lits:
                        b_sub = _substitute_free_vars(body, {bvar: lit})
                        if rem_binders:
                            rem_sub = " ".join(_substitute_free_vars(rb, {bvar: lit}) for rb in rem_binders)
                            cand = f"∀ {rem_sub}, {b_sub}"
                        else:
                            cand = b_sub
                        if _is_uninhabited_type(cand, _depth + 1):
                            return True
                    break
        return False

    match_res = _split_top_level_match(norm)
    if match_res is not None:
        scrut, arms = match_res
        sel = _select_match_arm_rhss(scrut, arms)
        return bool(sel) and all(_is_uninhabited_type(r, _depth + 1) for r in sel)

    ite = _split_top_level_ite(norm)
    if ite is not None:
        cond, t_branch, e_branch = ite
        c_val = _eval_cond_truth(cond, _depth + 1)
        if c_val is True:
            return _is_uninhabited_type(t_branch, _depth + 1)
        if c_val is False:
            return _is_uninhabited_type(e_branch, _depth + 1)
        return _is_uninhabited_type(t_branch, _depth + 1) and _is_uninhabited_type(
            e_branch, _depth + 1
        )

    iff_parts = _split_depth0_connective(norm, ("↔", "<->"))
    if len(iff_parts) > 1:
        if len(iff_parts) != 2:
            return False
        lhs, rhs = iff_parts
        return (
            _is_vacuous_true_prop(lhs, _depth + 1) and _is_uninhabited_type(rhs, _depth + 1)
        ) or (
            _is_uninhabited_type(lhs, _depth + 1) and _is_vacuous_true_prop(rhs, _depth + 1)
        )

    arrow = _find_top_level_arrow(norm)
    if arrow is not None:
        arrow_idx, arrow_len = arrow
        lhs = norm[:arrow_idx].strip()
        rhs = norm[arrow_idx + arrow_len :].strip()
        if (
            _is_known_inhabited_type(lhs, _depth + 1)
            or _forall_binder_span_all_inhabited_types(lhs, _depth + 1)
        ) and _is_uninhabited_type(rhs, _depth + 1):
            return True
        if _forall_binder_span_all_inhabited_types(lhs, _depth + 1):
            for bvar, btype in _extract_typed_binders(lhs):
                univ = _is_type_universe_expr(btype)
                if univ == "Prop":
                    for lit in ("True", "False"):
                        inst_rhs = _substitute_free_vars(rhs, {bvar: lit})
                        if _is_uninhabited_type(inst_rhs, _depth + 1):
                            return True
                elif univ == "Type":
                    for lit in ("Unit", "PUnit"):
                        inst_rhs = _substitute_free_vars(rhs, {bvar: lit})
                        if _is_uninhabited_type(inst_rhs, _depth + 1):
                            return True
            entries = _split_typed_binder_entries(lhs)
            if entries and len(entries) > 1:
                for idx_e, (_raw_b, bvar, btype) in enumerate(entries):
                    if bvar == "_":
                        continue
                    univ = _is_type_universe_expr(btype)
                    if univ in ("Prop", "Type"):
                        rem_binders = [entries[k][0] for k in range(len(entries)) if k != idx_e]
                        lits = ("True", "False") if univ == "Prop" else ("Unit", "PUnit")
                        for lit in lits:
                            r_sub = _substitute_free_vars(rhs, {bvar: lit})
                            rem_sub = " ".join(_substitute_free_vars(rb, {bvar: lit}) for rb in rem_binders)
                            cand = f"{rem_sub} → {r_sub}"
                            if _is_uninhabited_type(cand, _depth + 1):
                                return True
                        break
        return False

    disjuncts = _split_depth0_connective(norm, ("∨", "\\/", "⊕"))
    if len(disjuncts) > 1:
        return all(_is_uninhabited_type(part, _depth + 1) for part in disjuncts)

    conjuncts = _split_depth0_connective(norm, ("∧", "/\\", "×"))
    if len(conjuncts) > 1:
        return any(_is_uninhabited_type(part, _depth + 1) for part in conjuncts)

    prefix_conn = _split_prefix_binary_app(
        norm, ("Or", "And", "Iff", "Prod", "PProd", "Sum", "PSum")
    )
    if prefix_conn is not None:
        head, lhs, rhs = prefix_conn
        if head in ("Or", "Sum", "PSum"):
            return _is_uninhabited_type(lhs, _depth + 1) and _is_uninhabited_type(rhs, _depth + 1)
        if head in ("And", "Prod", "PProd"):
            return _is_uninhabited_type(lhs, _depth + 1) or _is_uninhabited_type(rhs, _depth + 1)
        return (
            _is_vacuous_true_prop(lhs, _depth + 1) and _is_uninhabited_type(rhs, _depth + 1)
        ) or (
            _is_uninhabited_type(lhs, _depth + 1) and _is_vacuous_true_prop(rhs, _depth + 1)
        )

    neg_inner = _strip_neg_prefix(norm)
    if neg_inner is not None:
        return _is_vacuous_true_prop(neg_inner, _depth + 1) or _is_concrete_nat_ne_true(
            neg_inner, _depth + 1
        )

    eq_ne = _split_depth0_eq_or_ne(norm)
    if eq_ne is not None:
        op, lhs, rhs = eq_ne
        nl = _normalize_ret_prop(lhs, allow_type_ascriptions=True)
        nr = _normalize_ret_prop(rhs, allow_type_ascriptions=True)
        n_l_nat = _eval_nat_expr(nl, _depth + 1)
        if n_l_nat is None:
            n_l_nat = _eval_collection_len_expr(nl)
        n_r_nat = _eval_nat_expr(nr, _depth + 1)
        if n_r_nat is None:
            n_r_nat = _eval_collection_len_expr(nr)
        b_l = _eval_bool_expr(nl, _depth + 1)
        b_r = _eval_bool_expr(nr, _depth + 1)
        l_prop_true = _is_vacuous_true_prop(nl, _depth + 1) or _is_concrete_nat_ne_true(nl, _depth + 1)
        l_prop_false = _is_uninhabited_type(nl, _depth + 1)
        r_prop_true = _is_vacuous_true_prop(nr, _depth + 1) or _is_concrete_nat_ne_true(nr, _depth + 1)
        r_prop_false = _is_uninhabited_type(nr, _depth + 1)
        if op == "≠":
            if nl == nr or (n_l_nat is not None and n_r_nat is not None and n_l_nat == n_r_nat):
                return True
            if b_l is not None and b_r is not None and b_l == b_r:
                return True
            if (l_prop_true and r_prop_true) or (l_prop_false and r_prop_false):
                return True
            if nl == nr and nl in ("true", "false"):
                return True
            for p_side, t_side in ((nl, nr), (nr, nl)):
                dec = _unwrap_decide(p_side)
                if dec is not None:
                    t_bool = _eval_bool_expr(t_side, _depth + 1)
                    if t_bool is True:
                        return _is_vacuous_true_prop(dec, _depth + 1) or _is_concrete_nat_ne_true(
                            dec, _depth + 1
                        )
                    if t_bool is False:
                        return _is_uninhabited_type(dec, _depth + 1)
        else:  # op == "=" or op == "≍"
            if n_l_nat is not None and n_r_nat is not None and n_l_nat != n_r_nat:
                return True
            if b_l is not None and b_r is not None and b_l != b_r:
                return True
            if {nl, nr} == {"true", "false"}:
                return True
            if (l_prop_true and r_prop_false) or (l_prop_false and r_prop_true):
                return True
            for p_side, t_side in ((nl, nr), (nr, nl)):
                dec = _unwrap_decide(p_side)
                if dec is not None:
                    t_bool = _eval_bool_expr(t_side, _depth + 1)
                    if t_bool is False:
                        return _is_vacuous_true_prop(dec, _depth + 1) or _is_concrete_nat_ne_true(
                            dec, _depth + 1
                        )
                    if t_bool is True:
                        return _is_uninhabited_type(dec, _depth + 1)

    order = _split_depth0_order(norm)
    if order is not None:
        op, lhs, rhs = order
        lv = _eval_nat_expr(lhs, _depth + 1)
        if lv is None:
            lv = _eval_collection_len_expr(lhs)
        rv = _eval_nat_expr(rhs, _depth + 1)
        if rv is None:
            rv = _eval_collection_len_expr(rhs)
        if lv is not None and rv is not None:
            if op == "<":
                return not (lv < rv)
            if op == "≤":
                return not (lv <= rv)
            if op == ">":
                return not (lv > rv)
            if op == "≥":
                return not (lv >= rv)

    unary_lift = _split_unary_type_app(norm, ("PLift", "ULift", "Nonempty", "Squash"))
    if unary_lift is not None:
        return _is_uninhabited_type(unary_lift[1], _depth + 1)

    unary_fin = _split_unary_type_app(norm, ("Fin",))
    if unary_fin is not None:
        if _eval_nat_expr(unary_fin[1], _depth + 1) == 0:
            return True

    sig = _split_subtype_or_sigma(norm)
    if sig is not None:
        _, dom, body = sig
        if dom and _is_uninhabited_type(dom, _depth + 1):
            return True
        if _is_uninhabited_type(body, _depth + 1):
            return True
    return False


def _is_vacuous_true_prop(expr: str, _depth: int = 0) -> bool:
    """
    Return True if normalized proposition is structurally tautological/vacuous
    (`True`, `¬ False`, `¬ ¬ True`, `∃ _ : Nat, True`, `∃ P : Prop, P`, `Exists id`, `Exists Not`,
    `0 + 1 = 1`, `0 < 1`, `(¬ True) = False`, `(!false) ≠ false`, `if`/`dite`/`cond`/`match`, `And`/`Or`/`Iff`, etc.).
    """
    if _depth > 8:
        return False
    norm = _normalize_ret_prop(expr, allow_type_ascriptions=True)
    if not norm or _has_depth0_center_dot(norm):
        return False
    if norm == "True":
        return True

    forall_pair = _peel_leading_forall(norm)
    if forall_pair is not None:
        span, body = forall_pair
        return _forall_binder_span_has_uninhabited_type(
            span, _depth + 1
        ) or _is_vacuous_true_prop(body, _depth + 1)

    ex = _peel_one_exists_with_span(norm, _depth + 1)
    if ex is not None:
        uninhab_binder, body, all_inhab_binder, span = ex
        if uninhab_binder:
            return False
        if all_inhab_binder and _is_vacuous_true_prop(body, _depth + 1):
            return True
        entries = _split_typed_binder_entries(span)
        if entries:
            for idx_e, (_raw_b, bvar, btype) in enumerate(entries):
                if bvar == "_":
                    continue
                univ = _is_type_universe_expr(btype)
                if univ in ("Prop", "Type"):
                    rem_binders = [entries[k][0] for k in range(len(entries)) if k != idx_e]
                    lits = ("True", "False") if univ == "Prop" else ("Unit", "PUnit")
                    for lit in lits:
                        b_sub = _substitute_free_vars(body, {bvar: lit})
                        if rem_binders:
                            rem_sub = " ".join(_substitute_free_vars(rb, {bvar: lit}) for rb in rem_binders)
                            cand = f"∃ {rem_sub}, {b_sub}"
                        else:
                            cand = b_sub
                        if _is_vacuous_true_prop(cand, _depth + 1):
                            return True
                    break
        else:
            bare = _unwrap_outer_parens(span.strip())
            if _is_lean_simple_ident(bare) and bare != "_":
                for lit in ("True", "False", "Unit", "PUnit"):
                    if _is_vacuous_true_prop(_substitute_free_vars(body, {bare: lit}), _depth + 1):
                        return True
        return False

    match_res = _split_top_level_match(norm)
    if match_res is not None:
        scrut, arms = match_res
        sel = _select_match_arm_rhss(scrut, arms)
        return bool(sel) and all(_is_vacuous_true_prop(r, _depth + 1) for r in sel)

    ite = _split_top_level_ite(norm)
    if ite is not None:
        cond, t_branch, e_branch = ite
        c_val = _eval_cond_truth(cond, _depth + 1)
        if c_val is True:
            return _is_vacuous_true_prop(t_branch, _depth + 1)
        if c_val is False:
            return _is_vacuous_true_prop(e_branch, _depth + 1)
        return _is_vacuous_true_prop(t_branch, _depth + 1) and _is_vacuous_true_prop(
            e_branch, _depth + 1
        )

    iff_parts = _split_depth0_connective(norm, ("↔", "<->"))
    if len(iff_parts) > 1:
        if len(iff_parts) != 2:
            return False
        lhs, rhs = iff_parts
        nl = _normalize_ret_prop(lhs, allow_type_ascriptions=True)
        nr = _normalize_ret_prop(rhs, allow_type_ascriptions=True)
        if nl and nl == nr:
            return True
        return (
            _is_vacuous_true_prop(lhs, _depth + 1) and _is_vacuous_true_prop(rhs, _depth + 1)
        ) or (
            _is_uninhabited_type(lhs, _depth + 1) and _is_uninhabited_type(rhs, _depth + 1)
        )

    arrow = _find_top_level_arrow(norm)
    if arrow is not None:
        arrow_idx, arrow_len = arrow
        lhs = norm[:arrow_idx].strip()
        rhs = norm[arrow_idx + arrow_len :].strip()
        nl = _normalize_ret_prop(lhs, allow_type_ascriptions=True)
        nr = _normalize_ret_prop(rhs, allow_type_ascriptions=True)
        return (
            (bool(nl) and nl == nr)
            or _is_uninhabited_type(lhs, _depth + 1)
            or _forall_binder_span_has_uninhabited_type(lhs, _depth + 1)
            or _is_vacuous_true_prop(rhs, _depth + 1)
        )

    disjuncts = _split_depth0_connective(norm, ("∨", "\\/"))
    if len(disjuncts) > 1:
        return any(_is_vacuous_true_prop(part, _depth + 1) for part in disjuncts)

    conjuncts = _split_depth0_connective(norm, ("∧", "/\\"))
    if len(conjuncts) > 1:
        return all(_is_vacuous_true_prop(part, _depth + 1) for part in conjuncts)

    prefix_conn = _split_prefix_binary_app(norm, ("Or", "And", "Iff"))
    if prefix_conn is not None:
        head, lhs, rhs = prefix_conn
        if head == "Or":
            return _is_vacuous_true_prop(lhs, _depth + 1) or _is_vacuous_true_prop(rhs, _depth + 1)
        if head == "And":
            return _is_vacuous_true_prop(lhs, _depth + 1) and _is_vacuous_true_prop(rhs, _depth + 1)
        nl = _normalize_ret_prop(lhs, allow_type_ascriptions=True)
        nr = _normalize_ret_prop(rhs, allow_type_ascriptions=True)
        if nl and nl == nr:
            return True
        return (
            _is_vacuous_true_prop(lhs, _depth + 1) and _is_vacuous_true_prop(rhs, _depth + 1)
        ) or (
            _is_uninhabited_type(lhs, _depth + 1) and _is_uninhabited_type(rhs, _depth + 1)
        )

    neg_inner = _strip_neg_prefix(norm)
    if neg_inner is not None:
        return _is_uninhabited_type(neg_inner, _depth + 1)

    eq_ne = _split_depth0_eq_or_ne(norm)
    if eq_ne is not None:
        op, lhs, rhs = eq_ne
        nl = _normalize_ret_prop(lhs, allow_type_ascriptions=True)
        nr = _normalize_ret_prop(rhs, allow_type_ascriptions=True)
        n_l_nat = _eval_nat_expr(nl, _depth + 1)
        if n_l_nat is None:
            n_l_nat = _eval_collection_len_expr(nl)
        n_r_nat = _eval_nat_expr(nr, _depth + 1)
        if n_r_nat is None:
            n_r_nat = _eval_collection_len_expr(nr)
        b_l = _eval_bool_expr(nl, _depth + 1)
        b_r = _eval_bool_expr(nr, _depth + 1)
        l_prop_true = _is_vacuous_true_prop(nl, _depth + 1) or _is_concrete_nat_ne_true(nl, _depth + 1)
        l_prop_false = _is_uninhabited_type(nl, _depth + 1)
        r_prop_true = _is_vacuous_true_prop(nr, _depth + 1) or _is_concrete_nat_ne_true(nr, _depth + 1)
        r_prop_false = _is_uninhabited_type(nr, _depth + 1)
        if op in ("=", "≍"):
            if nl == nr or (n_l_nat is not None and n_r_nat is not None and n_l_nat == n_r_nat):
                return True
            if b_l is not None and b_r is not None and b_l == b_r:
                return True
            if (l_prop_true and r_prop_true) or (l_prop_false and r_prop_false):
                return True
            for p_side, t_side in ((nl, nr), (nr, nl)):
                dec = _unwrap_decide(p_side)
                if dec is not None:
                    t_bool = _eval_bool_expr(t_side, _depth + 1)
                    if t_bool is False:
                        return _is_uninhabited_type(dec, _depth + 1)
                    if t_bool is True:
                        return _is_vacuous_true_prop(dec, _depth + 1) or _is_concrete_nat_ne_true(
                            dec, _depth + 1
                        )
        else:  # op == "≠"
            if {nl, nr} == {"true", "false"}:
                return True
            if b_l is not None and b_r is not None and b_l != b_r:
                return True
            if (l_prop_true and r_prop_false) or (l_prop_false and r_prop_true):
                return True
            for p_side, t_side in ((nl, nr), (nr, nl)):
                dec = _unwrap_decide(p_side)
                if dec is not None:
                    t_bool = _eval_bool_expr(t_side, _depth + 1)
                    if t_bool is True:
                        return _is_uninhabited_type(dec, _depth + 1)
                    if t_bool is False:
                        return _is_vacuous_true_prop(dec, _depth + 1) or _is_concrete_nat_ne_true(
                            dec, _depth + 1
                        )

    order = _split_depth0_order(norm)
    if order is not None:
        op, lhs, rhs = order
        lv = _eval_nat_expr(lhs, _depth + 1)
        rv = _eval_nat_expr(rhs, _depth + 1)
        if lv is not None and rv is not None:
            if op == "<":
                return lv < rv
            if op == "≤":
                return lv <= rv
            if op == ">":
                return lv > rv
            if op == "≥":
                return lv >= rv

    unary_lift = _split_unary_type_app(norm, ("PLift", "ULift", "Nonempty", "Squash"))
    if unary_lift is not None:
        if unary_lift[0] in ("Nonempty", "Squash"):
            return _is_known_inhabited_type(unary_lift[1], _depth + 1)
        return _is_vacuous_true_prop(unary_lift[1], _depth + 1)
    return False


def _find_matching_bracket(text: str, open_idx: int) -> int | None:
    open_ch = text[open_idx]
    close_ch = _BRACKET_PAIRS.get(open_ch)
    if close_ch is None:
        return None
    depth = 0
    i = open_idx
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "«":
            close = text.find("»", i + 1)
            if close == -1:
                return None
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth -= 1
            if depth == 0:
                return i if ch == close_ch else None
        i += 1
    return None


def _extract_pre_colon_binders(header_sig: str, has_ret_type: bool) -> list[tuple[str, str]]:
    """
    Extract individual `(open_bracket, inner_text)` binders from `header_sig` before the
    top-level `:` of `ret_type` (skipping `@[...]` attributes and `«...»` identifiers).
    """
    pre = header_sig
    if has_ret_type:
        depth = 0
        i = 0
        n = len(header_sig)
        while i < n:
            ch = header_sig[i]
            if ch == "«":
                close = header_sig.find("»", i + 1)
                if close == -1:
                    break
                i = close + 1
                continue
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":":
                pre = header_sig[:i]
                break
            i += 1
    elif _has_depth0_colon(pre):
        return []

    binders: list[tuple[str, str]] = []
    i = 0
    n = len(pre)
    while i < n:
        ch = pre[i]
        if ch == "«":
            close = pre.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if pre[i : i + 2] == "@[":
            close = _find_matching_bracket(pre, i + 1)
            if close is None:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            close = _find_matching_bracket(pre, i)
            if close is None:
                break
            binders.append((ch, pre[i + 1 : close]))
            i = close + 1
            continue
        i += 1
    return binders


def _strip_binder_default(type_text: str) -> str:
    """Strip trailing depth-0 `:= ...` default value from a binder's type annotation, ignoring `:=` inside `let`/`have`."""
    depth = 0
    i = 0
    n = len(type_text)
    let_stack: list[str] = []
    while i < n:
        ch = type_text[i]
        if ch == "«":
            close = type_text.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            left_ok = i == 0 or (
                not _is_lean_ident_prefix_char(type_text[i - 1]) and type_text[i - 1] != "."
            )
            if left_ok and _LET_HAVE_KW_RE.match(type_text[i:]):
                let_stack.append("await_assign")
            elif ch == ";":
                if let_stack and let_stack[-1] == "in_rhs":
                    let_stack.pop()
            elif type_text[i : i + 2] == ":=":
                if let_stack and let_stack[-1] == "await_assign":
                    let_stack[-1] = "in_rhs"
                    i += 2
                    continue
                return type_text[:i].strip()
        i += 1
    return type_text.strip()


def _binder_type_part(kind: str, inner: str) -> str | None:
    """Extract type annotation from a binder `(h : T)` / `{h : T}` / `⦃h : T⦄` / `[T]`, or None."""
    depth = 0
    colon_idx: int | None = None
    i = 0
    n = len(inner)
    while i < n:
        ch = inner[i]
        if ch == "«":
            close = inner.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and inner[i : i + 2] != ":=":
            colon_idx = i
            break
        i += 1

    if colon_idx is not None:
        lhs_names = inner[:colon_idx].strip()
        if not lhs_names or _BINDER_DISALLOWED_LHS_RE.search(lhs_names):
            return None
        return _strip_binder_default(inner[colon_idx + 1 :])
    if kind == "[":
        return inner.strip()
    return None


def _binder_has_uninhabited_type(kind: str, inner: str, _depth: int = 0) -> bool:
    """Return True if a Lean binder `(h : T)` / `{h : T}` / `⦃h : T⦄` / `[T]` has an uninhabited type."""
    type_part = _binder_type_part(kind, inner)
    return _is_uninhabited_type(type_part, _depth + 1) if type_part else False


def _forall_binder_span_has_uninhabited_type(span: str, _depth: int = 0) -> bool:
    """Check whether a `∀ ... ,` or Pi-arrow binder span binds an uninhabited hypothesis."""
    if _depth > 8:
        return False
    binders = _extract_pre_colon_binders(span, has_ret_type=False)
    if binders:
        return any(_binder_has_uninhabited_type(k, inner, _depth + 1) for k, inner in binders)
    return _binder_has_uninhabited_type("(", span, _depth + 1)


def _find_top_level_arrow(cur: str) -> tuple[int, int] | None:
    """
    Find first top-level `→` or `->` in `cur` outside brackets and `«...»`, respecting
    Lean 4 precedence (`↔`/`<->` prec 20 < `→`/`->` prec 25, and `<|` prec 10 / open-right binders).
    """
    if len(_split_depth0_connective(cur, ("↔", "<->"))) > 1:
        return None
    depth = 0
    idx = 0
    n = len(cur)
    while idx < n:
        ch = cur[idx]
        if ch == "«":
            close = cur.find("»", idx + 1)
            if close == -1:
                break
            idx = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            if _starts_quantifier_or_binder_at(cur, idx):
                return None
            if cur[idx : idx + 3] == "<->":
                idx += 3
                continue
            if ch == "→":
                return (idx, 1)
            if cur[idx : idx + 2] == "->":
                return (idx, 2)
        idx += 1
    return None


def _peel_forall_and_implications(
    ret_type: str, *, stop_on_uninhabited: bool = True
) -> tuple[bool, bool, str]:
    """
    Peel top-level `∀`/`forall` binders and `→`/`->` premises in `ret_type`.
    Returns `(saw_uninhabited_hyp, saw_implication, normalized_conclusion)`.
    """
    cur = _normalize_ret_prop(ret_type)
    if not cur:
        return (False, False, "")

    saw_implication = False
    saw_uninhabited = False
    while True:
        cur = _normalize_ret_prop(cur)
        forall_pair = _peel_leading_forall(cur)
        if forall_pair is not None:
            span, body = forall_pair
            if _forall_binder_span_has_uninhabited_type(span):
                saw_uninhabited = True
                if stop_on_uninhabited:
                    return (True, saw_implication, "")
            cur = body
            continue

        arrow = _find_top_level_arrow(cur)
        if arrow is not None:
            arrow_idx, arrow_len = arrow
            premise = cur[:arrow_idx].strip()
            if _is_uninhabited_type(premise) or _forall_binder_span_has_uninhabited_type(premise):
                saw_uninhabited = True
                saw_implication = True
                if stop_on_uninhabited:
                    return (True, True, "")
            saw_implication = True
            cur = cur[arrow_idx + arrow_len :].strip()
            continue
        break

    return (saw_uninhabited, saw_implication, _normalize_ret_prop(cur))


def _has_false_or_vacuous_hypothesis(
    header_sig: str, ret_type: str | None = None
) -> bool:
    """
    Return True if `header_sig` (pre-`:` binders) or `ret_type` (`∀` binders / `→` premises)
    assumes an uninhabited hypothesis (`False`, `¬ True`, `Not True`, `Empty`, `PEmpty`,
    `∀ _ : Nat, False`, `And False True`, etc.).
    """
    for kind, inner in _extract_pre_colon_binders(header_sig, has_ret_type=(ret_type is not None)):
        if _binder_has_uninhabited_type(kind, inner):
            return True
    if ret_type is None:
        return False
    saw_uninhabited, _, _ = _peel_forall_and_implications(ret_type)
    return saw_uninhabited


def _split_top_level_decl_header_and_body(
    decl_text: str,
) -> tuple[str, str | None, str | None]:
    """
    Given stripped Lean declaration text starting at attributes/modifiers + `theorem|lemma|example|def`,
    find the top-level `:` (at depth 0 of `()`, `{}`, `[]`, `⦃⦄`, outside `«...»`) and the
    declaration body delimiter (`:= ...` or pattern-matching `| ... => ...`), properly ignoring
    depth-0 local `let`/`have`/`letI`/`haveI` `:=` bindings (including newline-terminated `let`s)
    and `match`/`fun`/`λ` pattern arms inside active `let` RHSs.
    Returns `(header_signature, return_type, proof_or_body)`.
    """
    depth = 0
    colon_idx: int | None = None
    i = 0
    n = len(decl_text)
    let_stack: list[dict[str, Any]] = []
    top_in_match = False
    top_if_stack: list[str] = []
    top_in_match_if_depth: int | None = None
    last_nl = -1

    while i < n:
        ch = decl_text[i]
        if ch == "«":
            close = decl_text.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "\n":
                if colon_idx is not None and let_stack:
                    # Find next non-empty line ahead
                    scan_pos = i + 1
                    nxt_line = ""
                    while scan_pos < n:
                        le = decl_text.find("\n", scan_pos)
                        if le == -1:
                            le = n
                        cand = decl_text[scan_pos:le]
                        if cand.strip():
                            nxt_line = cand
                            break
                        scan_pos = le + 1
                    if nxt_line:
                        nxt_indent = len(nxt_line) - len(nxt_line.lstrip(" \t"))
                        nxt_stripped = nxt_line.lstrip(" \t\r")
                        popped_inner = False
                        while let_stack and let_stack[-1]["state"] == "in_rhs":
                            top = let_stack[-1]
                            if popped_inner:
                                # Inner `let` just transitioned into its body on this line; outer `let` continues
                                if top["rhs_multiline"] is None:
                                    top["rhs_multiline"] = True
                                    top["rhs_block_indent"] = nxt_indent
                                top["cur_frag_start"] = i + 1
                                break
                            if top["rhs_multiline"] is None:
                                first_frag = decl_text[top["rhs_start"] : i].strip()
                                incomplete = (
                                    not first_frag
                                    or any(first_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS)
                                    or bool(_LINE_END_INCOMPLETE_KWS.search(first_frag))
                                )
                                if incomplete:
                                    top["rhs_multiline"] = True
                                    top["rhs_block_indent"] = nxt_indent
                                    top["cur_frag_start"] = i + 1
                                    break
                                top["rhs_multiline"] = False

                            is_cont = bool(_LINE_START_CONTINUATION_RE.match(nxt_stripped))
                            is_match_arm = bool(
                                top["in_match"]
                                and nxt_stripped.startswith("|")
                                and not nxt_stripped.startswith(("||", "|>"))
                            )
                            prev_frag = decl_text[top["cur_frag_start"] : i].strip()
                            prev_complete = bool(
                                prev_frag
                                and not any(prev_frag.endswith(tok) for tok in _LINE_END_INCOMPLETE_TOKENS)
                                and not _LINE_END_INCOMPLETE_KWS.search(prev_frag)
                            )
                            if not top["rhs_multiline"]:
                                if not prev_complete or is_cont or is_match_arm:
                                    top["rhs_multiline"] = True
                                    top["rhs_block_indent"] = nxt_indent
                                    top["cur_frag_start"] = i + 1
                                    break
                                let_stack.pop()
                                popped_inner = True
                                continue

                            # rhs_multiline is True
                            rbi = top["rhs_block_indent"]
                            should_pop = False
                            if (
                                prev_complete
                                and not is_cont
                                and not is_match_arm
                                and rbi is not None
                            ):
                                if top["in_match"]:
                                    should_pop = nxt_indent <= rbi
                                else:
                                    should_pop = nxt_indent < rbi or (
                                        nxt_indent <= rbi and nxt_indent <= top["let_col"]
                                    )
                            if should_pop:
                                let_stack.pop()
                                popped_inner = True
                                continue
                            top["cur_frag_start"] = i + 1
                            break
                last_nl = i
                i += 1
                continue

            if colon_idx is not None:
                left_ok = i == 0 or (
                    not _is_lean_ident_prefix_char(decl_text[i - 1])
                    and decl_text[i - 1] != "."
                )
                if left_ok and _LET_HAVE_KW_RE.match(decl_text[i:]):
                    let_col = i - last_nl - 1
                    let_stack.append(
                        {
                            "state": "await_assign",
                            "in_match": False,
                            "let_col": let_col,
                            "rhs_start": None,
                            "cur_frag_start": None,
                            "rhs_multiline": None,
                            "rhs_block_indent": None,
                        }
                    )
                elif left_ok and not let_stack and re.match(r"^if(?![A-Za-z0-9_'])", decl_text[i:]):
                    top_if_stack.append("cond")
                elif left_ok and not let_stack and re.match(r"^then(?![A-Za-z0-9_'])", decl_text[i:]):
                    if top_if_stack and top_if_stack[-1] == "cond":
                        if top_in_match and top_in_match_if_depth == len(top_if_stack):
                            top_in_match = False
                            top_in_match_if_depth = None
                        top_if_stack[-1] = "then"
                elif left_ok and not let_stack and re.match(r"^else(?![A-Za-z0-9_'])", decl_text[i:]):
                    if top_if_stack and top_if_stack[-1] == "then":
                        if top_in_match and top_in_match_if_depth == len(top_if_stack):
                            top_in_match = False
                            top_in_match_if_depth = None
                        top_if_stack.pop()
                elif left_ok and (
                    ch == "λ" or _MATCH_OR_FUN_KW_RE.match(decl_text[i:])
                ):
                    if let_stack:
                        let_stack[-1]["in_match"] = True
                    else:
                        top_in_match = True
                        top_in_match_if_depth = len(top_if_stack)
                elif ch == ";":
                    if let_stack and let_stack[-1]["state"] == "in_rhs":
                        let_stack.pop()
                    elif not let_stack:
                        top_in_match = False
                        top_in_match_if_depth = None
                elif decl_text[i : i + 2] in ("<|", "|>", "||"):
                    i += 2
                    continue
                elif decl_text[i : i + 2] == ":=":
                    if let_stack and let_stack[-1]["state"] == "await_assign":
                        let_stack[-1]["state"] = "in_rhs"
                        let_stack[-1]["rhs_start"] = i + 2
                        let_stack[-1]["cur_frag_start"] = i + 2
                        i += 2
                        continue
                    header_sig = decl_text[:i]
                    ret_type = decl_text[colon_idx + 1 : i].strip()
                    return (header_sig, ret_type, decl_text[i + 2 :])
                elif ch == "|":
                    if let_stack and let_stack[-1]["state"] == "await_assign":
                        let_stack[-1]["state"] = "in_rhs"
                        let_stack[-1]["in_match"] = True
                        let_stack[-1]["rhs_start"] = i
                        let_stack[-1]["cur_frag_start"] = i
                    else:
                        any_in_match = top_in_match or any(
                            bool(entry["in_match"]) for entry in let_stack
                        )
                        if not any_in_match:
                            header_sig = decl_text[:i]
                            ret_type = decl_text[colon_idx + 1 : i].strip()
                            return (header_sig, ret_type, decl_text[i:])
            else:
                if decl_text[i : i + 2] == ":=":
                    return (decl_text[:i], None, decl_text[i + 2 :])
                if ch == ":":
                    colon_idx = i
        elif ch == "\n":
            last_nl = i
        i += 1

    if colon_idx is not None:
        return (decl_text, decl_text[colon_idx + 1 :].strip(), None)
    return (decl_text, None, None)


def _split_top_level_decl_type_and_body(decl_text: str) -> tuple[str | None, str | None]:
    """
    Given stripped Lean declaration text starting at `theorem|lemma|example|def`,
    find the top-level `:` (at depth 0 of `()`, `{}`, `[]`, `⦃⦄`) and declaration body,
    returning `(return_type, proof_or_body)`.
    """
    _, ret_type, body = _split_top_level_decl_header_and_body(decl_text)
    return (ret_type, body)


def _extract_nearby_decl_slice(
    stripped: str, tag_line: int, min_offset: int | None = None
) -> tuple[str | None, str]:
    """
    Starting strictly after the tagged comment (via `min_offset` when provided, otherwise
    at `tag_line`) in comment-stripped source, locate the next Lean declaration
    (`theorem`, `lemma`, `example`, `def`, `instance`) with optional attributes/modifiers and
    return `(decl_name, slice_text)` extending until the following top-level declaration.
    """
    if min_offset is not None:
        if min_offset < 0 or min_offset > len(stripped):
            return (None, "")
        start_offset = min_offset
    else:
        lines = stripped.splitlines(keepends=True)
        if tag_line < 1 or tag_line > len(lines):
            return (None, "")
        start_offset = sum(len(l) for l in lines[: tag_line - 1])
    tail = stripped[start_offset:]

    decl_re = re.compile(
        rf"{_DECL_BOUNDARY_RE}{_DECL_MODIFIERS_RE}"
        rf"(theorem|lemma|example|def|instance)\b(?:\s+({_DECL_NAME_RE}))?"
    )
    matches = _iter_top_level_decl_matches(tail, decl_re, kw_group=1)
    if not matches:
        return (None, "")
    m = matches[0]
    decl_name = tail[m.start(2) : m.end(2)] if m.group(2) is not None else None
    decl_start = m.start()
    end_pos = matches[1].start() if len(matches) > 1 else min(len(tail), decl_start + 4000)
    return (decl_name, tail[decl_start:end_pos])


def _reduces_to_literal_true(expr: str, _depth: int = 0) -> bool:
    """Return True if `expr` is literally `True` or an `if`/`dite`/`match` reducing directly to `True`."""
    if _depth > 8:
        return False
    norm = _normalize_ret_prop(expr)
    if norm == "True":
        return True
    match_res = _split_top_level_match(norm)
    if match_res is not None:
        scrut, arms = match_res
        sel = _select_match_arm_rhss(scrut, arms)
        return bool(sel) and all(_reduces_to_literal_true(r, _depth + 1) for r in sel)
    ite = _split_top_level_ite(norm)
    if ite is not None:
        cond, t_branch, e_branch = ite
        c_val = _eval_cond_truth(cond, _depth + 1)
        if c_val is True:
            return _reduces_to_literal_true(t_branch, _depth + 1)
        if c_val is False:
            return _reduces_to_literal_true(e_branch, _depth + 1)
        return _reduces_to_literal_true(t_branch, _depth + 1) and _reduces_to_literal_true(
            e_branch, _depth + 1
        )
    ex = _peel_one_exists(norm, _depth + 1)
    if ex is not None:
        uninhab, body, all_inhab = ex
        if not uninhab and all_inhab and _reduces_to_literal_true(body, _depth + 1):
            return True
    _, _, conclusion = _peel_forall_and_implications(norm, stop_on_uninhabited=False)
    if conclusion and conclusion != norm:
        return _reduces_to_literal_true(conclusion, _depth + 1)
    return False


def _is_vacuous_true_ret_type(ret_type: str) -> bool:
    """Return True if `ret_type` (or its peeled `∀`/`→` conclusion) is literally `True` (or `if`/`match` reducing to `True`)."""
    if _reduces_to_literal_true(ret_type):
        return True
    _, _, conclusion = _peel_forall_and_implications(ret_type, stop_on_uninhabited=False)
    return _reduces_to_literal_true(conclusion)


def _is_vacuous_true_decl(decl_slice: str) -> bool:
    if not decl_slice:
        return False
    ret_type, body = _split_top_level_decl_type_and_body(decl_slice)
    if ret_type is None or body is None:
        return False
    return _is_vacuous_true_ret_type(ret_type)


def _has_depth0_term_comparison_op(expr: str, _depth: int = 0) -> bool:
    """
    Return True iff `expr` is a Prop-level comparison/negation/decide term at depth 0
    (ignoring operators nested inside `{...}`, `(...)`, `[...]`, `if` condition, or `fun`/`λ` bodies,
    and treating standalone depth-0 center-dot `·` sections as anonymous function terms).
    """
    if _depth > 8:
        return False
    s = _normalize_ret_prop(expr, allow_type_ascriptions=True)
    if not s or _has_depth0_center_dot(s):
        return False
    if _split_depth0_eq_or_ne(s) is not None:
        return True
    if _split_depth0_order(s) is not None:
        return True
    if _split_prefix_binary_app(
        s,
        ("Eq", "Ne", "HEq", "LT.lt", "LE.le", "GT.gt", "GE.ge", "BEq.beq", "bne", "Bool.beq", "Bool.and", "Bool.or", "Nat.beq", "Nat.ble", "Nat.blt"),
    ) is not None:
        return True
    if _split_unary_type_app(s, ("Bool.not", "not")) is not None:
        return True
    if _split_depth0_bool_op(s, ("==", "!=", "&&", "||"), unique=False) is not None:
        return True
    if _unwrap_decide(s) is not None or _strip_neg_prefix(s) is not None:
        return True

    ite = _split_top_level_ite(s)
    if ite is not None:
        _, tb, eb = ite
        return _has_depth0_term_comparison_op(tb, _depth + 1) or _has_depth0_term_comparison_op(
            eb, _depth + 1
        )

    match_res = _split_top_level_match(s)
    if match_res is not None:
        scrut, arms = match_res
        return any(
            _has_depth0_term_comparison_op(r, _depth + 1)
            for r in _select_match_arm_rhss(scrut, arms)
        )

    depth = 0
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "«":
            close = s.find("»", i + 1)
            if close == -1:
                break
            i = close + 1
            continue
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if _starts_quantifier_or_binder_at(s, i):
                break
            if s[i : i + 3] == "<->":
                i += 3
                continue
            if s[i : i + 2] in ("->", "=>", ":=", "|>", "<|"):
                i += 2
                continue
            if s[i : i + 2] in ("<=", ">=", "==", "!=", "&&", "||"):
                return True
            if ch in ("=", "≠", "<", ">", "≤", "≥", "≍", "¬"):
                return True
            left_ok = i == 0 or (not _is_lean_ident_prefix_char(s[i - 1]) and s[i - 1] != ".")
            if left_ok and ch == "!" and s[i : i + 2] != "!=":
                return True
            if left_ok and re.match(
                r"^(?:Eq|Ne|HEq|Not|BEq\.beq|bne|Bool\.not|Bool\.beq|Bool\.and|Bool\.or|Nat\.beq|Nat\.ble|Nat\.blt|not|LT\.lt|LE\.le|GT\.gt|GE\.ge)(?![A-Za-z0-9_'.])",
                s[i:],
            ):
                return True
        i += 1
    return False


def _is_genuine_cardinality_term(expr: str) -> bool:
    """
    Return True iff `expr` is a genuine cardinality expression (e.g. `Fintype.card D`,
    `Nat.card D`, `Finset.card s`, `List.length xs`, `<recv>.card`, `<recv>.length`,
    `<recv>.size`) whose carrier is NOT known uninhabited, empty/singleton literal,
    or trivial singleton, with NO surrounding arithmetic (`+ 2`) or bare variable (`card`).
    """
    t = _strip_nat_ascription(_normalize_ret_prop(expr, allow_type_ascriptions=True))
    if not t:
        return False
    if _split_depth0_arith(t, ("+", "-", "*", "/", "%")) is not None:
        return False

    has_at = t.startswith("@")
    t_no_at = t[1:].strip() if has_at else t
    t_core = _ROOT_PREFIX_RE.sub("", t_no_at).strip()

    typeclass_inst_heads = {
        "Fintype.card",
        "Nat.card",
        "Finset.card",
        "Multiset.card",
    }
    collection_heads = {
        "List.length",
        "Array.size",
        "Vector.size",
    }
    card_heads = (
        "Fintype.card",
        "Nat.card",
        "Finset.card",
        "Multiset.card",
        "List.length",
        "Array.size",
        "Vector.size",
    )
    for head in card_heads:
        segs = head.split(".")
        pat = r"\s*\.\s*".join(rf"(?:«{re.escape(seg)}»|{re.escape(seg)})" for seg in segs)
        m = re.match(rf"^(?:{pat})(?![A-Za-z0-9_'.])", t_core)
        if m:
            rest = t_core[m.end() :]
            if not rest or not rest[0].isspace():
                return False
            raw_args = _collect_head_app_args(rest)
            if not raw_args:
                return False
            carrier: str | None = None
            if has_at:
                if head in collection_heads:
                    carrier = _unwrap_named_arg(raw_args[-1])
                elif head == "Fintype.card" and len(raw_args) >= 2:
                    carrier = _unwrap_named_arg(raw_args[0])
                else:
                    carrier = _unwrap_named_arg(raw_args[0])
            else:
                skip_named = {"α", "n", "inst", "self"} if head in collection_heads else {"inst", "self"}
                for idx_r, raw in enumerate(raw_args):
                    if raw.startswith("\u2983"):
                        continue
                    if raw.startswith("[") and head in typeclass_inst_heads:
                        continue
                    if raw.startswith("{"):
                        if _split_subtype_or_sigma(raw) is None:
                            if head in typeclass_inst_heads or idx_r + 1 < len(raw_args) or ":=" in raw:
                                continue
                    parsed = _parse_named_arg(raw)
                    if parsed is not None:
                        k, v = parsed
                        if k in skip_named:
                            continue
                        carrier = v
                        break
                    carrier = raw
                    break
            if not carrier:
                return False
            if head in collection_heads:
                lit_len = _eval_literal_collection_len(carrier)
                if lit_len is not None and lit_len <= 1:
                    return False
            if _is_uninhabited_type(carrier):
                return False
            c_norm = _normalize_ret_prop(carrier, allow_type_ascriptions=True)
            if c_norm in {"Unit", "PUnit", "True"}:
                return False
            fin_u = _split_unary_type_app(c_norm, ("Fin",))
            if fin_u is not None:
                kv = _eval_nat_expr(fin_u[1])
                if kv is not None and kv <= 1:
                    return False
            sig = _split_subtype_or_sigma(c_norm)
            if sig is not None and sig[0] == "Subtype" and sig[1]:
                dom_norm = _normalize_ret_prop(sig[1], allow_type_ascriptions=True)
                if dom_norm in {"Unit", "PUnit", "True"}:
                    return False
                dom_fin = _split_unary_type_app(dom_norm, ("Fin",))
                if dom_fin is not None:
                    dkv = _eval_nat_expr(dom_fin[1])
                    if dkv is not None and dkv <= 1:
                        return False
            return True

    # Dot-projection method call: `<receiver>.card` / `<receiver>.length` / `<receiver>.size`
    res = _read_one_lean_term_arg(t_core, 0)
    if res is not None and not t_core[res[1] :].strip():
        atom = res[0]
        for suffix in (".card", ".length", ".size"):
            if atom.endswith(suffix) and len(atom) > len(suffix):
                recv = atom[: -len(suffix)].strip()
                if not recv:
                    return False
                if suffix in (".length", ".size"):
                    lit_len = _eval_literal_collection_len(recv)
                    if lit_len is not None and lit_len <= 1:
                        return False
                if not _is_uninhabited_type(recv):
                    return True
    return False


def _is_strict_cardinality_gt_one(expr: str) -> bool:
    """Return True iff `expr` structurally compares a genuine cardinality term to `> 1` / `>= 2` (or `1 <` / `2 <=`)."""
    order = _split_depth0_order(expr)
    if order is None:
        return False
    op, lhs, rhs = order
    if op in (">", "≥"):
        if _is_genuine_cardinality_term(lhs):
            bound = _eval_nat_expr(rhs)
            if bound is not None and ((op == ">" and bound >= 1) or (op == "≥" and bound >= 2)):
                lit_len = _eval_collection_len_expr(lhs)
                if lit_len is not None:
                    return (lit_len > bound) if op == ">" else (lit_len >= bound)
                return True
    elif op in ("<", "≤"):
        if _is_genuine_cardinality_term(rhs):
            bound = _eval_nat_expr(lhs)
            if bound is not None and ((op == "<" and bound >= 1) or (op == "≤" and bound >= 2)):
                lit_len = _eval_collection_len_expr(rhs)
                if lit_len is not None:
                    return (bound < lit_len) if op == "<" else (bound <= lit_len)
                return True
    return False


def _witness_conclusion_flags(
    target_text: str,
    distinct_re: re.Pattern[str] | None = None,
    card_re: re.Pattern[str] | None = None,
    _depth: int = 0,
) -> tuple[bool, bool]:
    """
    Connective-aware structural check for `(has_distinctness, has_cardinality)` on a witness conclusion:
      - Peels `∃` / `Exists` and `∀` / `→` binders while rejecting uninhabited binders/premises.
      - Evaluates `if`/`dite`/`match` branches (`cond`/`scrut` truthiness or all reachable branches).
      - Rejects depth-0 `↔` / `<->` / `Iff` and outer negations (`¬`, `Not`, `Not <|`, `Not $`, `«Not»`).
      - Splits depth-0 `∨` / `\\/` / `Or` and requires EVERY disjunct to satisfy `(d or c)`.
      - Splits depth-0 `∧` / `/\\` / `And`, rejecting any uninhabited conjunct and otherwise taking `any`.
      - Accepts `≠`/`Ne` only when sides are distinct, non-vacuous, non-uninhabited, not `decide ...`,
        and contain NO depth-0 Prop-comparison operators (`=`, `≠`, `<`, `>`, `≤`, `≥`, `≍`, `¬`).
      - Accepts cardinality strictly via `_is_strict_cardinality_gt_one` (zero raw regex fallbacks).
    """
    _ = distinct_re, card_re
    if _depth > 16:
        return (False, False)
    cur = _normalize_ret_prop(target_text)
    if not cur:
        return (False, False)

    while True:
        cur = _normalize_ret_prop(cur)
        if not cur:
            return (False, False)
        if _is_vacuous_true_prop(cur) or _is_uninhabited_type(cur):
            return (False, False)

        ex = _peel_one_exists(cur)
        if ex is not None:
            uninhab, body, _ = ex
            if uninhab or not body:
                return (False, False)
            cur = body
            continue

        saw_uninhab, _, peeled = _peel_forall_and_implications(cur)
        if saw_uninhab or not peeled:
            return (False, False)
        if peeled != cur:
            cur = peeled
            continue
        break

    if _is_vacuous_true_prop(cur) or _is_uninhabited_type(cur):
        return (False, False)

    match_res = _split_top_level_match(cur)
    if match_res is not None:
        scrut, arms = match_res
        sel = _select_match_arm_rhss(scrut, arms)
        if not sel:
            return (False, False)
        parts = [_witness_conclusion_flags(r, None, None, _depth + 1) for r in sel]
        return (all(d or c for d, c in parts), all(c for _, c in parts))

    ite = _split_top_level_ite(cur)
    if ite is not None:
        cond, t_branch, e_branch = ite
        c_val = _eval_cond_truth(cond)
        if c_val is True:
            return _witness_conclusion_flags(t_branch, None, None, _depth + 1)
        if c_val is False:
            return _witness_conclusion_flags(e_branch, None, None, _depth + 1)
        td, tc = _witness_conclusion_flags(t_branch, None, None, _depth + 1)
        ed, ec = _witness_conclusion_flags(e_branch, None, None, _depth + 1)
        return ((td or tc) and (ed or ec), tc and ec)

    if len(_split_depth0_connective(cur, ("↔", "<->"))) > 1:
        return (False, False)

    disjuncts = _split_depth0_connective(cur, ("∨", "\\/"))
    if len(disjuncts) > 1:
        parts = [
            _witness_conclusion_flags(d, None, None, _depth + 1)
            for d in disjuncts
        ]
        return (
            all(d or c for d, c in parts),
            all(c for _, c in parts),
        )

    conjuncts = _split_depth0_connective(cur, ("∧", "/\\"))
    if len(conjuncts) > 1:
        if any(_is_uninhabited_type(c_part) for c_part in conjuncts):
            return (False, False)
        parts = [
            _witness_conclusion_flags(c_part, None, None, _depth + 1)
            for c_part in conjuncts
        ]
        return (
            any(d for d, _ in parts),
            any(c for _, c in parts),
        )

    prefix_conn = _split_prefix_binary_app(cur, ("Or", "And", "Iff"))
    if prefix_conn is not None:
        head, lhs, rhs = prefix_conn
        if head == "Iff":
            return (False, False)
        if head == "Or":
            ld, lc = _witness_conclusion_flags(lhs, None, None, _depth + 1)
            rd, rc = _witness_conclusion_flags(rhs, None, None, _depth + 1)
            return ((ld or lc) and (rd or rc), lc and rc)
        if _is_uninhabited_type(lhs) or _is_uninhabited_type(rhs):
            return (False, False)
        ld, lc = _witness_conclusion_flags(lhs, None, None, _depth + 1)
        rd, rc = _witness_conclusion_flags(rhs, None, None, _depth + 1)
        return (ld or rd, lc or rc)

    if _strip_neg_prefix(cur) is not None or _NEG_PREFIX_RE.match(cur):
        return (False, False)

    eq_ne = _split_depth0_eq_or_ne(cur)
    if eq_ne is not None:
        op, lhs, rhs = eq_ne
        if op != "≠":
            return (False, False)
        nl = _normalize_ret_prop(lhs, allow_type_ascriptions=True)
        nr = _normalize_ret_prop(rhs, allow_type_ascriptions=True)
        if nl == nr:
            return (False, False)
        n_l_nat = _eval_nat_expr(nl)
        n_r_nat = _eval_nat_expr(nr)
        if n_l_nat is not None and n_r_nat is not None and n_l_nat == n_r_nat:
            return (False, False)
        if _eval_bool_expr(nl) is not None and _eval_bool_expr(nr) is not None:
            return (False, False)
        if _is_vacuous_true_prop(nl) or _is_uninhabited_type(nl):
            return (False, False)
        if _is_vacuous_true_prop(nr) or _is_uninhabited_type(nr):
            return (False, False)
        if _unwrap_decide(nl) is not None or _unwrap_decide(nr) is not None:
            return (False, False)
        if _has_depth0_term_comparison_op(nl) or _has_depth0_term_comparison_op(nr):
            return (False, False)
        return (True, False)

    if _is_strict_cardinality_gt_one(cur):
        return (False, True)
    return (False, False)


def parse_non_trivial_witness_tags(src: str) -> list[dict[str, Any]]:
    """
    Extract `@non_trivial_witness` annotations and inspect the nearby declaration return type
    (falling back to header signature only if unannotated) for explicit distinctness (`≠` / `Ne`)
    or strict cardinality (`> 1` / `>= 2`), rejecting vacuous `True` or uninhabited hypotheses.
    """
    stripped, _ = _scan_lean_with_comments(src)
    tags: list[dict[str, Any]] = []

    for line_no, end_off, seg in _iter_tag_segments_with_pos(src, "non_trivial_witness"):
        decl_name, decl_slice = _extract_nearby_decl_slice(stripped, line_no, min_offset=end_off)
        header_sig, ret_type, _ = (
            _split_top_level_decl_header_and_body(decl_slice)
            if decl_slice
            else ("", None, None)
        )
        is_vacuous = _is_vacuous_true_decl(decl_slice) if decl_slice else False
        has_false_hyp = (
            _has_false_or_vacuous_hypothesis(header_sig, ret_type)
            if decl_slice
            else False
        )
        has_distinct = False
        has_card = False
        if decl_slice and not is_vacuous and not has_false_hyp:
            if ret_type is not None:
                saw_uninhab, _, conclusion = _peel_forall_and_implications(ret_type)
                if not saw_uninhab and conclusion:
                    has_distinct, has_card = _witness_conclusion_flags(conclusion)
            elif header_sig:
                has_distinct, has_card = _witness_conclusion_flags(header_sig)

        attrs: dict[str, str] = {}
        for k, v in re.findall(r'(\w+)\s*=\s*(\[[^\]]*\]|"[^"]*"|[^\s]+)', seg):
            attrs[k] = v.strip('"')

        tags.append(
            {
                "line": line_no,
                "raw_tag": seg,
                "attrs": attrs,
                "declaration_name": decl_name,
                "header_sig": header_sig,
                "ret_type": ret_type,
                "has_false_hypothesis": has_false_hyp,
                "has_distinctness": has_distinct or has_card,
                "has_cardinality": has_card,
                "is_vacuous_true": is_vacuous,
            }
        )
    return tags


def _is_simple_prop_forall_negation(ret_type: str) -> bool:
    """
    Match `∀ (M : Prop), ¬ M` / `forall (M : Prop), Not M` (preserving positive control
    `MUT-FORALL-PROP` in `T1-F15-02` where a single universally quantified `Prop` variable
    is negated via `¬`/`Not` rather than `→ False`).
    """
    norm = _normalize_ret_prop(ret_type)
    forall_pair = _peel_leading_forall(norm)
    if forall_pair is None:
        return False
    span, body = forall_pair
    typed = _extract_typed_binders(span)
    if len(typed) != 1:
        return False
    bvar, btype = typed[0]
    if _normalize_ret_prop(btype, allow_type_ascriptions=True) != "Prop":
        return False
    neg_inner = _strip_neg_prefix(_normalize_ret_prop(body))
    if neg_inner is None:
        return False
    return _canonicalize_simple_atom(_unwrap_outer_parens(neg_inner)) == bvar


def _has_non_vacuous_mutant_negation(ret_type: str) -> bool:
    """
    Return True iff `ret_type` proves a non-vacuous negation:
      - Rejects structurally vacuous-true or uninhabited `ret_type` expressions.
      - Peels top-level `∀ ...,` / `forall ...,` binders and splits top-level `→` / `->`
        implications at bracket depth 0 (`()`, `{}`, `[]`, `⦃⦄`, outside `«...»`).
      - Rejects any uninhabited `∀` binder or `→` premise.
      - Rejects disjunctive/binary conclusions with depth-0 connectives or `if`/`dite`/`match`.
      - Rejects `¬ (lhs = False)` / `¬ (lhs = false)` / `¬ (lhs ≠ True)` / `¬ (lhs ↔ False)`
        (which affirm `lhs` rather than negating `lhs`).
      - Accepts `¬ ...`/`Not ...` (non-vacuous/inhabited inner) or `... → False` with non-vacuous premise.
    """
    norm_ret = _normalize_ret_prop(ret_type)
    if not norm_ret or _is_vacuous_true_prop(norm_ret):
        return False
    if not _is_simple_prop_forall_negation(norm_ret) and _is_uninhabited_type(norm_ret):
        return False

    saw_uninhabited, saw_implication, conclusion = _peel_forall_and_implications(norm_ret)
    if saw_uninhabited or not conclusion or _is_vacuous_true_prop(conclusion):
        return False
    if _split_top_level_ite(conclusion) is not None or _split_top_level_match(conclusion) is not None:
        return False

    neg_inner = _strip_neg_prefix(conclusion)
    if neg_inner is not None:
        if _has_depth0_binary_connective(conclusion):
            return False
        norm_inner = _normalize_ret_prop(neg_inner, allow_type_ascriptions=True)
        if not norm_inner or _is_uninhabited_type(norm_inner) or _is_vacuous_true_prop(norm_inner):
            return False
        eq_ne = _split_depth0_eq_or_ne(norm_inner)
        if eq_ne is not None:
            op, lhs, rhs = eq_ne
            nl = _normalize_ret_prop(lhs, allow_type_ascriptions=True)
            nr = _normalize_ret_prop(rhs, allow_type_ascriptions=True)
            if op in ("=", "≍") and (
                nl in {"False", "false"}
                or nr in {"False", "false"}
                or _eval_bool_expr(nl) is False
                or _eval_bool_expr(nr) is False
                or _is_uninhabited_type(nl)
                or _is_uninhabited_type(nr)
            ):
                return False
            if op == "≠" and (
                nl in {"True", "true"}
                or nr in {"True", "true"}
                or _eval_bool_expr(nl) is True
                or _eval_bool_expr(nr) is True
                or _is_vacuous_true_prop(nl)
                or _is_vacuous_true_prop(nr)
            ):
                return False
        iff_parts = _split_depth0_connective(norm_inner, ("↔", "<->"))
        if len(iff_parts) == 2 and any(
            _is_uninhabited_type(part) or _normalize_ret_prop(part, allow_type_ascriptions=True) == "False"
            for part in iff_parts
        ):
            return False
        prefix_iff = _split_prefix_binary_app(norm_inner, ("Iff",))
        if prefix_iff is not None and any(
            _is_uninhabited_type(part) or _normalize_ret_prop(part, allow_type_ascriptions=True) == "False"
            for part in prefix_iff[1:]
        ):
            return False
        ite_inner = _split_top_level_ite(norm_inner)
        if ite_inner is not None:
            _, t_br, e_br = ite_inner
            if _is_uninhabited_type(t_br) and _is_vacuous_true_prop(e_br):
                return False
        match_inner = _split_top_level_match(norm_inner)
        if match_inner is not None:
            scrut, arms = match_inner
            sel = _select_match_arm_rhss(scrut, arms)
            if sel and all(_is_uninhabited_type(r) or _is_vacuous_true_prop(r) for r in sel):
                return False
        return True
    if saw_implication and _normalize_ret_prop(conclusion) == "False":
        return True
    return False


def parse_mutant_tags(src: str) -> list[dict[str, Any]]:
    """
    Extract `@mutant id=MUT-...` annotations and check the nearby refutation theorem
    (`theorem refutes_... : ¬ ...` or `Canonical → ¬ Mutant` or `Mutant → False`).
    """
    stripped, _ = _scan_lean_with_comments(src)
    tags: list[dict[str, Any]] = []
    id_re = re.compile(r'\bid\s*=\s*"?([A-Za-z0-9_.-]+)"?')
    target_re = re.compile(r'\btarget\s*=\s*"?([A-Za-z0-9_.-]+)"?')
    ccc_re = re.compile(r"\btarget_ccc\s*=\s*(\[[^\]]*\])")

    for line_no, end_off, seg in _iter_tag_segments_with_pos(src, "mutant"):
        m_id = id_re.search(seg)
        if not m_id:
            continue
        m_target = target_re.search(seg)
        m_ccc = ccc_re.search(seg)

        decl_name, decl_slice = _extract_nearby_decl_slice(stripped, line_no, min_offset=end_off)
        header_sig, ret_type, _ = (
            _split_top_level_decl_header_and_body(decl_slice)
            if decl_slice
            else ("", None, None)
        )
        is_vacuous = _is_vacuous_true_decl(decl_slice) if decl_slice else False
        has_false_hyp = (
            _has_false_or_vacuous_hypothesis(header_sig, ret_type)
            if decl_slice
            else False
        )

        has_negation = False
        if ret_type is not None and not is_vacuous and not has_false_hyp:
            has_negation = _has_non_vacuous_mutant_negation(ret_type)

        tags.append(
            {
                "id": m_id.group(1),
                "target": m_target.group(1) if m_target else None,
                "target_ccc": m_ccc.group(1) if m_ccc else None,
                "theorem_name": decl_name,
                "header_sig": header_sig,
                "ret_type": ret_type,
                "has_false_hypothesis": has_false_hyp,
                "has_refutes_prefix": bool(decl_name and decl_name.startswith("refutes_")),
                "has_negation_type": has_negation,
                "is_vacuous_true": is_vacuous,
                "line": line_no,
            }
        )
    return tags


def find_vacuous_true_theorems(src: str) -> list[tuple[int, str]]:
    """
    Detect any `theorem`/`lemma`/`example` whose normalized return type is literally `True`
    (with `:=` or pattern-matching `| ... => ...` body present) on safely stripped Lean 4 code.
    Returns list of `(line_no, theorem_name)`.
    """
    stripped = strip_lean_comments_and_strings_safe(src)
    decl_re = re.compile(
        rf"{_DECL_BOUNDARY_RE}{_DECL_MODIFIERS_RE}"
        rf"(theorem|lemma|example)\b(?:\s+({_DECL_NAME_RE}))?"
    )
    matches = _iter_top_level_decl_matches(stripped, decl_re, kw_group=1)
    vacuous: list[tuple[int, str]] = []

    for idx, m in enumerate(matches):
        decl_start = m.start()
        next_start = matches[idx + 1].start() if idx + 1 < len(matches) else len(stripped)
        decl_slice = stripped[decl_start:next_start]

        ret_type, body = _split_top_level_decl_type_and_body(decl_slice)
        if ret_type is None or body is None:
            continue
        if _is_vacuous_true_ret_type(ret_type):
            kw_offset = m.start(1)
            line_no = stripped.count("\n", 0, kw_offset) + 1
            name = (
                stripped[m.start(2) : m.end(2)]
                if m.group(2) is not None
                else f"<{stripped[m.start(1) : m.end(1)]}>"
            )
            vacuous.append((line_no, name))
    return vacuous


def extract_declared_structures(src: str) -> list[str]:
    """Extract `structure <Name>` and `class <Name>` declaration names from stripped code."""
    stripped = strip_lean_comments_and_strings_safe(src)
    decl_re = re.compile(
        r"(?:^|\n)[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
        r"(?:structure|class)\s+(?:inductive\s+)?([A-Za-z_][A-Za-z0-9_']*)"
    )
    return decl_re.findall(stripped)


def _extract_imports_with_lines(stripped: str) -> list[tuple[int, str, str]]:
    """
    Extract `(line_no, joined_mod, canonical_mod)` for top-level Lean `import <Module>` statements
    from comment-stripped source.
    """
    imp_re = re.compile(
        rf"{_DECL_BOUNDARY_RE}import\s+((?:[A-Za-z_][A-Za-z0-9_']*|[«][^»\n]+[»])"
        r"(?:\s*\.\s*(?:[A-Za-z_][A-Za-z0-9_']*|[«][^»\n]+[»]))*)"
    )
    seg_re = re.compile(r"[«][^»\n]+[»]|[A-Za-z_][A-Za-z0-9_']*")
    results: list[tuple[int, str, str]] = []
    for m in _iter_top_level_decl_matches(stripped, imp_re, kw_group=0):
        kw_pos = stripped.find("import", m.start())
        line_no = stripped.count("\n", 0, kw_pos if kw_pos != -1 else m.start()) + 1
        raw_mod = stripped[m.start(1) : m.end(1)]
        segs = seg_re.findall(raw_mod)
        joined_mod = ".".join(segs)
        canon_segs = [
            seg[1:-1] if (seg.startswith("«") and seg.endswith("»")) else seg
            for seg in segs
        ]
        while canon_segs and canon_segs[0] == "_root_":
            canon_segs.pop(0)
        canon_mod = ".".join(canon_segs)
        results.append((line_no, joined_mod, canon_mod))
    return results


def extract_imports(src: str) -> list[str]:
    """Extract top-level Lean `import <Module>` statements (including `«...»` segments) from stripped code."""
    stripped = strip_lean_comments_and_strings_safe(src)
    return [joined_mod for _, joined_mod, _ in _extract_imports_with_lines(stripped)]
