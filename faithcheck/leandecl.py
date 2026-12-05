"""Light-weight Lean 4 declaration extractor.

No Lean installation needed. It finds top-level declarations, their
docstrings, signatures (binders + type, i.e. the *statement*) and bodies.
It is a text parser, not an elaborator: it is meant for mining and linting,
where speed and robustness beat exactness.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field

THEOREM_KW = ("theorem", "lemma", "problem", "conjecture", "example")
DEF_KW = ("def", "abbrev", "determine", "noncomputable def")
ALL_KW = THEOREM_KW + ("def", "abbrev", "determine", "instance", "structure",
                       "inductive", "class", "axiom", "opaque")

_MODS = r"(?:(?:private|protected|noncomputable|public|nonrec|partial|unsafe|scoped)\s+)*"
DECL_RE = re.compile(
    r"^" + _MODS + r"(theorem|lemma|problem|conjecture|def|abbrev|determine|instance|"
    r"structure|inductive|class|axiom|opaque)\s+([^\s(:{\[⦃]+)",
    re.M,
)
OPEN = "([{⟨⦃"
CLOSE = ")]}⟩⦄"


@dataclass
class Decl:
    kind: str
    name: str
    signature: str          # binders + ": type" (theorem statement); raw text
    body: str               # text after := (proof or definition)
    doc: str                # docstring immediately above, "" if none
    attrs: str              # attribute block(s) immediately above
    start: int              # offset of declaration keyword in the file
    namespace: str = ""
    extra: dict = field(default_factory=dict)

    @property
    def is_theorem(self) -> bool:
        return self.kind in THEOREM_KW

    @property
    def full_name(self) -> str:
        return f"{self.namespace}.{self.name}" if self.namespace else self.name


def strip_comments(s: str) -> str:
    """Remove -- line comments and /- -/ block comments (nesting aware)."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        if s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1])
            i = j + 1
            continue
        out.append(s[i])
        i += 1
    return "".join(out)


def normalize(s: str) -> str:
    """Canonical form for comparing statements: no comments, single spaces."""
    s = strip_comments(s)
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"\s*([(){}\[\]⟨⟩,])\s*", r"\1", s)
    return s


def _split_signature(text: str, start: int) -> tuple[int, int]:
    """From `start` (just after the name) find the end of the signature.

    Returns (sig_end, body_start). The signature ends at a top-level `:=`,
    `where`, or a pattern-matching `|` at line start.
    """
    i, n, depth = start, len(text), 0
    while i < n:
        c = text[i]
        if text.startswith("/-", i):
            j = text.find("-/", i + 2)
            i = n if j < 0 else j + 2
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0:
            if text.startswith(":=", i):
                return i, i + 2
            if text.startswith("where", i) and text[i - 1].isspace() and \
                    (i + 5 >= n or not (text[i + 5].isalnum() or text[i + 5] == "_")):
                return i, i
            if c == "|" and text[text.rfind("\n", 0, i) + 1:i].strip() == "":
                return i, i
            if c == "\n" and i + 1 < n and DECL_RE.match(text, i + 1):
                return i, i  # declaration with no body (axiom / opaque)
        i += 1
    return n, n


def _preceding(text: str, start: int) -> tuple[str, str]:
    """Docstring and attribute text directly above a declaration."""
    head = text[:start]
    attrs = []
    # attributes, possibly on their own lines
    while True:
        h = head.rstrip()
        m = re.search(r"@\[[^\]]*(?:\[[^\]]*\][^\]]*)*\]\s*$", h)
        if not m:
            break
        attrs.insert(0, m.group(0).strip())
        head = h[: m.start()]
    h = head.rstrip()
    doc = ""
    if h.endswith("-/"):
        j = h.rfind("/--")
        k = h.rfind("/-!")
        if j >= 0 and j > k:
            doc = h[j + 3: -2].strip()
    return doc, " ".join(attrs)


def module_doc(text: str) -> str:
    """Concatenated /-! ... -/ module docstrings (compfiles keeps English here)."""
    return "\n".join(m.group(1).strip() for m in re.finditer(r"/-!(.*?)-/", text, re.S))


def _namespaces(text: str) -> list[tuple[int, str]]:
    """(offset, namespace) change points."""
    stack, pts = [], [(0, "")]
    for m in re.finditer(r"^(namespace|end)\s+([\w.]+)?\s*$", text, re.M):
        if m.group(1) == "namespace" and m.group(2):
            stack.append(m.group(2))
        elif m.group(1) == "end" and m.group(2) and stack and stack[-1] == m.group(2):
            stack.pop()
        pts.append((m.end(), ".".join(stack)))
    return pts


def parse(text: str) -> list[Decl]:
    ns_pts = _namespaces(text)
    decls: list[Decl] = []
    matches = list(DECL_RE.finditer(text))
    for idx, m in enumerate(matches):
        kind, name = m.group(1), m.group(2)
        if kind == "def" and "noncomputable" in m.group(0):
            kind = "def"
        sig_end, body_start = _split_signature(text, m.end())
        nxt = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        body_end = max(body_start, nxt)
        # trim trailing doc/attrs that belong to the next declaration
        body = text[body_start:body_end]
        cut = len(body)
        tail = body.rstrip()
        while True:
            t = tail.rstrip()
            mm = re.search(r"(@\[[^\]]*\]|/--.*?-/)\s*$", t, re.S)
            if not mm:
                break
            cut = mm.start()
            tail = t[: mm.start()]
        body = body[:cut]
        doc, attrs = _preceding(text, m.start())
        ns = ""
        for off, n in ns_pts:
            if off <= m.start():
                ns = n
        decls.append(Decl(kind, name, text[m.end():sig_end].strip(), body.strip(),
                          doc, attrs, m.start(), ns))
    return decls
