"""Static faithfulness lints for Lean 4 theorem statements.

Each lint looks for a pattern that, in the mined fix histories, often marks a
statement that does not say what its English says. None of them needs Lean.
They are cheap first-pass flags: a flag means "look here", not "wrong".
"""
from __future__ import annotations

import re
from dataclasses import dataclass

from .leandecl import CLOSE, OPEN, Decl, strip_comments


@dataclass
class Binder:
    bracket: str        # "(", "{", "[", "⦃"
    names: list[str]
    type: str
    default: str | None  # optParam / autoParam value, if any


@dataclass
class Finding:
    lint: str
    severity: str       # "warning" | "info"
    message: str
    decl: str = ""
    line: int = 0


def split_signature(sig: str) -> tuple[list[Binder], str]:
    """Split `(a b : T) {c : U} : concl` into binders and conclusion."""
    s = strip_comments(sig).strip()
    binders, i, n = [], 0, len(s)
    while i < n:
        while i < n and s[i].isspace():
            i += 1
        if i >= n or s[i] not in OPEN:
            break
        open_c = s[i]
        depth, j = 0, i
        while j < n:
            if s[j] in OPEN:
                depth += 1
            elif s[j] in CLOSE:
                depth -= 1
                if depth == 0:
                    break
            j += 1
        inner = s[i + 1:j]
        binders.append(_parse_binder(open_c, inner))
        i = j + 1
    rest = s[i:].strip()
    concl = rest[1:].strip() if rest.startswith(":") else rest
    return binders, concl


def _top_level_find(s: str, tok: str) -> int:
    depth = 0
    for k in range(len(s)):
        c = s[k]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and s.startswith(tok, k):
            return k
    return -1


def _parse_binder(bracket: str, inner: str) -> Binder:
    default = None
    k = _top_level_find(inner, ":=")
    if k >= 0 and re.search(r"\b(let|letI|have|haveI|fun|set|show|with|match)\b|λ|↦", inner[:k]):
        k = -1  # the := belongs to a let/fun inside the type, not a default value
    if k >= 0:
        default = inner[k + 2:].strip()
        inner = inner[:k]
    k = _top_level_find(inner, ":")
    if k < 0:  # instance binder like [Fintype α]
        return Binder(bracket, [], inner.strip(), default)
    names = inner[:k].split()
    return Binder(bracket, names, inner[k + 1:].strip(), default)


NAT_TYPES = ("ℕ", "Nat")
INT_TYPES = ("ℤ", "Int")
REAL_TYPES = ("ℝ", "Real", "ℚ", "ℂ")
IDENT = r"[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*"


def _vars_of_type(binders: list[Binder], types: tuple[str, ...]) -> set[str]:
    out = set()
    for b in binders:
        if b.type.strip() in types:
            out.update(b.names)
    return out


def _bound_in_concl(concl: str, types: tuple[str, ...]) -> set[str]:
    """Variables bound by ∀/∃ inside the conclusion with one of these types."""
    out = set()
    t = "|".join(re.escape(x) for x in types)
    for m in re.finditer(r"[∀∃]\s*(?:\(?\s*)((?:" + IDENT + r"\s*)+):\s*(?:" + t + r")\b", concl):
        out.update(m.group(1).split())
    for m in re.finditer(r"[∀∃]\s*((?:" + IDENT + r"\s*)+)∈\s*(?:Finset|Set)\.\w+", concl):
        pass
    return out


def _mentions(text: str, name: str) -> bool:
    return re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'₀-₉])", text) is not None


def _cast_context(expr: str, pos: int) -> bool:
    """Is position pos inside a `(… : ℝ)`/`(… : ℤ)`/`((…) : ℚ)` style cast?"""
    depth, k = 0, pos
    while k >= 0:
        c = expr[k]
        if c in CLOSE:
            depth += 1
        elif c in OPEN:
            if depth == 0:
                # find matching close and check for ": T)" just before it
                d, j = 0, k
                while j < len(expr):
                    if expr[j] in OPEN:
                        d += 1
                    elif expr[j] in CLOSE:
                        d -= 1
                        if d == 0:
                            break
                    j += 1
                seg = expr[k:j + 1]
                if re.search(r":\s*(ℤ|ℝ|ℚ|ℂ|Int|Real|Rat)\s*\)$", seg):
                    return True
                depth = 0
            else:
                depth -= 1
        k -= 1
    return False


_PROP_HINT = re.compile(r"(=|↔|∧|∨|∀|∃|<|>|≤|≥|∈|∉|≠|¬|→|∣|⊆|Prime|Even|Odd|Injective|Surjective|Continuous|Differentiable|Tendsto)")
_OPERAND_OK_BEFORE = set("(,[{⟨∧∨→↔=<>≤≥+*∣:≠|") 


def _starts_operand(s: str, pos: int) -> bool:
    """True if the identifier at pos is a whole operand, not an argument of an
    application (`f x - y`) or an exponent (`a ^ n - b`)."""
    k = pos - 1
    while k >= 0 and s[k] == " ":
        k -= 1
    return k < 0 or s[k] in _OPERAND_OK_BEFORE


def lint_decl(d: Decl, english: str = "") -> list[Finding]:
    if not d.is_theorem:
        return []
    binders, concl = split_signature(d.signature)
    sig = strip_comments(d.signature)
    f: list[Finding] = []

    def add(lint, sev, msg):
        f.append(Finding(lint, sev, msg, d.full_name))

    # 1. default-valued binder in a theorem: the statement quantifies over it
    for b in binders:
        if b.default is not None and not b.default.startswith("by"):
            add("optparam_binder", "warning",
                f"binder `{' '.join(b.names)}` has a default value; a theorem is still universally "
                f"quantified over it, so the default does not constrain anything. Use a hypothesis "
                f"`(h : {b.names[0] if b.names else 'x'} = …)` or a separate definition.")

    # 2. `sorry` inside the statement (other than answer(sorry))
    if re.search(r"\bsorry\b", re.sub(r"answer\(\s*sorry\s*\)", "", sig)):
        add("sorry_in_statement", "warning", "statement contains `sorry`, so it is not fully specified.")

    # 3a. literal fraction as an exponent: `x ^ (1 / 4)` elaborates the exponent in ℕ, so it is 0
    for m in re.finditer(r"\^\s*\(\s*(\d+)\s*/\s*(\d+)\s*\)", sig):
        if int(m.group(1)) < int(m.group(2)):
            add("nat_fraction_exponent", "warning",
                f"`{m.group(0).strip()}`: without a type ascription the exponent is a natural number, "
                f"so {m.group(1)} / {m.group(2)} = 0 and the power is 1. Write `(({m.group(1)} : ℝ) / {m.group(2)})`.")
            break

    nat_vars = _vars_of_type(binders, NAT_TYPES) | _bound_in_concl(sig, NAT_TYPES)
    int_vars = _vars_of_type(binders, INT_TYPES) | _bound_in_concl(sig, INT_TYPES)

    # 3. truncated natural-number subtraction
    for m in re.finditer(r"(" + IDENT + r"|\))\s*-\s*(" + IDENT + r"|\d+|\()", sig):
        left = m.group(1)
        if left in nat_vars and _starts_operand(sig, m.start(1)) and not _cast_context(sig, m.start()):
            add("nat_subtraction", "info",
                f"`{m.group(0).strip()}` subtracts natural numbers; in Lean this truncates at 0. "
                f"Cast to ℤ if the English means ordinary subtraction.")
            break

    # 4. integer / natural division
    for m in re.finditer(r"(" + IDENT + r"|\d+|\))\s*/\s*(" + IDENT + r"|\d+|\()", sig):
        left = m.group(1)
        if (left in nat_vars or left in int_vars) and _starts_operand(sig, m.start(1)) \
                and not _cast_context(sig, m.start()):
            add("int_division", "info",
                f"`{m.group(0).strip()}` is floor division on ℕ/ℤ (and `x / 0 = 0`). "
                f"Cast to ℚ or ℝ if the English means exact division.")
            break

    # 5. unused data variable: declared, never used anywhere else
    body_text = sig
    for b in binders:
        if b.bracket != "(" or b.default is not None:
            continue
        if re.match(r"^(Prop|Type|Sort)", b.type) or _PROP_HINT.search(b.type):
            continue
        for name in b.names:
            if name.startswith("h") or name == "_":
                continue
            rest = body_text.replace(f"({' '.join(b.names)} : {b.type})", " ", 1)
            if not _mentions(rest, name):
                add("unused_variable", "info",
                    f"variable `{name}` is declared but never used; a constraint on it may be missing.")

    # 6. hypothesis that mentions no variable used in the conclusion or other hyps
    #    (often a leftover of an edit) -- info only
    # 7. English cross-checks
    if english:
        f.extend(_english_checks(d, english, binders, concl, sig, nat_vars | int_vars))
    return f


_NUM_WORDS = {"two": 2, "three": 3, "four": 4, "five": 5, "six": 6, "seven": 7, "eight": 8,
              "nine": 9, "ten": 10, "twelve": 12, "hundred": 100}


def _english_checks(d, english, binders, concl, sig, int_like) -> list[Finding]:
    f = []
    en = re.sub(r"\$|\\\(|\\\)", " ", english)
    low = en.lower()

    def add(lint, sev, msg):
        f.append(Finding(lint, sev, msg, d.full_name))

    # positivity: English names variables as positive integers, Lean has them in ℕ unguarded
    named = set()
    for m in re.finditer(r"positive integers?\s+((?:[a-z](?:_\w+)?(?:\s*(?:,|and)\s*)?)+)\b", low):
        named.update(re.findall(r"\b([a-z])\b", m.group(1)))
    nat_binders = {n for b in binders if b.type.strip() in NAT_TYPES for n in b.names}
    unguarded = []
    for n in sorted(named & nat_binders):
        e = re.escape(n)
        if not re.search(r"(\d+\s*<\s*" + e + r"\b|\b" + e + r"\s*>\s*\d+|[1-9]\d*\s*≤\s*" + e +
                         r"\b|\b" + e + r"\s*≥\s*[1-9]|\b" + e + r"\s*≠\s*0|NeZero\s+" + e +
                         r"\b|" + e + r"\s*∈\s*Finset\.Icc\s*[1-9]|Nat\.Prime\s+" + e + r"|\b" + e +
                         r"\.Prime\b|PNat)", sig):
            unguarded.append(n)
    if unguarded and "ℕ+" not in sig:
        add("positivity_missing", "info",
            f"English calls {', '.join(unguarded)} positive integers, but nothing rules out 0 "
            f"(ℕ includes 0). Check that the statement still holds and means the same at 0.")

    # number type: English says real, Lean only uses ℕ/ℤ (or vice versa)
    if re.search(r"\breal (number|numbers|x|y|a|b)\b", low) and not re.search(r"ℝ|Real", sig) \
            and re.search(r"ℕ|ℤ|Nat|Int", sig):
        add("type_mismatch", "info", "English talks about real numbers but the statement has no ℝ.")
    if re.search(r"\b(integer|integers)\b", low) and not re.search(r"\b(real|rational|complex)\b", low) \
            and re.search(r"ℝ|Real", sig) and not re.search(r"ℤ|ℕ|Int|Nat", sig):
        add("type_mismatch", "info", "English talks about integers but the statement only uses ℝ.")

    # range vs "1 to n"
    if re.search(r"Finset\.range", sig) and re.search(r"\b(1|one)\s*(to|through|,\s*2,\s*…|,\s*\.\.\.)", low):
        add("range_from_zero", "info",
            "`Finset.range n` is {0,…,n-1}; English counts from 1. Check the index range.")

    # numerals in English that never appear in Lean
    en_nums = {int(x) for x in re.findall(r"(?<![\w.^_{])(\d{1,6})(?![\w.])", en)}
    lean_nums = {int(x) for x in re.findall(r"(?<![\w.₀-₉])(\d{1,6})(?![\w])", sig)}
    lean_nums |= {v for w, v in _NUM_WORDS.items() if w in sig.lower()}
    missing = sorted(x for x in en_nums - lean_nums if x > 2 and not (1000 <= x <= 2100))
    if missing and len(missing) <= 3:
        add("numeral_missing", "info",
            f"English mentions {', '.join(map(str, missing))}, which never appears in the statement.")
    return f
