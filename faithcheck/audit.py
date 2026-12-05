"""Batch audits: many statements per Lean file, one Mathlib import.

Three kinds of evidence are collected for each statement.

scan    A Lean metaprogram walks the *elaborated* statement and reports
        arithmetic that silently truncates: a literal ℕ/ℤ division that is not
        exact (`1 / 3` is 0), a literal ℕ subtraction below zero, a ℕ/ℤ
        division used as an exponent, and a division that is cast afterwards.
        This is deterministic and needs no proof search.
checks  trivial / vacuous / refuted / counterexample, by generic automation.
diff    Against a second formalization of the same problem (for example the
        same benchmark problem in another fork): `Iff.rfl`, `A → B`, `B → A`.
        A provable `A → B` with no `B → A` means B is weaker than A, which
        is what a fork does when it repairs a false statement by adding a
        hypothesis.

The generated Lean was validated on live.lean-lang.org (Lean v4.37.0-rc2 with
Mathlib, 2026-12-05). Running it yourself needs a Lake project with Mathlib.
"""
from __future__ import annotations

import json
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

SCAN_LEAN = r'''
namespace FaithCheck
open Lean

def lit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | .lit (.natVal n) => some n
      | _ => none
    else none

def natOrInt (e : Expr) : Bool := e.isConstOf ``Nat || e.isConstOf ``Int

def truncDiv? (e : Expr) : Option String :=
  if e.isAppOfArity ``HDiv.hDiv 6 then
    let a := e.getAppArgs
    if natOrInt a[0]! then
      match lit? a[4]!, lit? a[5]! with
      | some x, some y =>
        if y == 0 then some s!"{x} / 0 is 0"
        else if x % y != 0 then some s!"{x} / {y} is {x / y} here"
        else none
      | _, _ => none
    else none
  else none

def natSub? (e : Expr) : Option String :=
  if e.isAppOfArity ``HSub.hSub 6 then
    let a := e.getAppArgs
    if a[0]!.isConstOf ``Nat then
      match lit? a[4]!, lit? a[5]! with
      | some x, some y => if x < y then some s!"{x} - {y} is 0 here" else none
      | _, _ => none
    else none
  else none

def divExp? (e : Expr) : Option String :=
  if e.isAppOfArity ``HPow.hPow 6 then
    let ex := e.appArg!
    if ex.isAppOfArity ``HDiv.hDiv 6 && natOrInt ex.getAppArgs[0]! then
      match lit? ex.getAppArgs[4]! with
      | some x => some s!"exponent {x} / _ is a truncating division"
      | none => some "exponent is a truncating division"
    else none
  else none

def castDiv? (e : Expr) : Option String :=
  if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``Int.cast 3 then
    if e.appArg!.isAppOfArity ``HDiv.hDiv 6 then some "truncating division, then cast" else none
  else none

open Elab Command in
elab "#fc_scan " id:ident : command => do
  let some ci := (← getEnv).find? id.getId | logInfo m!"FC|{id.getId}|missing|"
  let t := ci.type
  for (k, f) in [("trunc_div", truncDiv?), ("nat_sub", natSub?), ("div_exponent", divExp?), ("cast_div", castDiv?)] do
    if let some s := t.find? (fun x => (f x).isSome) then
      let d := (f s).getD ""
      logInfo m!"FC|{id.getId}|{k}|{d}"
end FaithCheck
'''

# Optional definitions for statements written against other libraries.
SHIMS = {
    # formal-conjectures' `answer( )` elaborator, as a transparent macro
    "answer": 'macro "answer(" t:term ")" : term => `(($t))',
    # formal-conjectures' Real.nthRoot (Apache 2.0), until it lands in Mathlib
    "nthRoot": ("namespace Real\nnoncomputable def nthRoot (n : ℕ) (r : ℝ) : ℝ :=\n"
                "  if Even n then r ^ (n⁻¹ : ℝ) else SignType.sign r ^ n * abs r ^ (n⁻¹ : ℝ)\nend Real"),
}

SCAN_KINDS = {
    "trunc_div": ("warning", "a literal ℕ/ℤ division in the statement is not exact"),
    "nat_sub": ("warning", "a literal ℕ subtraction in the statement is below zero"),
    "div_exponent": ("warning", "a ℕ/ℤ division is used as an exponent"),
    "cast_div": ("info", "a ℕ/ℤ division is cast to another type after truncating"),
}


def _hb(n: int) -> str:
    return f"set_option maxHeartbeats {n} in\n"


CHECKS = {
    "trivial": lambda n: _hb(40000) + f"example : type_of% @{n} := by\n  first\n  | decide\n  | (intros; simp_all; done)\n"
                                      "  | (intros; omega)\n  | (intros; norm_num; done)\n  | aesop",
    "vacuous": lambda n: _hb(40000) + f"example : type_of% @{n} := by\n  intros\n  exfalso\n  first\n  | (simp_all; done)\n"
                                      "  | omega\n  | linarith\n  | nlinarith\n  | (norm_num at *; done)\n  | aesop",
    "refuted": lambda n: _hb(40000) + f"example : ¬ type_of% @{n} := by\n  first\n  | decide\n  | (push_neg; simp; done)\n"
                                      "  | (norm_num; done)\n  | (intro h; simp_all; done)\n  | aesop",
    "counterexample": lambda n: _hb(40000) + f"example : type_of% @{n} := by\n  plausible",
}
_IMP = "  intro h\n  intros\n  first\n  | (apply h <;> assumption)\n  | (simp_all; done)\n  | aesop"
PAIR = {
    "rfl": lambda a, b: _hb(20000) + f"example : type_of% @{a} ↔ type_of% @{b} := Iff.rfl",
    "a_imp_b": lambda a, b: _hb(40000) + f"example : type_of% @{a} → type_of% @{b} := by\n" + _IMP,
    "b_imp_a": lambda a, b: _hb(40000) + f"example : type_of% @{b} → type_of% @{a} := by\n" + _IMP,
}
DEFAULT_CHECKS = ("trivial", "vacuous", "refuted", "counterexample")


@dataclass
class Item:
    name: str            # theorem name as written in `stmt`
    stmt: str            # `theorem name … := by sorry`
    opens: str = ""      # `open …` lines the statement needs
    other: "Item | None" = None   # a second formalization of the same problem


def strip_comments(t: str) -> str:
    return re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", t, flags=re.S))


def signature(text: str) -> str:
    """`text` starts at `theorem`; return everything before the top-level `:=`."""
    p, depth = strip_comments(text), 0
    for i, c in enumerate(p):
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and p.startswith(":=", i):
            return p[:i].strip()
    return p.strip()


def normalise(sig: str) -> str:
    """Text key for 'same statement': no name, no whitespace, `answer(x)` as `(x)`."""
    return re.sub(r"\s+", "", re.sub(r"^theorem\s+\S+", "", sig.replace("answer(", "(")))


def load_jsonl(path: str | Path, name_key: str = "name", stmt_key: str = "formal_statement",
               header_key: str = "header", opens: str | None = None) -> dict[str, Item]:
    out = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        s = r[stmt_key]
        i = s.find("theorem ")
        header = r.get(header_key) or s[:i]
        op = opens if opens is not None else "\n".join(l for l in header.splitlines() if l.startswith("open "))
        out[r[name_key]] = Item(r[name_key], signature(s[i:]) + " := by sorry", op)
    return out


def load_lean(path: str | Path, opens: str | None = None) -> dict[str, Item]:
    """Every top-level `theorem` of a Lean file (definitions between them are not carried over)."""
    raw = Path(path).read_text(encoding="utf-8")
    if opens is None:
        opens = "\n".join(l for l in raw.splitlines() if re.match(r"open (?!.* in\s*$)", l))
    out = {}
    for part in re.split(r"(?m)^(?=theorem\s)", strip_comments(raw))[1:]:
        name = re.match(r"theorem\s+(\S+)", part).group(1)
        out[name] = Item(name, signature(part) + " := by sorry", opens)
    return out


def pair_up(a: dict[str, Item], b: dict[str, Item], only_different: bool = True) -> list[Item]:
    out = []
    for name, x in a.items():
        y = b.get(name)
        if y is None:
            continue
        if only_different and normalise(signature(x.stmt)) == normalise(signature(y.stmt)):
            continue
        out.append(Item(x.name, x.stmt, x.opens, y))
    return out


def build(items: list[Item], checks: tuple[str, ...] = DEFAULT_CHECKS,
          shims: tuple[str, ...] = ("answer",), imports: str = "import Mathlib") -> tuple[str, list[tuple[int, str, int]]]:
    """Lean source for a batch, and an index of (item number, segment, 0-based first line)."""
    lines = (imports + "\n" + "\n".join(SHIMS[s] for s in shims) + "\n" + SCAN_LEAN).split("\n")
    index: list[tuple[int, str, int]] = []

    def seg(k: int, name: str, text: str) -> None:
        index.append((k, name, len(lines)))
        lines.extend(text.split("\n") + [""])

    for k, it in enumerate(items):
        a, b = f"FCA{k}.{it.name}", f"FCB{k}.{it.other.name if it.other else it.name}"
        seg(k, "srcA", f"namespace FCA{k}\nsection\n{it.opens}\n{it.stmt}\nend\nend FCA{k}")
        if it.other:
            seg(k, "srcB", f"namespace FCB{k}\nsection\n{it.other.opens}\n{it.other.stmt}\nend\nend FCB{k}")
        seg(k, "scan", f"#fc_scan {a}")
        if it.other:
            for c, f in PAIR.items():
                seg(k, c, f(a, b))
        for c in checks:
            seg(k, c, CHECKS[c](a))
    return "\n".join(lines), index


def interpret(items: list[Item], index: list[tuple[int, str, int]], diagnostics: list[tuple[int, int, str]],
              checks: tuple[str, ...] = DEFAULT_CHECKS) -> list[dict]:
    """diagnostics: (0-based line, severity 1 error / 2 warning / 3 info, message)."""
    res = [{"name": it.name, "scan": [], "errors": {}, "fired": []} for it in items]
    errored, cex = set(), {}
    for line, sev, msg in diagnostics:
        owner = None
        for entry in index:
            if entry[2] <= line:
                owner = entry
            else:
                break
        if owner is None:
            continue
        k, name, _ = owner
        if name == "scan":
            if msg.startswith("FC|"):
                parts = msg.split("|")
                res[k]["scan"].append([parts[2], parts[3] if len(parts) > 3 else ""])
            continue
        if sev != 1:
            continue
        if name in ("srcA", "srcB"):
            res[k]["errors"].setdefault(name, msg[:200])
            continue
        errored.add((k, name))
        if "Found a counter-example" in msg:
            cex[(k, name)] = msg[:200]
    for k, it in enumerate(items):
        r = res[k]
        if any(s[0] == "missing" for s in r["scan"]):
            continue  # the statement did not elaborate: no check means anything
        for c in (tuple(PAIR) if it.other else ()) + tuple(checks):
            if c == "counterexample":
                if (k, c) in cex:
                    r["fired"].append(c)
                    r["counterexample"] = cex[(k, c)]
            elif (k, c) not in errored:
                r["fired"].append(c)
    return res


def lean_diagnostics(project: Path, text: str, timeout: int = 900) -> list[tuple[int, int, str]] | None:
    """Run `lake env lean --json` on `text` inside `project`. None on timeout."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=project, delete=False, encoding="utf-8") as fh:
        fh.write(text)
        tmp = Path(fh.name)
    try:
        p = subprocess.run(["lake", "env", "lean", "--json", str(tmp)], cwd=project,
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    finally:
        tmp.unlink(missing_ok=True)
    sev = {"error": 1, "warning": 2, "information": 3}
    out = []
    for line in p.stdout.splitlines():
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        out.append((m.get("pos", {}).get("line", 1) - 1, sev.get(m.get("severity"), 3), m.get("data", "")))
    return out


def audit(project: Path, items: list[Item], checks: tuple[str, ...] = DEFAULT_CHECKS, batch: int = 8,
          jobs: int = 2, shims: tuple[str, ...] = ("answer",), timeout: int = 900) -> list[dict]:
    """Audit `items` in batches. A batch that times out is retried one statement at a time."""
    def one(chunk: list[Item]) -> list[dict]:
        text, index = build(chunk, checks, shims)
        diags = lean_diagnostics(project, text, timeout)
        if diags is None:
            if len(chunk) == 1:
                return [{"name": chunk[0].name, "timeout": True, "scan": [], "errors": {}, "fired": []}]
            return [r for it in chunk for r in one([it])]
        return interpret(chunk, index, diags, checks)

    chunks = [items[i:i + batch] for i in range(0, len(items), batch)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return [r for rs in pool.map(one, chunks) for r in rs]


def classify_pair(fired: list[str]) -> str:
    """Relation of formalization A to formalization B, from the pair checks that fired."""
    f = set(fired)
    if "rfl" in f:
        return "same"
    if {"a_imp_b", "b_imp_a"} <= f:
        return "equivalent"
    if "a_imp_b" in f:
        return "a_stronger"      # B follows from A: B added a hypothesis or weakened the goal
    if "b_imp_a" in f:
        return "b_stronger"
    return "different"
