"""Lean-backed checks (needs a Lake project that builds the target module).

For every theorem `T` in a module `M`, faithcheck writes a scratch file

    import M
    <the module's `open` lines>
    -- triviality: if generic automation proves T, T is probably too weak
    example : type_of% @T := by first | decide | (intros; simp_all) | (intros; omega) | aesop
    -- vacuity: if the hypotheses prove False, T is vacuous
    example : type_of% @T := by intros; exfalso; first | simp_all | omega | linarith | aesop
    -- refutation: if automation proves ¬T, T is false
    example : ¬ type_of% @T := by first | decide | (push_neg; simp) | norm_num | aesop
    -- counterexample search
    example : type_of% @T := by plausible

and runs `lake env lean` on it. A check "fires" when its `example`
elaborates without error (for `plausible`, when it reports a counterexample).
Each tactic call runs under a heartbeat limit, so a slow statement just
counts as "not fired".

Status: experimental. The four checks were run against hand-made cases on
live.lean-lang.org (Lean v4.37.0-rc2, Mathlib of 2026-12) and each fires as
intended (see tests/test_faithcheck.py for the cases). They are not in CI yet,
because CI would need a Mathlib build.
"""
from __future__ import annotations

import json
import re
import subprocess
import tempfile
from pathlib import Path

from .leandecl import parse

CHECKS = {
    "trivial": ("info", "generic automation proves this statement; fine for a pure computation, "
                "suspicious for anything else (it may be weaker than intended)",
                "example : type_of% @{n} := by\n  first\n  | decide\n  | (intros; simp_all)\n  | (intros; omega)\n  | aesop"),
    "vacuous": ("warning", "the hypotheses are contradictory, so the statement is vacuously true",
                "example : type_of% @{n} := by\n  intros\n  exfalso\n  first\n  | simp_all\n  | omega\n  | linarith\n  | aesop"),
    "refuted": ("warning", "automation proves the negation: the statement is false as written",
                "example : ¬ type_of% @{n} := by\n  first\n  | decide\n  | (push_neg; simp)\n  | norm_num\n  | aesop"),
    "counterexample": ("warning", "`plausible` found a counterexample",
                       "example : type_of% @{n} := by\n  plausible"),
}


def build_check_file(module: str, src: str, heartbeats: int = 40000,
                     checks: tuple[str, ...] = tuple(CHECKS)) -> tuple[str, list[tuple[str, str, int]]]:
    """Return Lean source and a list of (decl, check, first_line) for each example."""
    opens = [l for l in src.splitlines() if re.match(r"^\s*open\s", l)]
    lines = [f"import {module}", *opens, f"set_option maxHeartbeats {heartbeats}", ""]
    index = []
    for d in parse(src):
        if not d.is_theorem or d.kind == "example":
            continue
        for c in checks:
            index.append((d.full_name, c, len(lines) + 1))
            lines += [f"-- faithcheck:{c}:{d.full_name}", CHECKS[c][2].format(n=d.full_name), ""]
    return "\n".join(lines), index


def build_standalone(src: str, heartbeats: int = 40000,
                     checks: tuple[str, ...] = tuple(CHECKS)) -> tuple[str, list[tuple[str, str, int]]]:
    """Like build_check_file, but for a self-contained source (it must start
    with its own imports): the checks are appended to the source itself."""
    lines = src.rstrip("\n").split("\n") + ["", f"set_option maxHeartbeats {heartbeats}", ""]
    index = []
    for d in parse(src):
        if not d.is_theorem or d.kind == "example":
            continue
        for c in checks:
            index.append((d.full_name, c, len(lines) + 1))
            lines += [f"-- faithcheck:{c}:{d.full_name}", CHECKS[c][2].format(n=d.full_name), ""]
    return "\n".join(lines), index


def interpret(index: list[tuple[str, str, int]], diagnostics: list[tuple[int, int, str]]) -> list[dict]:
    """diagnostics: (line, severity, message), 1-based lines, severity 1 = error."""
    starts = sorted(index, key=lambda t: t[2])
    first = starts[0][2] if starts else 0
    src_errors = [msg for line, sev, msg in diagnostics if sev == 1 and line < first]
    if src_errors:
        # the statement itself does not elaborate (often a Mathlib version mismatch);
        # a sorry'd statement makes every check meaningless, so report only that
        return [{"lint": "lean_source_error", "severity": "info", "decl": "",
                 "message": "the file does not elaborate: " + src_errors[0][:200]}]
    errored, cex = set(), set()
    for line, sev, msg in diagnostics:
        owner = None
        for item in starts:
            if item[2] <= line:
                owner = item
        if owner is None or sev != 1:
            continue
        errored.add(owner)
        if owner[1] == "counterexample" and "Found a counter-example" in msg:
            cex.add(owner)
    out = []
    for item in starts:
        decl, check, _ = item
        fired = item in cex if check == "counterexample" else item not in errored
        if fired:
            sev, msg, _ = CHECKS[check]
            out.append({"lint": f"lean_{check}", "severity": sev, "decl": decl, "message": msg})
    return out


def run(project: Path, module: str, src_file: Path, timeout: int = 1800) -> list[dict]:
    src = src_file.read_text(encoding="utf-8")
    text, index = build_check_file(module, src)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=project, delete=False,
                                     encoding="utf-8") as fh:
        fh.write(text)
        tmp = Path(fh.name)
    try:
        p = subprocess.run(["lake", "env", "lean", "--json", str(tmp)], cwd=project,
                           capture_output=True, text=True, timeout=timeout)
    finally:
        tmp.unlink(missing_ok=True)
    diags = []
    for line in p.stdout.splitlines():
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        sev = 1 if m.get("severity") == "error" else 2
        diags.append((m.get("pos", {}).get("line", 0), sev, m.get("data", "")))
    return interpret(index, diags)
