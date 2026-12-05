"""faithcheck command line.

  faithcheck lint FILE_OR_DIR...      static lints (no Lean needed)
  faithcheck lean --project DIR --module M FILE
                                      Lean-backed checks (experimental)
  faithcheck bench BENCH.jsonl        score the static lints on misformal-bench
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from . import __version__
from .leandecl import module_doc, parse
from .lints import Finding, lint_decl


def _iter_files(paths):
    for p in map(Path, paths):
        if p.is_dir():
            yield from sorted(p.rglob("*.lean"))
        elif p.suffix == ".lean":
            yield p


def lint_text(text: str, use_english: bool = True) -> list[Finding]:
    mdoc = module_doc(text)
    decls = parse(text)
    # a module docstring describes the file's main problem, not every helper lemma
    mains = [d for d in decls if d.kind == "problem"] or \
        ([d for d in decls if d.is_theorem] if sum(d.is_theorem for d in decls) == 1 else [])
    out = []
    for d in decls:
        eng = d.doc or (mdoc if d in mains else "")
        fs = lint_decl(d, eng if use_english else "")
        line = text.count("\n", 0, d.start) + 1
        for x in fs:
            x.line = line
        out.extend(fs)
    return out


def cmd_lint(a) -> int:
    n_warn = 0
    results = []
    for f in _iter_files(a.paths):
        for x in lint_text(f.read_text(encoding="utf-8", errors="replace"), not a.no_english):
            if x.severity == "info" and not a.info:
                continue
            n_warn += x.severity == "warning"
            results.append((f, x))
            if a.format == "github":
                lvl = "warning" if x.severity == "warning" else "notice"
                print(f"::{lvl} file={f},line={x.line},title=faithcheck {x.lint}::{x.decl}: {x.message}")
            elif a.format == "text":
                print(f"{f}:{x.line}: {x.severity}: [{x.lint}] {x.decl}: {x.message}")
    if a.format == "json":
        print(json.dumps([{"file": str(f), **x.__dict__} for f, x in results], ensure_ascii=False, indent=1))
    if a.format != "json":
        print(f"faithcheck {__version__}: {n_warn} warning(s) in {len({f for f, _ in results})} file(s)",
              file=sys.stderr)
    return 1 if (a.strict and n_warn) else 0


def cmd_lean(a) -> int:
    from .lean_checks import run
    res = run(Path(a.project), a.module, Path(a.file))
    for r in res:
        print(f"{a.file}: {r['severity']}: [{r['lint']}] {r['decl']}: {r['message']}")
    return 1 if (a.strict and res) else 0


def _decl_from_stmt(name: str, stmt: str):
    ds = parse(f"theorem {name.split('.')[-1]} {stmt} := sorry\n")
    return ds[0] if ds else None


def cmd_bench(a) -> int:
    """For each statement-fix row, lint the wrong and the fixed statement.

    A lint is useful if it fires on the wrong version more often than on the
    fixed one. Reported per lint: fires on wrong / fires on fixed, and the
    number of rows where it fires on wrong but not fixed ("resolved by fix").
    """
    rows = [json.loads(l) for l in open(a.bench, encoding="utf-8")]
    rows = [r for r in rows if r["tier"].startswith("A") and (r.get("core") or not a.core)]
    stats: dict[str, list[int]] = {}
    any_old = any_new = resolved_rows = 0
    for r in rows:
        eng = "" if a.no_english else r.get("english", "")
        do, dn = _decl_from_stmt(r["decl"], r["stmt_old"]), _decl_from_stmt(r["decl"], r["stmt_new"])
        if not do or not dn:
            continue
        lo = {x.lint for x in lint_decl(do, eng)}
        ln = {x.lint for x in lint_decl(dn, eng)}
        any_old += bool(lo)
        any_new += bool(ln)
        resolved_rows += bool(lo - ln)
        for k in lo | ln:
            s = stats.setdefault(k, [0, 0, 0])
            s[0] += k in lo
            s[1] += k in ln
            s[2] += k in lo and k not in ln
    print(f"rows: {len(rows)}  (core only: {a.core})")
    print(f"{'lint':22} {'wrong':>6} {'fixed':>6} {'resolved_by_fix':>16}")
    for k, (o, n, res) in sorted(stats.items(), key=lambda kv: -kv[1][2]):
        print(f"{k:22} {o:6d} {n:6d} {res:16d}")
    print(f"{'ANY':22} {any_old:6d} {any_new:6d} {resolved_rows:16d}")
    return 0


def main(argv=None) -> int:
    p = argparse.ArgumentParser(prog="faithcheck", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--version", action="version", version=__version__)
    sub = p.add_subparsers(dest="cmd", required=True)
    l = sub.add_parser("lint", help="static lints")
    l.add_argument("paths", nargs="+")
    l.add_argument("--format", choices=["text", "json", "github"], default="text")
    l.add_argument("--info", action="store_true", help="also show info-level findings")
    l.add_argument("--no-english", action="store_true", help="skip docstring cross-checks")
    l.add_argument("--strict", action="store_true", help="exit 1 if any warning")
    l.set_defaults(fn=cmd_lint)
    le = sub.add_parser("lean", help="Lean-backed checks (experimental)")
    le.add_argument("file")
    le.add_argument("--project", default=".")
    le.add_argument("--module", required=True)
    le.add_argument("--strict", action="store_true")
    le.set_defaults(fn=cmd_lean)
    b = sub.add_parser("bench", help="score static lints on misformal-bench")
    b.add_argument("bench")
    b.add_argument("--core", action="store_true", help="core rows only")
    b.add_argument("--no-english", action="store_true")
    b.set_defaults(fn=cmd_bench)
    a = p.parse_args(argv)
    return a.fn(a)


if __name__ == "__main__":
    sys.exit(main())
