#!/usr/bin/env python3
"""Check every contributed case in cases/*.json (run in CI)."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from faithcheck.leandecl import normalize, parse  # noqa: E402

REQUIRED = ["source_url", "license", "english", "stmt_wrong", "stmt_fixed", "error_class", "why", "found_by"]
CLASSES = {"too_strong", "too_weak", "wrong_answer", "missing_hypothesis", "extra_hypothesis",
           "type_or_coercion", "off_by_one", "quantifier", "definition", "other"}
OPEN_LICENSES = {"apache-2.0", "mit", "bsd-2-clause", "bsd-3-clause", "cc-by-4.0", "cc0-1.0",
                 "lgpl-3.0", "mpl-2.0", "isc", "unlicense"}


def check(path: Path) -> list[str]:
    errs = []
    try:
        c = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        return [f"invalid JSON: {e}"]
    for k in REQUIRED:
        if not str(c.get(k, "")).strip():
            errs.append(f"missing field `{k}`")
    if errs:
        return errs
    if c["error_class"] not in CLASSES:
        errs.append(f"error_class must be one of {sorted(CLASSES)}")
    if c["license"].lower() not in OPEN_LICENSES:
        errs.append(f"license `{c['license']}` is not in the accepted open licenses {sorted(OPEN_LICENSES)}")
    if not re.match(r"https?://", c["source_url"]):
        errs.append("source_url must be a URL")
    for k in ("stmt_wrong", "stmt_fixed"):
        if not parse(f"theorem t {c[k]} := sorry\n"):
            errs.append(f"`{k}` does not look like `(binders) : conclusion`")
    if normalize(c["stmt_wrong"]).replace(" ", "") == normalize(c["stmt_fixed"]).replace(" ", ""):
        errs.append("stmt_wrong and stmt_fixed are the same after normalisation")
    if c["found_by"] == "your-github-handle" or "OWNER/REPO" in c["source_url"]:
        errs.append("template values left in place")
    return errs


def main() -> int:
    bad = 0
    files = sorted(p for p in (ROOT / "cases").glob("*.json") if p.name != "TEMPLATE.json")
    for p in files:
        for e in check(p):
            bad += 1
            print(f"{p.relative_to(ROOT)}: {e}")
    print(f"{len(files)} case(s) checked, {bad} problem(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
