#!/usr/bin/env python3
"""Fill the `english` field for PutnamBench rows from a local PutnamBench clone.

PutnamBench's informal statements are published with permission from the MAA,
so this dataset does not redistribute them. Clone PutnamBench yourself and run:

    python scripts/fill_english.py data/misformal_bench_v0.jsonl /path/to/PutnamBench out.jsonl
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from faithcheck.leandecl import parse  # noqa: E402


def main() -> None:
    bench, repo, out = sys.argv[1], sys.argv[2], sys.argv[3]
    filled = 0
    informal = {}
    ij = Path(repo) / "informal" / "putnam.json"
    if ij.exists():  # current statements, used when the old file had no docstring
        informal = {x["problem_name"]: x["informal_statement"] for x in json.loads(ij.read_text())}
    with open(bench, encoding="utf-8") as fin, open(out, "w", encoding="utf-8") as fout:
        for line in fin:
            r = json.loads(line)
            if r["source"] == "putnambench" and not r["english"]:
                old = subprocess.run(["git", "-C", repo, "show", f"{r['commit']}^:{r['file']}"],
                                     capture_output=True, text=True).stdout
                for d in parse(old):
                    if d.full_name == r["decl"] and d.doc:
                        r["english"], r["english_from"] = d.doc, "docstring"
                        filled += 1
                        break
                if not r["english"] and r["decl"] in informal:
                    r["english"], r["english_from"] = informal[r["decl"]], "putnam.json@HEAD"
                    filled += 1
            fout.write(json.dumps(r, ensure_ascii=False) + "\n")
    print(f"filled English for {filled} PutnamBench rows")


if __name__ == "__main__":
    main()
