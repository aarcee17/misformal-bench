#!/usr/bin/env python3
"""Merge mined files, flag noise, split public / private test.

Usage: consolidate.py <out_dir> <cutoff YYYY-MM-DD> raw1.jsonl [raw2.jsonl ...]

Writes:
  data/misformal_bench_v0.jsonl      public rows (commit date < cutoff)
  private/test_live_v0.jsonl         rows on/after cutoff (keep private: held-out test)
  data/stats.json
"""
from __future__ import annotations

import collections
import json
import re
import sys
from pathlib import Path

NO_ENGLISH_SOURCES = {"putnambench"}  # English text is MAA-owned; fetch it locally


def compact(s: str) -> str:
    return re.sub(r"\s+", "", s)


def is_answer_resolution(r: dict) -> bool:
    """`answer(sorry)` became `answer(True|False|…)` and nothing else changed."""
    old, new = compact(r["stmt_old"]), compact(r["stmt_new"])
    if "answer(sorry)" not in old:
        return False
    m = re.search(r"answer\((.*?)\)", new[new.find("answer("):]) if "answer(" in new else None
    return bool(m) and old.replace("answer(sorry)", f"answer({m.group(1)})") == new


def main() -> None:
    out, cutoff, files = Path(sys.argv[1]), sys.argv[2], sys.argv[3:]
    rows = [json.loads(l) for f in files for l in open(f, encoding="utf-8")]
    seen, uniq = set(), []
    for r in rows:
        key = (r["source"], r["decl"], compact(r["stmt_old"]), compact(r["stmt_new"]),
               compact(r.get("body_old", "")), compact(r.get("body_new", "")))
        if key in seen:
            continue
        seen.add(key)
        uniq.append(r)
    per_commit = collections.Counter(r["commit"] for r in uniq)
    for r in uniq:
        r["bulk_commit"] = per_commit[r["commit"]] >= 10
        r["answer_resolution"] = r["tier"].startswith("A") and is_answer_resolution(r)
        r["core"] = (not r["answer_resolution"]) and (
            not r["bulk_commit"] or bool(re.search(r"misformali", r["commit_subject"], re.I)))
        if r["source"] in NO_ENGLISH_SOURCES:
            r["english"] = ""
            r["english_from"] = "fetch_with_scripts/fill_english.py"
    pub = [r for r in uniq if r["date"][:10] < cutoff]
    priv = [r for r in uniq if r["date"][:10] >= cutoff]
    (out / "data").mkdir(parents=True, exist_ok=True)
    (out / "private").mkdir(parents=True, exist_ok=True)
    for path, rs in ((out / "data/misformal_bench_v0.jsonl", pub),
                     (out / "private/test_live_v0.jsonl", priv)):
        with open(path, "w", encoding="utf-8") as fh:
            for r in sorted(rs, key=lambda r: (r["source"], r["date"], r["decl"])):
                fh.write(json.dumps(r, ensure_ascii=False) + "\n")

    def summ(rs):
        return {
            "rows": len(rs),
            "statement_fixes": sum(r["tier"].startswith("A") for r in rs),
            "definition_fixes": sum(r["tier"].startswith("B") for r in rs),
            "core_statement_fixes": sum(r["core"] and r["tier"].startswith("A") for r in rs),
            "by_source": dict(collections.Counter(r["source"] for r in rs)),
            "commits": len({r["commit"] for r in rs}),
            "date_range": [min(r["date"] for r in rs)[:10], max(r["date"] for r in rs)[:10]] if rs else [],
        }
    stats = {"cutoff": cutoff, "public": summ(pub), "private_test": summ(priv)}
    (out / "data/stats.json").write_text(json.dumps(stats, indent=2))
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    main()
