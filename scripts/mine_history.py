#!/usr/bin/env python3
"""Mine (English, wrong Lean, fixed Lean) rows from a Lean repo's git history.

Usage: mine_history.py <repo_dir> <source_label> <out.jsonl> [path_prefix ...]

A row is emitted when a commit whose message reads like a fix changes the
statement of a theorem-like declaration (tier A) or the body/type of a
definition (tier B). Statement equality is checked after removing comments
and all whitespace, so pure reformatting is ignored.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from faithcheck.leandecl import module_doc, normalize, parse, strip_comments  # noqa: E402

FIX_RE = re.compile(
    r"\b(fix|fixe[sd]|fixing|fixup|misformali[sz]\w*|correct\w*|wrong|incorrect|typo|errat\w*|bug\w*)\b",
    re.I)
SKIP_RE = re.compile(
    r"(deprecat|warning|lint|\bimport|bump|toolchain|\bbuild\b|\bci\b|style|naming|rename|"
    r"comment|header|copyright|author|\burl\b|website|golf|\bport\b|upgrade|mathlib)", re.I)
TAG_RES = {
    "missing_hypothesis": r"(missing|add\w*)\s+(hyp|assum|condition)",
    "too_strong": r"(too strong|false|counterexample|disprov)",
    "too_weak": r"(too weak|trivial|vacuous)",
    "wrong_answer": r"(wrong answer|answer)",
    "off_by_one": r"(off.by.one|bound|range|index)",
    "type_coercion": r"(coerc|cast|ℕ|nat|int\b|real\b|truncat|subtraction|division)",
    "quantifier": r"(quantif|∀|∃|exists|forall)",
}


def sh(repo: str, *args: str) -> str:
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True,
                          errors="replace").stdout


def compact(s: str) -> str:
    return re.sub(r"\s+", "", strip_comments(s))


def body_compact(s: str) -> str:
    s = re.sub(r"^end\s+[\w.]+\s*$", "", s, flags=re.M)
    return compact(s)


def main() -> None:
    repo, label, out = sys.argv[1], sys.argv[2], sys.argv[3]
    prefixes = sys.argv[4:]
    log = sh(repo, "log", "--no-merges", "--format=%H%x1f%aI%x1f%s%x1f%b%x1e", "--", *prefixes)
    rows = []
    for rec in log.split("\x1e"):
        rec = rec.strip()
        if not rec:
            continue
        h, date, subj, body = (rec.split("\x1f") + ["", "", "", ""])[:4]
        msg = subj + "\n" + body
        if not FIX_RE.search(subj) and not re.search(r"misformali[sz]", body, re.I):
            continue
        if SKIP_RE.search(subj):
            continue
        files = [f for f in sh(repo, "diff", "--name-only", f"{h}^", h, "--", *prefixes).split("\n")
                 if f.endswith(".lean")]
        for f in files:
            old = sh(repo, "show", f"{h}^:{f}")
            new = sh(repo, "show", f"{h}:{f}")
            if not old or not new:
                continue
            od = {d.full_name: d for d in parse(old)}
            nd = {d.full_name: d for d in parse(new)}
            mdoc_old = module_doc(old)
            changed_defs = []
            for name, n in nd.items():
                o = od.get(name)
                if o is None or o.kind != n.kind:
                    continue
                if n.is_theorem:
                    if compact(o.signature) == compact(n.signature):
                        continue
                    tier = "A_statement_fix"
                elif n.kind in ("def", "abbrev", "determine"):
                    if compact(o.signature) == compact(n.signature) and \
                            body_compact(o.body) == body_compact(n.body):
                        continue
                    tier = "B_definition_fix"
                    changed_defs.append(n.name)
                else:
                    continue
                english = o.doc or mdoc_old
                rows.append({
                    "id": f"{label}:{h[:10]}:{name}",
                    "source": label,
                    "commit": h,
                    "date": date,
                    "file": f,
                    "decl": name,
                    "kind": n.kind,
                    "tier": tier,
                    "english": english,
                    "english_from": "docstring" if o.doc else ("module_doc" if mdoc_old else "none"),
                    "doc_changed": compact(o.doc) != compact(n.doc),
                    "stmt_old": normalize(o.signature),
                    "stmt_new": normalize(n.signature),
                    "body_old": normalize(o.body) if tier.startswith("B") else "",
                    "body_new": normalize(n.body) if tier.startswith("B") else "",
                    "attrs_old": o.attrs,
                    "commit_subject": subj.strip(),
                    "commit_body": body.strip()[:2000],
                    "text_tags": [t for t, r in TAG_RES.items() if re.search(r, msg, re.I)],
                })
            # theorems that mention a changed definition
            for r in rows:
                if r["commit"] == h and r["file"] == f and r["tier"].startswith("B"):
                    r["dependents"] = [d.full_name for d in nd.values() if d.is_theorem and
                                       re.search(r"\b" + re.escape(r["decl"].split(".")[-1]) + r"\b",
                                                 d.signature)]
    # mark rows whose declaration was changed again by a later fix
    by_decl = {}
    for r in sorted(rows, key=lambda r: r["date"]):
        by_decl.setdefault((r["file"], r["decl"]), []).append(r)
    for lst in by_decl.values():
        for i, r in enumerate(lst):
            r["refixed_later"] = i + 1 < len(lst)
    with open(out, "w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")
    a = sum(r["tier"].startswith("A") for r in rows)
    print(f"{label}: {len(rows)} rows ({a} statement fixes, {len(rows) - a} definition fixes)")


if __name__ == "__main__":
    main()
