# Contributing

There are three ways to help, from easiest to hardest.

## 1. Add a misformalization case

You found a Lean statement, in any public repository or paper or in your own
work, that does not say what its English says. Add it to `cases/`.

1. Copy `cases/TEMPLATE.json` to `cases/<source>-<decl>.json`, for example
   `cases/minif2f-mathd_algebra_433.json`.
2. Fill in every field (see below). Keep the Lean exactly as written,
   including the binders.
3. Run `python scripts/validate_cases.py` and open a PR.

| field | required | what to put |
|---|---|---|
| `source_url` | yes | link to the file, at a fixed commit (press `y` on GitHub to get a permalink) |
| `license` | yes | license of the source (cases from non-open sources can't be accepted) |
| `english` | yes | the English statement the Lean is meant to express |
| `stmt_wrong` | yes | the Lean statement as found: `(binders) : conclusion` |
| `stmt_fixed` | yes | your corrected statement |
| `error_class` | yes | one of `too_strong`, `too_weak`, `wrong_answer`, `missing_hypothesis`, `extra_hypothesis`, `type_or_coercion`, `off_by_one`, `quantifier`, `definition`, `other` |
| `why` | yes | one or two sentences: what the wrong statement says that the English doesn't |
| `evidence` | encouraged | a Lean proof of `¬ wrong`, a concrete counterexample, or a value where the two statements disagree |
| `upstream` | encouraged | link to the issue or PR where you reported it to the source repository |
| `found_by` | yes | your GitHub handle |

**What counts:** the Lean statement and the English disagree about at least
one concrete instance. Style changes, Mathlib renames and proof edits don't
count.

**Please report upstream too.** If you found it in a maintained repository,
open an issue or PR there and link it in `upstream`. The point is to fix
benchmarks, not only to catalogue their bugs.

## 2. Improve faithcheck

- New static lints go in `faithcheck/lints.py`, with a test in
  `tests/test_faithcheck.py`.
- Every lint PR must include its numbers from
  `faithcheck bench data/misformal_bench_v0.jsonl`: how often it fires on
  wrong statements versus fixed ones. A lint that fires on both just as often
  can only be `info`.
- `warning` is for patterns that are wrong in any context. Anything that
  depends on context is `info`.

## 3. Extend the miner

Add a source repository to `scripts/mine_history.py` (any public Lean repo
with a fix history and an open license), and report precision on a random
sample of 30 rows in the PR.

## Development

```bash
pip install -e ".[dev]"
pytest
```
