# misformal-bench + faithcheck

**A Lean proof only certifies the Lean statement.** If the statement does not
say what the English problem says, a correct proof proves the wrong thing.
This repo is about that gap between English and Lean.

It has two parts:

- **misformal-bench**: 1,342 real misformalizations, mined from the fix
  histories of four public Lean benchmarks. Each row is
  *(English, wrong Lean statement, fixed Lean statement, commit)*.
- **faithcheck**: a pip-installable checker, plus a GitHub Action, that flags
  Lean statements that may not match their English.

## misformal-bench v0

| | rows | statement fixes | definition fixes | core statement fixes |
|---|---:|---:|---:|---:|
| formal-conjectures | 567 | 474 | 93 | 381 |
| PutnamBench | 717 | 687 | 30 | 177 |
| compfiles | 38 | 25 | 13 | 25 |
| miniF2F (Lean 4) | 20 | 20 | 0 | 20 |
| **total** | **1,342** | **1,206** | **136** | **603** |

Commits run from 2023-10-18 to 2026-06-29 (445 commits). Fixes committed
on or after 2026-07-01 are kept back as a private, held-out test set, so
scores on it cannot be inflated by training on it. `data/stats.json` has
the exact counts.

### How rows are mined

`scripts/mine_history.py` walks each repository's history. It keeps a commit
when the commit message reads like a fix (fix, misformalization, correct,
wrong, typo, and similar) and is not about lint, build, imports, a toolchain
bump, renaming or style. For every theorem whose **statement** changed in
such a commit, it records the old and new statement. Comments and all
whitespace are ignored when comparing, so reformatting alone does not count.
Definition changes are tier `B_definition_fix`. Those rows list the theorems
that mention the definition in `dependents`.

### Row fields

| field | meaning |
|---|---|
| `english` | docstring above the declaration (or the file's module docstring for compfiles) *before* the fix. Empty for PutnamBench, see below |
| `stmt_old`, `stmt_new` | signature (binders + type) before and after, comments stripped, whitespace normalised |
| `body_old`, `body_new` | for definition fixes only |
| `tier` | `A_statement_fix` or `B_definition_fix` |
| `core` | `false` for rows from commits that touch 10 or more declarations (mass migrations such as PutnamBench's optParam fix) and for pure `answer(sorry)` → `answer(True)` status updates |
| `doc_changed` | the English changed in the same commit. Sometimes the English was the thing that was wrong |
| `refixed_later` | the same declaration was fixed again later, so `stmt_new` is not final ground truth |
| `commit`, `commit_subject`, `commit_body`, `date`, `file`, `source` | provenance |
| `text_tags` | keyword tags from the commit message (slicing only, not labels) |

### Known limits (read before using it for evaluation)

- **No row has been compiled.** These are statements as committed, against
  whatever Mathlib each repository used at the time.
- **Precision is not 100%.** Some fix-labelled commits also carry refactors
  or syntax changes. In a hand check of 30 random `core` statement rows
  (seed 2026), 25 were clear semantic fixes, 3 were unclear (large rewrites)
  and 2 were noise (`∈` → `in` syntax, a namespace qualifier). Treat `core`
  rows as roughly 85–90% real fixes.
- **There is no positive (faithful) class.** Statements that stayed
  unchanged for a long time are a reasonable source of negatives, but they
  are not included.
- **PutnamBench English is not redistributed** (it is published with
  permission from the MAA). Clone PutnamBench and run
  `python scripts/fill_english.py data/misformal_bench_v0.jsonl /path/to/PutnamBench filled.jsonl`.
  That fills 690 of 717 PutnamBench rows.

## faithcheck

```bash
pip install faithcheck          # or: pip install -e . from this repo
faithcheck lint path/to/Project/ # static lints, no Lean needed
faithcheck lint --info --format github MyProblems/   # include smells, GitHub annotations
```

### Static lints (no Lean needed)

| lint | level | what it flags |
|---|---|---|
| `optparam_binder` | warning | `(x : T := v)` in a theorem. The theorem is still quantified over **every** `x`, so the default constrains nothing. This was PutnamBench's largest single bug class (218 statements fixed in one commit) |
| `sorry_in_statement` | warning | `sorry` inside the statement itself (`answer(sorry)` is allowed) |
| `nat_fraction_exponent` | warning | `x ^ (1 / 3)`: the exponent is a natural number, so `1 / 3 = 0` and the power is 1. Found by the Lean vacuity check on miniF2F (see below) |
| `nat_subtraction` | info | `a - b` on ℕ outside a cast, which truncates at 0 |
| `int_division` | info | `a / b` on ℕ/ℤ, which is floor division, and `x / 0 = 0` |
| `positivity_missing` | info | the English calls `n` a positive integer, `n : ℕ`, and nothing rules out `n = 0` |
| `type_mismatch` | info | the English says real numbers but the statement has only ℕ/ℤ, or the reverse |
| `range_from_zero` | info | `Finset.range n` (which is `{0, …, n-1}`) while the English counts from 1 |
| `unused_variable` | info | a data variable that nothing mentions |
| `numeral_missing` | info | a number in the English that never appears in the Lean |

**Measured honestly** (`faithcheck bench data/misformal_bench_v0.jsonl`).
This counts how often each lint fires on the wrong statement versus the
fixed one, over 1,206 statement fixes:

| lint | fires on wrong | fires on fixed | rows where the fix removed it |
|---|---:|---:|---:|
| `optparam_binder` | 362 | 153 | 218 |
| `nat_fraction_exponent` | 5 | 1 | 4 |
| `nat_subtraction` | 58 | 45 | 17 |
| `int_division` | 20 | 17 | 6 |
| all lints | 517 | 302 | 248 |

On the `core` slice the static lints barely separate wrong from fixed. Most
real misformalizations are semantic, and pattern matching does not see them.
That is the point of the benchmark: it measures how far a checker is from
catching what humans had to fix. Beat these numbers.

On the current heads of the four source repositories, the static lints raise
only a handful of warnings. That is expected: these repositories have
already been cleaned by hand.

### Bugs found so far

Four misformalizations in miniF2F-lean4 (commit `5746b7d`), each with a Lean
proof that the statement is false or vacuous. The evidence is in
[`cases/evidence/`](cases/evidence/minif2f_nat_fraction_exponents.lean). All
four come from a literal fraction used as an exponent: `x ^ (1 / k)`
elaborates in ℕ, so `1 / k = 0` and the power is 1.

| problem | as written | miniF2F-lean4 | miniF2F-v2 (v2s and v2c) |
|---|---|---|---|
| `mathd_algebra_208` | false | fix: [PR #34](https://github.com/yangky11/miniF2F-lean4/pull/34) | already fixed |
| `mathd_algebra_275` | vacuous | fix: PR #34 | **still vacuous**, fix proposed |
| `amc12a_2020_p13` | false | fix: PR #34 | **still false**, fix proposed |
| `mathd_algebra_282` | false | fix: PR #34 | **still false**, fix proposed |

The Lean vacuity check found `mathd_algebra_275`. The static lint written
from it, `nat_fraction_exponent`, then found the other three. Prior
reports: `mathd_algebra_208` and `amc12a_2020_p13` appear in a list of 23
defects that Millennium Research posted on the Hugging Face copy
`cat-searcher/minif2f-lean4` (2026). We found no earlier report of 275 or
282, or of any of them surviving into miniF2F-v2.

### Lean-backed checks (experimental)

```bash
faithcheck lean --project . --module MyProject.Problems MyProject/Problems.lean
```

For each theorem `T`, this elaborates `example`s that ask generic automation
(`decide`, `simp_all`, `omega`, `linarith`, `aesop`, `plausible`) four
questions:

- Is `T` trivially true? If so, it is probably too weak.
- Do its hypotheses prove `False`? If so, it is vacuous.
- Does automation prove `¬T`? If so, it is false.
- Does `plausible` find a counterexample?

`trivial` is info-level: it is expected for pure computation problems. A
statement that does not elaborate (for example, because of a Mathlib version
mismatch) is reported once as `lean_source_error`, and no check is run on it.

**First full run (2026-12-05).** All 1,160 statements in miniF2F-lean4
(488) and PutnamBench (672) were checked on live.lean-lang.org (Lean
v4.37.0-rc2 with current Mathlib):

| | miniF2F | PutnamBench |
|---|---:|---:|
| checked | 488 | 671 (1 still pending when the run was read) |
| vacuous / refuted / counterexample | **1** (`mathd_algebra_275`, vacuous) | 0 |
| trivially provable | about 70, not yet reviewed (many are "compute this number" problems, where it is expected) | 0 that elaborate |
| did not elaborate on current Mathlib | 2 | at least 19 (version drift, not bugs) |
| timed out (120 s) | 2 | 2 |

### GitHub Action

```yaml
# .github/workflows/faithcheck.yml in your Lean repository
name: faithcheck
on: [pull_request]
jobs:
  faithcheck:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: aarcee17/misformal-bench@v0.1.1
        with:
          paths: MyProblems/
```

The Action annotates the changed lines of a PR. It fails the job only if you set `strict: true`.

## Related work, and what is different here

This repository builds on a lot of recent work on unfaithful formal statements:

- **ATP Checkers** ([github.com/Shashi456/atp-checkers](https://github.com/Shashi456/atp-checkers)) and
  *Faults in Our Formal Benchmarking* (Ammanamanchi, Bhat, Biderman, 2026) build a Lean 4
  static analyser with 13 checkers, including counterexample search, vacuous hypotheses and
  exponent truncation, and audit five benchmarks. It is the closest tool to faithcheck.
- *miniF2F-Lean Revisited* (Ospanov, Farnia, Yousefzadeh, NeurIPS 2025) releases the
  corrected miniF2F-v2.
- *Ground False* (ProofNet-Verified), *ProofNet#* and *ProofNetVerif* (Poiroux et al.) audit
  and correct ProofNet.
- *The Errors Reviewers Catch* (NeurIPS 2026) recovers 74 natural statement-level errors from
  the review history of a Lean library of open problems.
- FaithAlign, *Beyond Compilation* and FormalRx, among others, study faithfulness judges and
  error taxonomies.

What this repository adds:

1. **Scale and breadth of natural errors.** 1,342 human-made fixes from four benchmark
   repositories' full git histories, with provenance for every row, a time-split held-out
   set, and a scorer that measures any checker on wrong-versus-fixed pairs.
2. **A checker you can run anywhere.** The static lints need only Python, so they run in CI
   on any Lean repository through the GitHub Action. The Lean-backed checks are optional.
3. **Fixes sent upstream.** Every finding comes with a Lean proof and a pull request to the
   affected benchmark. That includes bugs that survived into miniF2F-v2, which was
   presented as fully verified.

## Contributing a misformalization

Found a Lean statement that does not say what its English says? Add it as a
case: see [CONTRIBUTING.md](CONTRIBUTING.md). Every accepted case becomes a
benchmark row with your name in `found_by`.

## Rebuilding the dataset

```bash
git clone https://github.com/google-deepmind/formal-conjectures
python scripts/mine_history.py formal-conjectures formal-conjectures raw/fc.jsonl FormalConjectures
# … the same for PutnamBench (lean4), compfiles (Compfiles), miniF2F-lean4 (MiniF2F)
python scripts/consolidate.py . 2026-07-01 raw/*.jsonl
```

## License

Code: Apache 2.0. Data: each row keeps its source repository's license; see [NOTICE](NOTICE).
