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

**16 misformalized miniF2F problems, checked across six copies of the
benchmark.** Every entry has a Lean proof in [`cases/evidence/`](cases/evidence/)
and a case file in `cases/`. The copy matters: a fix made in one fork has
usually not reached the others, and most provers are evaluated on the
DeepSeek copy.

✗ = the defect is in that copy. – = it is not.

| problem | defect | root (yangky11) | DeepSeek / Goedel | InternLM | miniF2F-v2 | DeepMind |
|---|---|:-:|:-:|:-:|:-:|:-:|
| `mathd_algebra_275` | vacuous: `11 ^ (1 / 4)`, the exponent is 0 | ✗ | ✗ | ✗ | ✗ | – |
| `mathd_algebra_282` | false: `8 ^ (1 / 3)`, the exponent is 0 | ✗ | ✗ | ✗ | ✗ | – |
| `amc12a_2020_p13` | false: every `1 / k` exponent is 0 | ✗ | ✗ | ✗ | ✗ | – |
| `mathd_algebra_208` | false: `1000000 ^ (1 / 3)` | ✗ | – | – | – | – |
| `aime_1984_p5` | false: `a = -64, b = 8` satisfies the hypotheses | ✗ | ✗ | ✗ | – | – |
| `aime_1988_p3` | false: `x = 1` satisfies the hypotheses | ✗ | ✗ | ✗ | – | – |
| `algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778` | false: a negative `r` satisfies the hypothesis | ✗ | ✗ | ✗ | – | – |
| `mathd_algebra_314` | says `0 = 0`: `1 / 4` is 0 in ℕ | ✗ | ✗ | ✗ | – | – |
| `mathd_algebra_437` | vacuous: the inequalities are reversed | ✗ | ✗ | ✗ | ✗ (false instead: `n = -1`) | – |
| `mathd_algebra_247` | false: a shadowed binder `(n)` | – | ✗ | ✗ | – | – |
| `induction_sum_odd` | false at `n = 0`: the `+ 1` is outside the sum | – | ✗ | ✗ | – | – |
| `mathd_numbertheory_35` | vacuous: "every `n` divides 14" | – | ✗ | ✗ | – | – |
| `numbertheory_notequiv2i2jasqbsqdiv8` | false at `a = b = 0` | – | – | – | ✗ | – |
| `imo_1959_p1` | false: ℕ division, `Irreducible 1` | – | – | – | ✗ | – |
| `mathd_numbertheory_780` | false: `x` is not bound | – | – | – | ✗ | – |
| `mathd_algebra_393` | false: `f⁻¹` is the reciprocal | – | – | – | ✗ | – |

Copies: yangky11/miniF2F-lean4 `5746b7d`, deepseek-ai/DeepSeek-Prover-V1.5
`2c4ba91` (its `minif2f.jsonl` is identical in Goedel-Prover),
InternLM/InternLM-Math `eaead17`, roozbeh-mohit/miniF2F_v2 `905eca8` (v2s
and v2c), google-deepmind/miniF2F `f0a20e1`. The same table is in
[`audits/minif2f_forks.json`](audits/minif2f_forks.json).

**Credit: almost all of these were reported or fixed by others first.** What
this repository adds is the Lean proofs in one place, the per-copy table, and
fix pull requests to the two upstream repositories.

- miniF2F-v2 (all eight ✗ in that column): Millennium Research reported them
  on 2026-07-19 in [miniF2F_v2 issue 2](https://github.com/roozbeh-mohit/miniF2F_v2/issues/2),
  with 15 others, and noted that eight of their 23 were introduced by the v2
  edit ([audit](https://github.com/ibrahimmian36/minif2f-v2-audit)).
  [FinParker/miniF2F_v2-fix](https://github.com/FinParker/miniF2F_v2-fix)
  has corrected statements for all of them.
- `mathd_algebra_275`: pointed out on the Lean Zulip in May 2025.
- `mathd_algebra_208`, `amc12a_2020_p13`: Millennium Research's audit of the
  original miniF2F ([audit](https://github.com/ibrahimmian36/minif2f-audit)).
- `aime_1984_p5`: rahul3613/miniF2F-lean4 issue 3 (MikeBoozer, 2026-07-12),
  agenticsnz/unsorry issue 7199 and rpinho/lean-golf issue 51.
  `aime_1988_p3`: agenticsnz/unsorry issue 7201 and rpinho/lean-golf issue 51.
- `mathd_algebra_314`: fabio-rovai, DeepSeek-Prover-V1.5 issue 26 and
  Kimina-Prover-Preview issue 11 (2026-09-13). Those issues also describe
  how the circulating copies of miniF2F have diverged.
- `mathd_algebra_247`, `induction_sum_odd`, `mathd_numbertheory_35`: fixed in
  the root repository long ago (PR 24). Only the copies are stale.
- google-deepmind/miniF2F fixes the first twelve rows, which is how the fork
  diff located them.
- We found no earlier public report of two things: that
  `algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778` is false, and that the
  original `mathd_algebra_437` is vacuous. Both are fixed in DeepMind's fork,
  so its authors knew.
- Earlier versions of this README claimed more novelty than this. Those
  claims were wrong.

**Upstream.** Root repository: [PR #34](https://github.com/yangky11/miniF2F-lean4/pull/34)
for the four exponent bugs, and a second pull request for the next five.
miniF2F-v2: [PR #4](https://github.com/roozbeh-mohit/miniF2F_v2/pull/4) for
all eight.

**How they were found.**

1. *Fork diff.* 279 of the 488 problems are written differently in the
   DeepSeek copy and in DeepMind's fork. Lean shows that 184 of those are the
   same statement (`Iff.rfl`), 1 is equivalent, in 13 DeepMind's version
   follows from the DeepSeek one but not the other way round, in 2 the
   reverse holds, 74 are different, and 5 did not elaborate. The 13 are
   where a fork repaired a false statement by adding a hypothesis.
2. *Truncation scan* of the elaborated statements: all 488 miniF2F-v2
   statements in under a minute. It flagged five: four real bugs, and
   `mathd_algebra_170` (`5 + 6 / 10` in ℤ), where the truncation happens not
   to change the meaning. DeepMind's fork has the same statement.
3. *Automation* (`plausible`, `simp`, `norm_num`, `aesop`) on the 297
   statements v2 changed. It refuted or found counterexamples for the five
   v2-introduced bugs.

Not proved, so not in the table: `amc12a_2021_p25` in the DeepSeek copy
lacks `0 < N`, which makes it false at `N = 0` if `d(n) / n^(1/3)` is
bounded. It is, but we have not formalized that bound.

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

### Batch audits and fork diffs (`faithcheck audit`)

```bash
# scan + checks on every statement of a benchmark file (.jsonl or .lean), 8 per Lean file
faithcheck audit minif2f.jsonl --project path/to/lake-project > results.jsonl

# compare two copies of the same benchmark, matched by theorem name
faithcheck audit deepseek/minif2f.jsonl --against deepmind/Valid.lean --shim answer --shim nthRoot --project .

# only write the Lean batch files (to run in CI or anywhere else)
faithcheck audit minif2f.jsonl --emit-lean batches/
```

Each statement gets three kinds of evidence:

- **scan**: a Lean metaprogram walks the elaborated statement and reports
  arithmetic that silently truncates: a literal ℕ/ℤ division that is not
  exact, a literal ℕ subtraction below zero, a ℕ/ℤ division used as an
  exponent, and a division that is cast afterwards. It is deterministic and
  needs no proof search.
- **checks**: trivial, vacuous, refuted, counterexample, as below.
- **diff** (with `--against`): `Iff.rfl`, `A → B` and `B → A` between the
  two copies. The result is one of `same`, `equivalent`, `a_stronger`,
  `b_stronger`, `different`.

Many statements share one `import Mathlib`, so a full miniF2F scan is about
a dozen Lean files.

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
      - uses: aarcee17/misformal-bench@v0.2.0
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

- **Millennium Research** audited every statement of the original miniF2F and of miniF2F-v2 against
  its English and published 23 confirmed defects for each
  ([minif2f-audit](https://github.com/ibrahimmian36/minif2f-audit),
  [minif2f-v2-audit](https://github.com/ibrahimmian36/minif2f-v2-audit)). Most miniF2F defects
  listed above are in their lists.
- **ProofGate** (Yang, Satarla, Marripalapu, ICML 2026) is a Python audit pipeline for released
  prover artifacts, with a negation-counterexample probe among its checks.
- **BEq** (Liu et al., ICLR 2025) and BEq+ (Poiroux et al.) decide equivalence of two formal
  statements by restricted proof search in both directions.

What this repository adds:

1. **Scale and breadth of natural errors.** 1,342 human-made fixes from four benchmark
   repositories' full git histories, with provenance for every row, a time-split held-out
   set, and a scorer that measures any checker on wrong-versus-fixed pairs.
2. **A checker you can run anywhere.** The static lints need only Python, so they run in CI
   on any Lean repository through the GitHub Action. The Lean-backed checks are optional.
3. **Fixes sent upstream.** Every finding comes with a Lean proof and a pull request to the
   affected benchmark.
4. **Fork diffs.** `faithcheck audit --against` compares two copies of a benchmark in Lean and
   shows where one fork fixed a statement that another still carries. Comparing statements by
   provable equivalence is an established idea (BEq); here it is applied between forks of one
   benchmark.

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
