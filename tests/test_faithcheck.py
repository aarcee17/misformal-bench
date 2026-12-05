from faithcheck.cli import lint_text, main
from faithcheck.leandecl import normalize, parse
from faithcheck.lean_checks import build_check_file
from faithcheck.lints import split_signature


def lints(src, **kw):
    return {f.lint for f in lint_text(src, **kw)}


def test_parse_theorem_with_docstring_and_attrs():
    src = '''/-- Let $n$ be a positive integer. -/
@[category research open, AMS 11]
theorem foo (n : ℕ) (h : 0 < n) : n ^ 2 ≥ n := by
  sorry
'''
    (d,) = parse(src)
    assert d.name == "foo" and d.is_theorem
    assert d.doc == "Let $n$ be a positive integer."
    assert "category" in d.attrs
    assert normalize(d.signature) == "(n : ℕ)(h : 0 < n): n ^ 2 ≥ n"


def test_split_signature():
    bs, concl = split_signature("(a b : ℕ) {α : Type*} [Fintype α] (x : ℝ := 2) : a ≤ b")
    assert [b.names for b in bs] == [["a", "b"], ["α"], [], ["x"]]
    assert bs[3].default == "2"
    assert concl == "a ≤ b"


def test_optparam_flagged_but_not_let():
    assert "optparam_binder" in lints("theorem t (s : ℝ := 2) (x : ℝ) : x = s := sorry\n")
    assert "optparam_binder" not in lints(
        "theorem t (h : ∀ n : ℕ, let b := n + 1; b > n) : True := sorry\n")


def test_nat_subtraction_and_division_are_info():
    fs = lint_text("theorem t (a b : ℕ) : a - b + b = a := sorry\n")
    assert {f.lint: f.severity for f in fs}["nat_subtraction"] == "info"
    assert "nat_subtraction" not in lints("theorem t (a b : ℕ) : ((a : ℤ) - b) + b = a := sorry\n")
    assert "int_division" in lints("theorem t (a b : ℤ) : a / b * b = a := sorry\n")
    # application and exponent are not operands of the subtraction
    assert "nat_subtraction" not in lints("theorem t (f : ℕ → ℤ) (j : ℕ) : f j - f 0 = 0 := sorry\n")


def test_positivity_uses_named_variables():
    src = '/-- For every positive integer $n$, ... -/\ntheorem t (n : ℕ) : n ≥ 0 := sorry\n'
    assert "positivity_missing" in lints(src)
    src2 = '/-- For every positive integer $n$, ... -/\ntheorem t (n : ℕ) (hn : 0 < n) : n ≥ 0 := sorry\n'
    assert "positivity_missing" not in lints(src2)


def test_sorry_in_statement_ignores_answer_sorry():
    assert "sorry_in_statement" not in lints("theorem t : answer(sorry) ↔ True := sorry\n")
    assert "sorry_in_statement" in lints("theorem t (x : ℕ) : x = sorry := sorry\n")


def test_lean_check_file_shape():
    text, index = build_check_file("Foo.Bar", "open Nat\ntheorem t (n : ℕ) : n = n := rfl\n")
    assert text.startswith("import Foo.Bar\nopen Nat")
    assert "type_of% @t" in text
    assert {c for _, c, _ in index} == {"trivial", "vacuous", "refuted", "counterexample"}


def test_cli_lint_exit_codes(tmp_path, capsys):
    f = tmp_path / "A.lean"
    f.write_text("theorem t (s : ℝ := 2) (x : ℝ) : x = s := sorry\n")
    assert main(["lint", str(f)]) == 0
    assert main(["lint", "--strict", str(f)]) == 1
    assert "optparam_binder" in capsys.readouterr().out


def test_nat_fraction_exponent():
    # found by the Lean vacuity check on miniF2F mathd_algebra_275
    src = "theorem t (x : ℝ) (h : ((11:ℝ)^(1 / 4))^(3 * x - 3) = 1 / 5) : x = x := sorry\n"
    assert "nat_fraction_exponent" in lints(src)
    assert "nat_fraction_exponent" not in lints("theorem t (x : ℝ) : x ^ ((1 : ℝ) / 4) = x := sorry\n")


def test_interpret_results_and_source_errors():
    from faithcheck.lean_checks import interpret
    idx = [("t", "trivial", 10), ("t", "vacuous", 20), ("t", "refuted", 30), ("t", "counterexample", 40)]
    # trivial and refuted errored, vacuous elaborated, plausible found a counterexample
    diags = [(11, 1, "simp made no progress"), (31, 1, "failed"), (41, 1, "Found a counter-example!")]
    assert {r["lint"] for r in interpret(idx, diags)} == {"lean_vacuous", "lean_counterexample"}
    # an error before the first check means the statement did not elaborate
    out = interpret(idx, [(3, 1, "Unknown constant `MvPolynomial.coeff`")])
    assert [r["lint"] for r in out] == ["lean_source_error"]


def test_audit_build_and_interpret():
    from faithcheck import audit as A
    a = A.Item("t", "theorem t (x : ℝ) (h : x ^ (1 / 3) = 2) : x = 8 := by sorry", "open Real")
    b = A.Item("t", "theorem t (x : ℝ) (h : x ^ ((1 : ℝ) / 3) = 2) : x = answer(8) := by sorry")
    items = A.pair_up({"t": a}, {"t": b})
    assert len(items) == 1 and items[0].other is b
    text, index = A.build(items, ("vacuous", "counterexample"))
    assert text.startswith("import Mathlib") and "#fc_scan FCA0.t" in text
    assert "type_of% @FCA0.t ↔ type_of% @FCB0.t" in text
    segs = [s for _, s, _ in index]
    assert segs == ["srcA", "srcB", "scan", "rfl", "a_imp_b", "b_imp_a", "vacuous", "counterexample"]
    line = {s: l for _, s, l in index}
    diags = [(line["scan"], 3, "FC|FCA0.t|trunc_div|1 / 3 is 0 here"),
             (line["rfl"] + 1, 1, "type mismatch"), (line["b_imp_a"] + 2, 1, "aesop failed"),
             (line["vacuous"] + 3, 1, "linarith failed"), (line["counterexample"] + 2, 1, "Found a counter-example!")]
    (r,) = A.interpret(items, index, diags, ("vacuous", "counterexample"))
    assert r["scan"] == [["trunc_div", "1 / 3 is 0 here"]]
    assert r["fired"] == ["a_imp_b", "counterexample"]
    assert A.classify_pair(r["fired"]) == "a_stronger"
    # a statement that did not elaborate fires nothing
    (r2,) = A.interpret(items, index, [(line["scan"], 3, "FC|FCA0.t|missing|")], ("vacuous",))
    assert r2["fired"] == []


def test_audit_same_text_is_skipped_and_signature_cut():
    from faithcheck import audit as A
    s = "theorem t (f : ℕ → ℕ := fun x => x) : f 1 = 1 := by\n  sorry"
    assert A.signature(s) == "theorem t (f : ℕ → ℕ := fun x => x) : f 1 = 1"
    x = A.Item("t", "theorem t : (2 : ℕ) = answer(2) := by sorry")
    y = A.Item("t", "theorem t :\n  (2 : ℕ) = (2) := by sorry")
    assert A.pair_up({"t": x}, {"t": y}) == []
