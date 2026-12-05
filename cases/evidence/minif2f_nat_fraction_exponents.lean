/-
Evidence for four miniF2F-lean4 misformalizations (commit 5746b7d).
In each statement a literal fraction such as `1 / 3` is used as an exponent.
Without a type ascription it elaborates in ℕ, where `1 / 3 = 0`, so the power
is `x ^ 0 = 1`. Checked on live.lean-lang.org, Lean v4.37.0-rc2 + Mathlib
(2026-12-05): every `example` below elaborates with no error.
-/
import Mathlib
open BigOperators Real Nat Topology Rat

theorem mathd_algebra_208 :
  Real.sqrt 1000000 - 1000000^(1/3) = 900 := by sorry

theorem amc12a_2020_p13 (a b c : ℕ) (n : NNReal) (h₀ : n ≠ 1) (h₁ : 1 < a ∧ 1 < b ∧ 1 < c)
  (h₂ : (n * (n * n ^ (1 / c)) ^ (1 / b)) ^ (1 / a) = (n ^ 25) ^ (1 / 36)) : b = 3 := by sorry

theorem mathd_algebra_282 (f : ℝ → ℝ) (h₀ : ∀ x : ℝ, ¬ (Irrational x) → f x = abs (Int.floor x))
  (h₁ : ∀ x, Irrational x → f x = (Int.ceil x) ^ 2) :
  f (8 ^ (1 / 3)) + f (-Real.pi) + f (Real.sqrt 50) + f (9 / 2) = 79 := by sorry

/-- refuted_mathd_algebra_208: the left side is 1000 - 1 = 999. -/
example : ¬ type_of% @mathd_algebra_208 := by
  intro h
  have hs : Real.sqrt 1000000 = 1000 := by
    rw [show (1000000:ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  norm_num at h

/-- vacuous_mathd_algebra_275: the hypothesis says 1 = 1/5. -/
example (x : ℝ) (h : ((11:ℝ)^(1 / 4))^(3 * x - 3) = 1 / 5) : False := by
  norm_num at h

/-- refuted_amc12a_2020_p13: h₂ is 1 = 1, so b = 4 also satisfies the hypotheses. -/
example : ¬ type_of% @amc12a_2020_p13 := by
  intro h
  have := h 2 4 2 2 (by norm_num) (by norm_num) (by simp)
  omega

open Classical in
/-- refuted_mathd_algebra_282: f(8^(1/3)) = f(1) = 1, so the sum is 1 + 9 + 64 + 4 = 78. -/
example : ¬ type_of% @mathd_algebra_282 := by
  intro h
  have key := h (fun x => if Irrational x then (((Int.ceil x : ℤ) : ℝ) ^ 2) else (((|Int.floor x| : ℤ)) : ℝ))
    (fun x hx => by simp only [if_neg hx]) (fun x hx => by simp only [if_pos hx])
  have i1 : ¬ Irrational ((8:ℝ) ^ (1 / 3)) := by norm_num
  have i2 : Irrational (-Real.pi) := irrational_pi.neg
  have i3 : Irrational (Real.sqrt 50) := by
    rw [show (50:ℝ) = ((50:ℕ):ℝ) by norm_num, irrational_sqrt_natCast_iff]
    rintro ⟨r, hr⟩
    have : r ≤ 8 := by nlinarith
    interval_cases r <;> omega
  have i4 : ¬ Irrational ((9:ℝ) / 2) := by
    rw [show ((9:ℝ) / 2) = ((9/2 : ℚ) : ℝ) by push_cast; ring]
    exact Rat.not_irrational _
  have c2 : Int.ceil (-Real.pi) = -3 := by
    rw [Int.ceil_eq_iff]; constructor
    · have := Real.pi_lt_d2; push_cast; linarith
    · have := Real.pi_gt_three; push_cast; linarith
  have c3 : Int.ceil (Real.sqrt 50) = 8 := by
    rw [Int.ceil_eq_iff]; constructor
    · push_cast
      rw [show ((8:ℝ) - 1) = Real.sqrt 49 by rw [show (49:ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · push_cast
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have f4 : Int.floor ((9:ℝ) / 2) = 4 := by
    rw [Int.floor_eq_iff]; norm_num
  have f1 : Int.floor ((8:ℝ) ^ (1 / 3)) = 1 := by norm_num
  rw [if_neg i1, if_pos i2, if_pos i3, if_neg i4, c2, c3, f4, f1] at key
  norm_num at key
