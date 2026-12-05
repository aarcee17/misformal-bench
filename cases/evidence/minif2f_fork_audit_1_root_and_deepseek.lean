/-
Nine statements from the miniF2F root repository (yangky11/miniF2F-lean4 @ 5746b7d) and from the
DeepSeek-Prover-V1.5 copy (@ 2c4ba91, identical in Goedel-Prover), plus one from miniF2F-v2 (@ 905eca8).
Namespace DS holds the statements as they are in the DeepSeek copy (old `∑ x in s` syntax updated to `∈`).

Checked on live.lean-lang.org, Lean v4.37.0-rc2 with Mathlib, 2026-12-05: every `example` below
elaborates with no error. Everything after `import Mathlib` is byte-identical to the checked text
(sha256 cffc12e07cb0cb45b8fad8ea2d3bfec3848cc3362b41628677d14a53fecdfa10).
-/
import Mathlib

namespace DS
open BigOperators Real Nat Topology Rat
theorem aime_1984_p5 (a b : ℝ) (h₀ : Real.logb 8 a + Real.logb 4 (b ^ 2) = 5)
  (h₁ : Real.logb 8 b + Real.logb 4 (a ^ 2) = 7) : a * b = 512 := by sorry
theorem aime_1988_p3 (x : ℝ) (h₀ : 0 < x)
  (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.logb 2 x ^ 2 = 27 := by sorry
theorem mathd_algebra_437 (x y : ℝ) (n : ℤ) (h₀ : x ^ 3 = -45) (h₁ : y ^ 3 = -101) (h₂ : x < n)
  (h₃ : ↑n < y) : n = -4 := by sorry
theorem mathd_algebra_314 (n : ℕ) (h₀ : n = 11) : (1 / 4) ^ (n + 1) * 2 ^ (2 * n) = 1 / 4 := by sorry
theorem mathd_algebra_247 (t s : ℝ) (n : ℤ) (h₀ : t = 2 * s - s ^ 2) (h₁ : s = n ^ 2 - 2 ^ n + 1)
  (n) (_ : n = 3) : t = 0 := by sorry
theorem induction_sum_odd (n : ℕ) : (∑ k ∈ Finset.range n, 2 * k) + 1 = n ^ 2 := by sorry
theorem mathd_numbertheory_35 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∣ Nat.sqrt 196) :
    (∑ k ∈ S, k) = 24 := by sorry
theorem algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778 (r : ℝ)
    (h₀ : r ^ ((1 : ℝ) / 3) + 1 / r ^ ((1 : ℝ) / 3) = 3) : r ^ 3 + 1 / r ^ 3 = 5778 := by sorry
end DS
namespace V2
open BigOperators Real Nat Rat Finset
theorem mathd_algebra_437 (n : ℤ) (h₀ : -(45 ^ (1/3)) ≤ n) (h₁ : n ≤ -(101 ^ (1/3))) : n = -4 := by sorry
end V2

-- P1 aime_1984_p5: false, a = -64, b = 8 (Real.logb sees |a|)
example : ¬ type_of% @DS.aime_1984_p5 := by
  intro h
  have h64 : Real.logb 8 (-64) = 2 := by
    rw [Real.logb_neg_eq_logb, show (64:ℝ) = 8 ^ (2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have h4a : Real.logb 4 ((8:ℝ) ^ 2) = 3 := by
    rw [show (8:ℝ) ^ 2 = 4 ^ (3:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have h8 : Real.logb 8 8 = 1 := Real.logb_self_eq_one (by norm_num)
  have h4b : Real.logb 4 ((-64:ℝ) ^ 2) = 6 := by
    rw [show (-64:ℝ) ^ 2 = 4 ^ (6:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have := h (-64) 8 (by rw [h64, h4a]; norm_num) (by rw [h8, h4b]; norm_num)
  norm_num at this

-- P2 aime_1988_p3: false at x = 1 (both sides of h₁ are 0)
example : ¬ type_of% @DS.aime_1988_p3 := by
  intro h
  have := h 1 (by norm_num) (by simp)
  norm_num at this

-- P3 mathd_algebra_437: vacuous, x < n < y contradicts x^3 = -45 > y^3 = -101
example : type_of% @DS.mathd_algebra_437 := by
  intro x y n h₀ h₁ h₂ h₃
  exfalso
  have hxy : x < y := lt_trans h₂ h₃
  have : x ^ 3 < y ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hxy
  linarith

-- P4 mathd_algebra_437 in miniF2F-v2: false, n = -1
example : ¬ type_of% @V2.mathd_algebra_437 := by
  intro h
  have := h (-1) (by norm_num) (by norm_num)
  norm_num at this

-- P5 mathd_algebra_314: true only because 1 / 4 = 0 in ℕ (0 = 0)
example : type_of% @DS.mathd_algebra_314 := by
  intro n h
  subst h
  norm_num

-- P7 mathd_algebra_247 (DeepSeek copy): false, the second binder (n) shadows n
example : ¬ type_of% @DS.mathd_algebra_247 := by
  intro h
  have := h 1 1 2 (by norm_num) (by norm_num) 3 rfl
  norm_num at this

-- P8 induction_sum_odd (DeepSeek copy): false at n = 0
example : ¬ type_of% @DS.induction_sum_odd := by
  intro h
  have := h 0
  simp at this

-- P9 mathd_numbertheory_35 (DeepSeek copy): vacuous, h₀ says every n divides 14
example : type_of% @DS.mathd_numbertheory_35 := by
  intro S h₀
  exfalso
  have h14 : Nat.sqrt 196 = 14 := by rw [show 196 = 14 * 14 by norm_num]; exact Nat.sqrt_eq 14
  have := h₀ 3
  rw [h14] at this
  omega

-- P6 algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778: false for a negative r
example : ¬ type_of% @DS.algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778 := by
  intro h
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set s : ℝ := 3 + Real.sqrt 5 with hs
  have hs0 : 0 < s := by positivity
  have hs3 : 0 < s ^ 3 := by positivity
  have hr : (-(s ^ 3) : ℝ) < 0 := by linarith
  have key : (-(s ^ 3) : ℝ) ^ ((1:ℝ) / 3) = s / 2 := by
    rw [Real.rpow_def_of_neg hr, Real.log_neg_eq_log, Real.log_pow, show (1:ℝ) / 3 * Real.pi = Real.pi / 3 by ring, Real.cos_pi_div_three]
    rw [show ((3:ℕ):ℝ) * Real.log s * (1 / 3) = Real.log s by push_cast; ring, Real.exp_log hs0]
    ring
  have hquad : s ^ 2 = 6 * s - 4 := by rw [hs]; nlinarith [hsq]
  have h3 : s / 2 + 1 / (s / 2) = 3 := by
    have hne : s ≠ 0 := hs0.ne'
    field_simp
    nlinarith [hquad]
  have := h (-(s ^ 3)) (by rw [key]; exact h3)
  have hneg : (-(s ^ 3)) ^ 3 < 0 := by nlinarith [pow_pos hs3 3]
  have hneg2 : 1 / (-(s ^ 3)) ^ 3 < 0 := one_div_neg.mpr hneg
  linarith
