/-
Corrected statements (namespace FIX, V2FIX) and two false statements introduced by miniF2F-v2 (namespace V2).

Checked on live.lean-lang.org, Lean v4.37.0-rc2 with Mathlib, 2026-12-05: every `example` below
elaborates with no error. Everything after `import Mathlib` is byte-identical to the checked text
(sha256 f699d7f73bba3ee600c940de595dac041e2417182bd0509ce6e628215ed4906f).
-/
import Mathlib

namespace FIX
open BigOperators Real Nat Topology Rat
theorem aime_1984_p5 (a b : ℝ) (hab : 0 < a ∧ 0 < b) (h₀ : Real.logb 8 a + Real.logb 4 (b ^ 2) = 5)
  (h₁ : Real.logb 8 b + Real.logb 4 (a ^ 2) = 7) : a * b = 512 := by sorry
theorem aime_1988_p3 (x : ℝ) (h₀ : 1 < x)
  (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.logb 2 x ^ 2 = 27 := by sorry
theorem mathd_algebra_437 (x y : ℝ) (n : ℤ) (h₀ : x ^ 3 = -45) (h₁ : y ^ 3 = -101) (h₂ : ↑n < x)
  (h₃ : y < ↑n) : n = -4 := by sorry
theorem mathd_algebra_314
  (n : ℕ)
  (h₀ : n = 11) :
  (1 / 4 : ℝ)^(n + 1) * 2^(2 * n) = 1 / 4 := by sorry
theorem algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778
  (r : ℝ)
  (hr : 0 < r)
  (h₀ : r^(1 / 3: ℝ) + 1 / r^(1 / 3: ℝ) = 3) :
  r^3 + 1 / r^3 = 5778 := by sorry
end FIX

namespace V2
open BigOperators Real Nat Rat Finset
theorem numbertheory_notequiv2i2jasqbsqdiv8
  (a b : ℤ):
  ¬ (Even a ∧ Even b) ↔ 8 ∣ a ^ 2 + b ^ 2 := by sorry
theorem imo_1959_p1 : ∀ n : ℕ, Irreducible ((21 * n + 4) / (14 * n + 3)) := by sorry
end V2
namespace V2FIX
open BigOperators Real Nat Rat Finset
theorem numbertheory_notequiv2i2jasqbsqdiv8 :
  ¬ ∀ a b : ℤ, (Even a ∧ Even b) ↔ 8 ∣ a ^ 2 + b ^ 2 := by sorry
theorem imo_1959_p1 (n : ℕ) : Nat.gcd (21 * n + 4) (14 * n + 3) = 1 := by sorry
end V2FIX

-- miniF2F-v2 numbertheory_notequiv2i2jasqbsqdiv8: false at a = b = 0
example : ¬ type_of% @V2.numbertheory_notequiv2i2jasqbsqdiv8 := by
  intro h
  have := h 0 0
  simp at this

-- miniF2F-v2 imo_1959_p1: false, the division is in ℕ (4 / 3 = 1) and 1 is not irreducible
example : ¬ type_of% @V2.imo_1959_p1 := by
  intro h
  have := h 0
  norm_num at this

-- the corrected statements are true (where that is quick to show)
example : type_of% @FIX.mathd_algebra_314 := by
  intro n h
  subst h
  norm_num

example : type_of% @FIX.mathd_algebra_437 := by
  intro x y n h₀ h₁ h₂ h₃
  have mono : StrictMono (fun a : ℝ => a ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  have hx : x < -3 := by
    by_contra hc
    push_neg at hc
    have : (-3:ℝ) ^ 3 ≤ x ^ 3 := mono.monotone hc
    norm_num at this
    linarith
  have hy : -5 < y := by
    by_contra hc
    push_neg at hc
    have : y ^ 3 ≤ (-5:ℝ) ^ 3 := mono.monotone hc
    norm_num at this
    linarith
  have h1 : (n:ℝ) < -3 := lt_trans h₂ hx
  have h2 : (-5:ℝ) < n := lt_trans hy h₃
  have h1' : n < -3 := by exact_mod_cast h1
  have h2' : -5 < n := by exact_mod_cast h2
  omega

example : type_of% @V2FIX.numbertheory_notequiv2i2jasqbsqdiv8 := by
  intro h
  have := (h 2 0).mp ⟨by norm_num, by norm_num⟩
  norm_num at this

example : type_of% @V2FIX.imo_1959_p1 := by
  intro n
  have h : 3 * (14 * n + 3) = 2 * (21 * n + 4) + 1 := by ring
  rw [← Nat.dvd_one]
  have h1 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 2 * (21 * n + 4) := Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) 2
  have h2 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 2 * (21 * n + 4) + 1 := by
    rw [← h]
    exact Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 3
  exact (Nat.dvd_add_right h1).mp h2
