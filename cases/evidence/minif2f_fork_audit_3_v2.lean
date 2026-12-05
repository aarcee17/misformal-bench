/-
Two more false statements introduced by miniF2F-v2, and their corrections.
V2.mathd_numbertheory_780 only elaborates with Lean's default `autoImplicit true`, which is what the v2 evaluation setup uses.

Checked on live.lean-lang.org, Lean v4.37.0-rc2 with Mathlib, 2026-12-05: every `example` below
elaborates with no error. Everything after `import Mathlib` is byte-identical to the checked text
(sha256 deb80878f7fd5ce2db1b8ec6f560200302346901768e9c31a1c3d677ec6c82c9).
-/
import Mathlib

namespace V2
open BigOperators Real Nat Rat Finset
theorem mathd_numbertheory_780
  (m : ℕ)
  (h₀ : 10 ≤ m ∧ m ≤ 99)
  (h₂ : ∃ (x:ZMod m), (x = 6⁻¹))
  (h₃: x ≡ (6)^2 [MOD m]) :
  m = 43 := by sorry
theorem mathd_algebra_393
  (f : ℝ → ℝ)
  (h₀: f = fun x ↦ 4 * x ^ 3 + 1) :
  f⁻¹ 33 = 2 := by sorry
end V2
namespace V2FIX
theorem mathd_numbertheory_780 (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1)
  (h₃ : (x - 6 ^ 2) % m = 0) : m = 43 := by sorry
theorem mathd_algebra_393 (σ : Equiv ℝ ℝ) (h₀ : ∀ x, σ.1 x = 4 * x ^ 3 + 1) : σ.2 33 = 2 := by sorry
end V2FIX

-- miniF2F-v2 mathd_numbertheory_780: false. The x in h₃ is not the x bound in h₂; it is a new,
-- auto-bound natural number, so h₂ and h₃ hold for every m (take x = 36).
example : ¬ type_of% @V2.mathd_numbertheory_780 := by
  intro h
  have := h (x := 36) 10 ⟨by norm_num, by norm_num⟩ ⟨_, rfl⟩ rfl
  omega

-- miniF2F-v2 mathd_algebra_393: false. On a function, f⁻¹ is the pointwise reciprocal, not the inverse function.
example : ¬ type_of% @V2.mathd_algebra_393 := by
  intro h
  have := h (fun x => 4 * x ^ 3 + 1) rfl
  revert this
  norm_num [Pi.inv_apply]

-- the corrected mathd_algebra_393 is true
example : type_of% @V2FIX.mathd_algebra_393 := by
  intro σ h₀
  have h2 : σ.1 2 = 33 := by rw [h₀]; norm_num
  have : σ.2 (σ.1 2) = 2 := σ.left_inv 2
  rw [h2] at this
  exact this
