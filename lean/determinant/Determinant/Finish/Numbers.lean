/-
The choice of the numbers for the last step.
-/
module

public import Determinant.Finish.Estimates

/-!
# The numbers of the last step

* `exists_small`: for large `N` the moment of the error is at most `(β N^(-2/3))^12`.
* `tan_low`, `tan_up`: the Gram matrix of `tan (4 α) cot t v` is between `1/2` and `2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Kinetic.Textbook

namespace Determinant.Finish

/-- For large `N` the numbers `α = N^(-1/3)` and `s = β α²` satisfy `Small`. -/
theorem exists_small (A : ℝ) (hA : 0 ≤ A) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ X : ℝ, X ≤ A * (N : ℝ) ^ (-9 : ℝ) →
      ∃ α : ℝ, Small A X N α (β * α ^ 2) := by
  refine ⟨max 4096 ⌈A ^ 2 / β ^ 12⌉₊, fun N hN hN1 X hX => ?_⟩
  have h1 : (4096 : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have h2 : A ^ 2 / β ^ 12 ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < N := by linarith
  set α : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3) with hα
  have hα0 : 0 < α := Real.rpow_pos_of_pos hN0 _
  have hp (j : ℕ) : α ^ j = (N : ℝ) ^ (-(1 : ℝ) / 3 * j) := (Real.rpow_mul_natCast hN0.le _ _).symm
  have h3 : α ^ 3 = (N : ℝ)⁻¹ := by
    rw [hp, ← Real.rpow_neg_one]; norm_num
  have h27 : α ^ 27 = (N : ℝ) ^ (-9 : ℝ) := by rw [hp]; norm_num
  have hα1 : α ≤ 1 / 16 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [h3]
    calc (N : ℝ)⁻¹ ≤ 4096⁻¹ := by gcongr
      _ = _ := by norm_num
  have hs : β * α ^ 2 ≤ 1 / 2 := by
    have h4 : α ^ 2 ≤ (1 / 16) ^ 2 := by gcongr
    have h5 : β * α ^ 2 ≤ 1 * (1 / 16) ^ 2 := by gcongr
    linarith
  refine ⟨α, hα0, hα1, by rw [hp]; norm_num, by positivity, hs, ?_⟩
  have h6 : A ^ 2 * α ^ 3 ≤ β ^ 12 := by
    rw [h3, ← div_eq_mul_inv, div_le_iff₀ hN0]
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  calc A * X ≤ A * (A * (N : ℝ) ^ (-9 : ℝ)) := by gcongr
    _ = A ^ 2 * α ^ 3 * α ^ 24 := by rw [← h27]; ring
    _ ≤ β ^ 12 * α ^ 24 := by gcongr
    _ = (β * α ^ 2) ^ 12 := by ring

section Trig

variable {α : ℝ}

/-- `sin² (4 α) ≤ 16 α²`. -/
theorem sin_sq_four_le (h : 0 < α) (h1 : α ≤ 1 / 16) : Real.sin (4 * α) ^ 2 ≤ 16 * α ^ 2 := by
  have h2 : 0 ≤ Real.sin (4 * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.two_le_pi])
  have h3 : Real.sin (4 * α) ≤ 4 * α := Real.sin_le (by positivity)
  calc Real.sin (4 * α) ^ 2 ≤ (4 * α) ^ 2 := by gcongr
    _ = _ := by ring

/-- `tan² = sin² / (1 - sin²)`. -/
theorem tan_sq_eq (x : ℝ) : Real.tan x ^ 2 = Real.sin x ^ 2 / (1 - Real.sin x ^ 2) := by
  rw [Real.tan_eq_sin_div_cos, div_pow, Real.cos_sq']

/-- `tan² (4 α) ≤ 32 α²`. -/
theorem tan_sq_four_le (h : 0 < α) (h1 : α ≤ 1 / 16) : Real.tan (4 * α) ^ 2 ≤ 32 * α ^ 2 := by
  have h2 := sin_sq_four_le h h1
  have h3 : α ^ 2 ≤ (1 / 16) ^ 2 := by gcongr
  rw [tan_sq_eq, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg α]

end Trig

section Bounds

variable {m c s Q q : ℝ}

/-- The upper bound of the Gram matrix of `v̂`. -/
theorem tan_up (hm : 0 < m) (hm1 : m ≤ 1 / 16) (hc : m ≤ c) (hs : 51 * s ≤ m / 100) (hq : 0 ≤ q)
    (hQ : |Q - (1 - m) * q| ≤ 51 * s * q) : c⁻¹ * (m / (1 - m)) * Q ≤ 2 * q := by
  have h1 := (abs_le.1 hQ).2
  have h2 : 0 < c := hm.trans_le hc
  have h3 : 0 < 1 - m := by linarith
  have h4 : c⁻¹ * (m / (1 - m)) * Q = m * Q / (c * (1 - m)) := by field_simp
  rw [h4, div_le_iff₀ (by positivity)]
  have h5 : Q ≤ 2 * (1 - m) * q := by nlinarith
  calc m * Q ≤ m * (2 * (1 - m) * q) := by gcongr
    _ ≤ c * (2 * (1 - m) * q) := by gcongr
    _ = _ := by ring

/-- The lower bound of the Gram matrix of `v̂`. -/
theorem tan_low (hm : 0 < m) (hm1 : m ≤ 1 / 16) (hc : m ≤ c) (hcs : c ≤ m + 51 * s)
    (hs : 51 * s ≤ m / 100) (hq : 0 ≤ q) (hQ : |Q - (1 - m) * q| ≤ 51 * s * q) :
    1 / 2 * q ≤ c⁻¹ * (m / (1 - m)) * Q := by
  have h1 := (abs_le.1 hQ).1
  have h2 : 0 < c := hm.trans_le hc
  have h3 : 0 < 1 - m := by linarith
  have h4 : c⁻¹ * (m / (1 - m)) * Q = m * Q / (c * (1 - m)) := by field_simp
  rw [h4, le_div_iff₀ (by positivity)]
  have h5 : 9 / 10 * q ≤ Q := by nlinarith
  have h6 : c * (1 - m) ≤ 101 / 100 * m := by nlinarith
  calc 1 / 2 * q * (c * (1 - m)) ≤ 1 / 2 * q * (101 / 100 * m) := by gcongr
    _ ≤ m * (9 / 10 * q) := by nlinarith [mul_nonneg hm.le hq]
    _ ≤ m * Q := by gcongr

/-- The Gram matrix of `U` differs from `1 - c` by a small multiple of `c`. -/
theorem close_of_close {c₀ : ℝ} (hc : m ≤ c) (hcs : c ≤ m + 51 * s) (hs : 102 * s ≤ c₀ * m)
    (hc₀ : 0 ≤ c₀) (hq : 0 ≤ q) (hQ : |Q - (1 - m) * q| ≤ 51 * s * q) :
    |Q - (1 - c) * q| ≤ c₀ * c * q := by
  have h1 : 102 * s * q ≤ c₀ * c * q := by
    refine mul_le_mul_of_nonneg_right (hs.trans ?_) hq
    gcongr
  have h2 : (c - m) * q ≤ 51 * s * q := mul_le_mul_of_nonneg_right (by linarith) hq
  have h3 : 0 ≤ (c - m) * q := mul_nonneg (by linarith) hq
  rw [abs_le] at hQ ⊢
  constructor <;> linarith [hQ.1, hQ.2]

end Bounds

end Determinant.Finish
