/-
Elementary inequalities for the first state.
-/
module

public import Determinant.Spin.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numbers for the first state

The first state is the mean of two states with the densities `(1 ± a) ρ`, `a = N^(-1/3)`, and
occupation numbers at most one.  The losses in the energy are of the order `a² = N^(-2/3)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant

/-- `(1 - t)^(-2/d) ≤ 1 + 2 t` for `0 ≤ t ≤ 1/2`, `d ≥ 2`. -/
theorem one_sub_rpow_neg_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) ^ (-(2 : ℝ) / d) ≤ 1 + 2 * t := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 < 1 - t := by linarith
  have h3 : -1 ≤ -(2 : ℝ) / d := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  calc (1 - t) ^ (-(2 : ℝ) / d) ≤ (1 - t) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h2 (by linarith) h3
    _ = 1 / (1 - t) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 1 + 2 * t := by
        rw [div_le_iff₀ h2]
        nlinarith

/-- `(1 + a)^p + (1 - a)^p ≤ 2 + 2 a²` for `0 ≤ a ≤ 1`, `1 ≤ p ≤ 2`. -/
theorem one_add_rpow_add_one_sub_rpow_le {a p : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) : (1 + a) ^ p + (1 - a) ^ p ≤ 2 + 2 * a ^ 2 := by
  have h2 := rpow_le_quadratic (u := 1 + a) (by linarith) hp1 hp2
  have h3 := rpow_le_quadratic (u := 1 - a) (by linarith) hp1 hp2
  nlinarith [mul_nonneg (sub_nonneg.2 hp2) (sq_nonneg a)]

/-- The number `a = N^(-1/3)`. -/
theorem cbrt_facts {N : ℕ} (hN : 3 ≤ N) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ 2 ≤ 1 / 2 ∧
    a ^ 2 = (N : ℝ) ^ (-(2 : ℝ) / 3) ∧ a * N = (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  set c : ℝ := (N : ℝ) ^ ((2 : ℝ) / 3) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h0 _
  have hc3 : c ^ 3 = (N : ℝ) ^ 2 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_natCast]
    norm_num
  have hc2 : 2 ≤ c := by
    by_contra h
    have h4 : c ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ (not_le.1 h) hc0.le (by norm_num)
    nlinarith
  have h5 : ((N : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have h6 : (N : ℝ) ^ (-(2 : ℝ) / 3) = c⁻¹ := by
    rw [hc, ← Real.rpow_neg h0.le]
    norm_num
  have h7 : ((N : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 ≤ 1 / 2 := by
    rw [h5, h6, ← one_div]
    exact one_div_le_one_div_of_le two_pos hc2
  have h8 : 0 < (N : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
  refine ⟨(N : ℝ) ^ (-(1 : ℝ) / 3), h8, ?_, h7, h5, ?_⟩
  · nlinarith
  · rw [hc]
    nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add h0]
    norm_num

end Determinant
