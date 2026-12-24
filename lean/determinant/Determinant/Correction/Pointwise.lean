/-
Pointwise estimates for the normalization `z ↦ ‖z‖⁻¹ • z` near the unit sphere.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Pointwise estimates for `k = ‖u + ξ‖⁻¹`

Here `u` is a unit vector and `ξ` is small.  With `k' = ‖u + ξ'‖⁻¹` we show
`|k - 1| ≤ 2 ρ`, `|k - k'| ≤ 2 ‖ξ - ξ'‖` and `|k - k' + ⟪u, ξ - ξ'⟫| ≤ 5 ρ ‖ξ - ξ'‖`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Determinant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u ξ η : E} {ρ : ℝ}

omit [InnerProductSpace ℝ E] in
/-- `‖u + ξ‖` is close to one. -/
theorem abs_norm_add_sub_one_le (hu : ‖u‖ = 1) (hξ : ‖ξ‖ ≤ ρ) : |‖u + ξ‖ - 1| ≤ ρ := by
  have h := abs_norm_sub_norm_le (u + ξ) u
  rw [hu, add_sub_cancel_left] at h
  exact h.trans hξ

omit [InnerProductSpace ℝ E] in
/-- `|k - 1| ≤ 2 ρ`. -/
theorem abs_inv_norm_sub_one_le (hu : ‖u‖ = 1) (hξ : ‖ξ‖ ≤ ρ) (hρ : ρ ≤ 1 / 8) :
    |‖u + ξ‖⁻¹ - 1| ≤ 2 * ρ := by
  have h := abs_norm_add_sub_one_le hu hξ
  have hρ0 : 0 ≤ ρ := (norm_nonneg ξ).trans hξ
  generalize ‖u + ξ‖ = s at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hs : 0 < s := by linarith
  have e : s⁻¹ - 1 = (1 - s) / s := by field_simp
  rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_sub_comm]
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- `|k - k'| ≤ 2 ‖ξ - ξ'‖`. -/
theorem abs_inv_norm_sub_le (hu : ‖u‖ = 1) (hξ : ‖ξ‖ ≤ ρ) (hη : ‖η‖ ≤ ρ) (hρ : ρ ≤ 1 / 8) :
    |‖u + ξ‖⁻¹ - ‖u + η‖⁻¹| ≤ 2 * ‖ξ - η‖ := by
  have h := abs_norm_add_sub_one_le hu hξ
  have h' := abs_norm_add_sub_one_le hu hη
  have hd : |‖u + ξ‖ - ‖u + η‖| ≤ ‖ξ - η‖ := by
    have := abs_norm_sub_norm_le (u + ξ) (u + η)
    rwa [add_sub_add_left_eq_sub] at this
  generalize ‖u + ξ‖ = s at h hd ⊢
  generalize ‖u + η‖ = t at h' hd ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 h'
  have hs : 7 / 8 ≤ s := by linarith
  have ht : 7 / 8 ≤ t := by linarith
  have hst : 0 < s * t := by positivity
  have hst' : 1 / 2 ≤ s * t := by nlinarith
  have e : s⁻¹ - t⁻¹ = (t - s) / (s * t) := by field_simp
  rw [e, abs_div, abs_of_pos hst, div_le_iff₀ hst, abs_sub_comm]
  nlinarith [norm_nonneg (ξ - η)]

/-- The first order expansion: `|k - k' + ⟪u, ξ - ξ'⟫| ≤ 5 ρ ‖ξ - ξ'‖`. -/
theorem abs_inv_norm_sub_add_inner_le (hu : ‖u‖ = 1) (hξ : ‖ξ‖ ≤ ρ) (hη : ‖η‖ ≤ ρ)
    (hρ : ρ ≤ 1 / 8) :
    |‖u + ξ‖⁻¹ - ‖u + η‖⁻¹ + ⟪u, ξ - η⟫_ℝ| ≤ 5 * ρ * ‖ξ - η‖ := by
  have h := abs_norm_add_sub_one_le hu hξ
  have h' := abs_norm_add_sub_one_le hu hη
  have hρ0 : 0 ≤ ρ := (norm_nonneg ξ).trans hξ
  have hd : |‖u + ξ‖ - ‖u + η‖| ≤ ‖ξ - η‖ := by
    have := abs_norm_sub_norm_le (u + ξ) (u + η)
    rwa [add_sub_add_left_eq_sub] at this
  have hd' : |‖ξ‖ - ‖η‖| ≤ ‖ξ - η‖ := abs_norm_sub_norm_le ξ η
  have hi : ⟪u, ξ - η⟫_ℝ = ((‖u + ξ‖ ^ 2 - ‖u + η‖ ^ 2) - (‖ξ‖ ^ 2 - ‖η‖ ^ 2)) / 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_sub_right]; ring
  rw [hi]
  have hq : |(‖ξ‖ ^ 2 - ‖η‖ ^ 2) / 2| ≤ ρ * ‖ξ - η‖ := by
    have e : (‖ξ‖ ^ 2 - ‖η‖ ^ 2) / 2 = (‖ξ‖ + ‖η‖) / 2 * (‖ξ‖ - ‖η‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) hd' (abs_nonneg _) hρ0
  generalize ‖ξ‖ ^ 2 - ‖η‖ ^ 2 = q at hq ⊢
  generalize ‖u + ξ‖ = s at h hd ⊢
  generalize ‖u + η‖ = t at h' hd ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 h'
  have hs : 7 / 8 ≤ s := by linarith
  have ht : 7 / 8 ≤ t := by linarith
  have hst : 0 < s * t := by positivity
  have hst' : 49 / 64 ≤ s * t := by nlinarith
  have hm : |(s + t) / 2 - (s * t)⁻¹| ≤ 4 * ρ := by
    have e : (s + t) / 2 - (s * t)⁻¹ = ((s + t) / 2 - 1) + (s * t - 1) / (s * t) := by
      field_simp; ring
    have a1 : |(s + t) / 2 - 1| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |(s * t - 1) / (s * t)| ≤ 3 * ρ := by
      rw [abs_div, abs_of_pos hst, div_le_iff₀ hst]
      have : |s * t - 1| ≤ 17 / 8 * ρ := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      nlinarith
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have e : s⁻¹ - t⁻¹ + (s ^ 2 - t ^ 2 - q) / 2
      = ((s + t) / 2 - (s * t)⁻¹) * (s - t) - q / 2 := by
    field_simp; ring
  rw [e]
  have h5 : |((s + t) / 2 - (s * t)⁻¹) * (s - t)| ≤ 4 * ρ * ‖ξ - η‖ := by
    rw [abs_mul]
    exact mul_le_mul hm hd (abs_nonneg _) (by linarith)
  exact (abs_sub _ _).trans (by linarith)

end Determinant
