/-
The deterministic inequality for differences of renormalized vectors.
-/
module

public import Determinant.Defs

set_option autoImplicit false

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Determinant

/-- In a Euclidean space two unit vectors `a/|a|`, `b/|b|` satisfy
`(|a| + |b|) |a/|a| - b/|b|| ≤ 2 |a - b|` (Dunkl, Williams). -/
theorem First.norm_add_mul_norm_unit_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    (‖a‖ + ‖b‖) * ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ := by
  have hp : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hq : 0 < ‖b‖ := norm_pos_iff.2 hb
  refine le_of_sq_le_sq ?_ (by positivity)
  have hc : -(‖a‖ * ‖b‖) ≤ ⟪a, b⟫_ℝ := (abs_le.1 (abs_real_inner_le_norm a b)).1
  have h1 : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2 = 2 - 2 * (⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), abs_of_pos (inv_pos.2 hq)]
    field_simp
    ring
  rw [mul_pow, mul_pow, h1, norm_sub_sq_real]
  set c := ⟪a, b⟫_ℝ / (‖a‖ * ‖b‖) with hcdef
  have hcab : ⟪a, b⟫_ℝ = c * (‖a‖ * ‖b‖) := by rw [hcdef]; field_simp
  have hc1 : -1 ≤ c := by rw [hcdef, le_div_iff₀ (by positivity)]; linarith
  rw [hcab]
  nlinarith [mul_nonneg (sq_nonneg (‖a‖ - ‖b‖)) (by linarith : (0 : ℝ) ≤ 1 + c)]

/-- The case `|y'| ≤ |y|` of `norm_renorm_sub_le`. -/
private theorem First.norm_renorm_sub_le_aux {n N : ℕ} (L : Vec n →L[ℝ] Vec N) {y y' : Vec n}
    (h : L y ≠ 0) (h' : L y' ≠ 0) (hle : ‖y'‖ ≤ ‖y‖) :
    ‖renorm L y - renorm L y'‖ ≤ |‖y‖ - ‖y'‖| +
      2 * ‖L (y - y')‖ / (‖L (‖y‖⁻¹ • y)‖ + ‖L (‖y'‖⁻¹ • y')‖) := by
  have hy : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => h (by simp [h0])
  have hy' : 0 < ‖y'‖ := norm_pos_iff.2 fun h0 => h' (by simp [h0])
  have ha : 0 < ‖L y‖ := norm_pos_iff.2 h
  have hb : 0 < ‖L y'‖ := norm_pos_iff.2 h'
  have hsplit : renorm L y - renorm L y' = (‖y‖ - ‖y'‖) • (‖L y‖⁻¹ • L y) +
      ‖y'‖ • (‖L y‖⁻¹ • L y - ‖L y'‖⁻¹ • L y') := by
    simp only [renorm, div_eq_mul_inv, mul_smul, sub_smul, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne', mul_one,
      Real.norm_eq_abs]
  · have hD := First.norm_add_mul_norm_unit_sub_le h h'
    rw [map_smul, map_smul, norm_smul, norm_smul, norm_smul, norm_inv, norm_inv, norm_norm,
      norm_norm, map_sub, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hD
    have h1 : ‖y'‖ * (‖y‖⁻¹ * ‖L y‖ + ‖y'‖⁻¹ * ‖L y'‖) ≤ ‖L y‖ + ‖L y'‖ := by
      have h2 : ‖y'‖ * ‖y‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]; exact (div_le_one hy).2 hle
      have h3 : ‖y'‖ * ‖y'‖⁻¹ = 1 := mul_inv_cancel₀ hy'.ne'
      calc ‖y'‖ * (‖y‖⁻¹ * ‖L y‖ + ‖y'‖⁻¹ * ‖L y'‖)
          = (‖y'‖ * ‖y‖⁻¹) * ‖L y‖ + (‖y'‖ * ‖y'‖⁻¹) * ‖L y'‖ := by ring
        _ ≤ 1 * ‖L y‖ + 1 * ‖L y'‖ := by rw [h3]; gcongr
        _ = _ := by ring
    calc _ = ‖y'‖ * (‖y‖⁻¹ * ‖L y‖ + ‖y'‖⁻¹ * ‖L y'‖) *
          ‖‖L y‖⁻¹ • L y - ‖L y'‖⁻¹ • L y'‖ := by ring
      _ ≤ _ := by gcongr

/-- Difference of two renormalized vectors: the change of length plus the change of direction. -/
theorem norm_renorm_sub_le {n N : ℕ} (L : Vec n →L[ℝ] Vec N) {y y' : Vec n}
    (h : L y ≠ 0) (h' : L y' ≠ 0) :
    ‖renorm L y - renorm L y'‖ ≤ |‖y‖ - ‖y'‖| +
      2 * ‖L (y - y')‖ / (‖L (‖y‖⁻¹ • y)‖ + ‖L (‖y'‖⁻¹ • y')‖) := by
  rcases le_total ‖y'‖ ‖y‖ with hle | hle
  · exact First.norm_renorm_sub_le_aux L h h' hle
  · have := First.norm_renorm_sub_le_aux L h' h hle
    rwa [norm_sub_rev, abs_sub_comm, add_comm ‖L (‖y'‖⁻¹ • y')‖, map_sub,
      norm_sub_rev (L y') (L y), ← map_sub] at this

end Determinant
