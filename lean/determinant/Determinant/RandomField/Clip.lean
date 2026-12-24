/-
The unit vector `y / |y|` and the clipped vector `y / max(1, |y|)`.
-/
module

public import Determinant.Defs

/-!
# Clipped vectors

`dir y = y / |y|` is not Lipschitz in `y`; `clip y = y / max(1, |y|)` is 2-Lipschitz, and the two
differ little if `|y|` is close to one.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Determinant.Second

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A product of numbers in `[0, 1]` is at most one. -/
theorem mul_le_one_aux {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- `y / |y|`. -/
def dir (y : E) : E := ‖y‖⁻¹ • y

/-- `y / max(1, |y|)`. -/
def clip (y : E) : E := (max 1 ‖y‖)⁻¹ • y

omit [InnerProductSpace ℝ E] in
/-- The denominator in `clip` is positive. -/
theorem max_pos (y : E) : 0 < max 1 ‖y‖ := lt_max_of_lt_left one_pos

/-- The length of a clipped vector. -/
theorem norm_clip (y : E) : ‖clip y‖ = (max 1 ‖y‖)⁻¹ * ‖y‖ := by
  rw [clip, norm_smul, norm_inv, Real.norm_of_nonneg (max_pos y).le]

/-- Clipped vectors have length at most one. -/
theorem norm_clip_le_one (y : E) : ‖clip y‖ ≤ 1 := by
  rw [norm_clip, inv_mul_le_iff₀ (max_pos y), mul_one]
  exact le_max_right _ _

omit [InnerProductSpace ℝ E] in
/-- The factor in `clip` is at most one. -/
theorem inv_max_le_one (y : E) : (max 1 ‖y‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)

omit [InnerProductSpace ℝ E] in
/-- The factor in `clip` is not negative. -/
theorem inv_max_nonneg (y : E) : 0 ≤ (max 1 ‖y‖)⁻¹ := (inv_pos.2 (max_pos y)).le

/-- The clipping map is 2-Lipschitz. -/
theorem norm_clip_sub_clip_le (y y' : E) : ‖clip y - clip y'‖ ≤ 2 * ‖y - y'‖ := by
  have hp := max_pos y
  have hp' := max_pos y'
  have hsplit : clip y - clip y' =
      (max 1 ‖y‖)⁻¹ • (y - y') + ((max 1 ‖y‖)⁻¹ - (max 1 ‖y'‖)⁻¹) • y' := by
    simp only [clip, smul_sub, sub_smul]
    abel
  have h1 : ‖(max 1 ‖y‖)⁻¹ • (y - y')‖ ≤ ‖y - y'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_max_nonneg y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_max_le_one y)
  have h2 : ‖((max 1 ‖y‖)⁻¹ - (max 1 ‖y'‖)⁻¹) • y'‖ ≤ ‖y - y'‖ := by
    have h3 : |max 1 ‖y'‖ - max 1 ‖y‖| ≤ ‖y - y'‖ := by
      refine (abs_max_sub_max_le_max 1 ‖y'‖ 1 ‖y‖).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    have h4 : (max 1 ‖y‖)⁻¹ - (max 1 ‖y'‖)⁻¹ =
        (max 1 ‖y‖)⁻¹ * (max 1 ‖y'‖)⁻¹ * (max 1 ‖y'‖ - max 1 ‖y‖) := by
      field_simp
    rw [norm_smul, h4, norm_mul, norm_mul, Real.norm_of_nonneg (inv_max_nonneg y),
      Real.norm_of_nonneg (inv_max_nonneg y'), Real.norm_eq_abs]
    calc (max 1 ‖y‖)⁻¹ * (max 1 ‖y'‖)⁻¹ * |max 1 ‖y'‖ - max 1 ‖y‖| * ‖y'‖
        = (max 1 ‖y‖)⁻¹ * ((max 1 ‖y'‖)⁻¹ * ‖y'‖) * |max 1 ‖y'‖ - max 1 ‖y‖| := by ring
      _ ≤ 1 * 1 * ‖y - y'‖ := by
          have h5 := norm_clip_le_one y'
          rw [norm_clip] at h5
          have h6 := inv_max_nonneg y'
          gcongr
          exact inv_max_le_one y
      _ = _ := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The clipping map is continuous. -/
theorem continuous_clip : Continuous (clip : E → E) := by
  unfold clip
  exact (Continuous.inv₀ (by fun_prop) fun y => (max_pos y).ne').smul continuous_id

/-- Clipping commutes with linear isometries. -/
theorem clip_isometry (U : E ≃ₗᵢ[ℝ] E) (y : E) : clip (U y) = U (clip y) := by
  simp [clip]

/-- `dir y` has length at most one (it is zero for `y = 0`). -/
theorem norm_dir_le_one (y : E) : ‖dir y‖ ≤ 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

/-- `y = |y| dir y`. -/
theorem smul_dir (y : E) : ‖y‖ • dir y = y := by
  by_cases h : y = 0
  · simp [h, dir]
  · rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- Outside the unit ball `clip` and `dir` agree. -/
theorem clip_eq_dir {y : E} (h : 1 ≤ ‖y‖) : clip y = dir y := by
  rw [clip, max_eq_right h, dir]

/-- In the unit ball `clip y = y = |y| dir y`. -/
theorem clip_eq_smul {y : E} (h : ‖y‖ ≤ 1) : clip y = ‖y‖ • dir y := by
  rw [clip, max_eq_left h, smul_dir, inv_one, one_smul]

/-- Quadratic forms in `dir y` and `clip y`. -/
theorem abs_inner_dir_le (H : E →L[ℝ] E) (hH : ‖H‖ ≤ 1) (y : E) :
    |⟪dir y, H (dir y)⟫_ℝ| ≤ |⟪clip y, H (clip y)⟫_ℝ| + |‖y‖ ^ 2 - 1| := by
  rcases le_total 1 ‖y‖ with h | h
  · rw [clip_eq_dir h]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · have h1 : |⟪dir y, H (dir y)⟫_ℝ| ≤ 1 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h2 : ‖H (dir y)‖ ≤ 1 := (H.le_of_opNorm_le hH _).trans (by
        rw [one_mul]; exact norm_dir_le_one y)
      exact mul_le_one_aux (norm_nonneg _) (norm_dir_le_one y) h2
    rw [clip_eq_smul h, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ * ‖y‖),
      abs_of_nonpos (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 - 1 ≤ 0)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1)
      (by nlinarith [norm_nonneg y] : 0 ≤ 1 - ‖y‖ ^ 2)]

/-- Linear forms in `dir y` and `clip y`. -/
theorem abs_inner_dir_le' {h : E} (hh : ‖h‖ ≤ 1) (y : E) :
    |⟪dir y, h⟫_ℝ| ≤ |⟪clip y, h⟫_ℝ| + |‖y‖ ^ 2 - 1| := by
  rcases le_total 1 ‖y‖ with hy | hy
  · rw [clip_eq_dir hy]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · have h1 : |⟪dir y, h⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      (mul_le_one_aux (norm_nonneg _) (norm_dir_le_one y) hh)
    rw [clip_eq_smul hy, real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg y),
      abs_of_nonpos (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 - 1 ≤ 0)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy), norm_nonneg y,
      mul_nonneg (norm_nonneg y) (sub_nonneg.2 hy)]

/-- `|(H y, y)|` decreases under clipping. -/
theorem abs_inner_clip_le (h y : E) : |⟪clip y, h⟫_ℝ| ≤ |⟪y, h⟫_ℝ| := by
  rw [clip, real_inner_smul_left, abs_mul, abs_of_nonneg (inv_max_nonneg y)]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_max_le_one y)

/-- Quadratic forms in clipped vectors are 4-Lipschitz. -/
theorem abs_quad_clip_sub_le (H : E →L[ℝ] E) (hH : ‖H‖ ≤ 1) (y y' : E) :
    |⟪clip y, H (clip y)⟫_ℝ - ⟪clip y', H (clip y')⟫_ℝ| ≤ 4 * ‖y - y'‖ := by
  have h1 : ⟪clip y, H (clip y)⟫_ℝ - ⟪clip y', H (clip y')⟫_ℝ =
      ⟪clip y - clip y', H (clip y)⟫_ℝ + ⟪clip y', H (clip y - clip y')⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have h2 : ∀ z : E, ‖H z‖ ≤ ‖z‖ := fun z => by simpa using H.le_of_opNorm_le hH z
  have h3 := norm_clip_sub_clip_le y y'
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  have h4 : |⟪clip y - clip y', H (clip y)⟫_ℝ| ≤ ‖clip y - clip y'‖ * 1 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((h2 _).trans (norm_clip_le_one y)) (norm_nonneg _))
  have h5 : |⟪clip y', H (clip y - clip y')⟫_ℝ| ≤ 1 * ‖clip y - clip y'‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_clip_le_one y') (h2 _)
      (norm_nonneg _) zero_le_one)
  linarith

/-- Linear forms in clipped vectors are 2-Lipschitz. -/
theorem abs_lin_clip_sub_le {h : E} (hh : ‖h‖ ≤ 1) (y y' : E) :
    |⟪clip y, h⟫_ℝ - ⟪clip y', h⟫_ℝ| ≤ 2 * ‖y - y'‖ := by
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans (norm_clip_sub_clip_le y y')

end Determinant.Second
