/-
The angle of a round at one point.
-/
module

public import Determinant.TwoPoint

/-!
# The angle at one point

Let `t = ang e f = min (π/2) (4 √(|e| + f))` with `e ≥ -1` and `f ≥ 0`.  The weight `e + sin² t` is
not negative and at most `17 (|e| + f)`, and `sin² t` is at most twice the weight unless `t = π/2`.
For `f = k + α²` the weight differs from `sin² (4α) (1 + e)` by at most `17 (|e| + k)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant

variable {e k α : ℝ}

/-- `cos² t ≤ 1 + e`. -/
theorem cos_sq_ang_le {f : ℝ} (he : -1 ≤ e) (hf : 0 ≤ f) : Real.cos (ang e f) ^ 2 ≤ 1 + e := by
  rcases ang_eq_or_le e hf with h | h
  · rw [h, Real.cos_pi_div_two]
    linarith
  · linarith [Real.sin_sq_add_cos_sq (ang e f), neg_abs_le e, abs_nonneg e]

/-- The weight `e + sin² t` is not negative. -/
theorem weight_nonneg {f : ℝ} (he : -1 ≤ e) (hf : 0 ≤ f) : 0 ≤ e + Real.sin (ang e f) ^ 2 := by
  linarith [cos_sq_ang_le he hf, Real.sin_sq_add_cos_sq (ang e f)]

/-- `sin² t ≤ 16 (|e| + f)`. -/
theorem sin_sq_ang_le {f : ℝ} (hf : 0 ≤ f) : Real.sin (ang e f) ^ 2 ≤ 16 * (|e| + f) :=
  sin_ang_sq_le e hf

/-- The weight `e + sin² t` is at most `17 (|e| + f)`. -/
theorem weight_le {f : ℝ} (hf : 0 ≤ f) : e + Real.sin (ang e f) ^ 2 ≤ 17 * (|e| + f) := by
  linarith [sin_sq_ang_le (e := e) hf, le_abs_self e]

/-- `sin² t` is at most twice the weight if `sin² t < 1`. -/
theorem sin_sq_le_weight {f : ℝ} (hf : 0 ≤ f) (h : Real.sin (ang e f) ^ 2 < 1) :
    Real.sin (ang e f) ^ 2 ≤ 2 * (e + Real.sin (ang e f) ^ 2) := by
  rcases ang_eq_or_le e hf with h1 | h1
  · rw [h1, Real.sin_pi_div_two] at h
    norm_num at h
  · linarith [neg_abs_le e, abs_nonneg e]

/-- `t ≥ 4α` for `f = k + α²`. -/
theorem four_mul_le_ang (hk : 0 ≤ k) (hα : 0 ≤ α) (hα1 : α ≤ 1 / 4) :
    4 * α ≤ ang e (k + α ^ 2) := by
  refine le_min (by linarith [Real.pi_gt_three]) ?_
  have h1 : α ≤ √(|e| + (k + α ^ 2)) :=
    (abs_of_nonneg hα).ge.trans (Real.abs_le_sqrt (by linarith [abs_nonneg e]))
  linarith

/-- `6 α² ≤ sin² (4α)`. -/
theorem six_mul_sq_le (hα : 0 ≤ α) (hα1 : α ≤ 1 / 4) : 6 * α ^ 2 ≤ Real.sin (4 * α) ^ 2 := by
  have h1 : 2 / Real.pi * (4 * α) ≤ Real.sin (4 * α) :=
    Real.mul_le_sin (by linarith) (by linarith [Real.pi_gt_three])
  have h2 : 5 / 2 * α ≤ 2 / Real.pi * (4 * α) := by
    have h3 : 5 / 2 ≤ 2 / Real.pi * 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d2]
    calc 5 / 2 * α ≤ 2 / Real.pi * 4 * α := by gcongr
      _ = _ := by ring
  nlinarith [sq_nonneg α]

/-- `0 ≤ sin² t - sin² s ≤ t² - s²` for `0 ≤ s ≤ t ≤ π/2`. -/
theorem sin_sq_sub_sin_sq_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi / 2) :
    0 ≤ Real.sin t ^ 2 - Real.sin s ^ 2 ∧ Real.sin t ^ 2 - Real.sin s ^ 2 ≤ t ^ 2 - s ^ 2 := by
  have h1 : Real.sin t ^ 2 - Real.sin s ^ 2 = Real.sin (t - s) * Real.sin (t + s) := by
    rw [Real.sin_sub, Real.sin_add]
    linear_combination Real.sin s ^ 2 * Real.sin_sq_add_cos_sq t -
      Real.sin t ^ 2 * Real.sin_sq_add_cos_sq s
  have h2 : 0 ≤ Real.sin (t - s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : 0 ≤ Real.sin (t + s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [h1]
  refine ⟨mul_nonneg h2 h3, ?_⟩
  calc Real.sin (t - s) * Real.sin (t + s) ≤ (t - s) * (t + s) :=
        mul_le_mul (Real.sin_le (by linarith)) (Real.sin_le (by linarith)) h3 (by linarith)
    _ = t ^ 2 - s ^ 2 := by ring

/-- The angle squared is at most `16 (|e| + f)`. -/
theorem ang_sq_le_sixteen (e : ℝ) {f : ℝ} (hf : 0 ≤ f) : ang e f ^ 2 ≤ 16 * (|e| + f) := by
  calc ang e f ^ 2 ≤ (4 * √(|e| + f)) ^ 2 :=
        pow_le_pow_left₀ (ang_nonneg e f) (min_le_right _ _) 2
    _ = 16 * (|e| + f) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

/-- `sin² t` differs from `sin² (4α)` by at most `16 (|e| + k)` for `f = k + α²`. -/
theorem sin_sq_ang_sub (hk : 0 ≤ k) (hα : 0 ≤ α) (hα1 : α ≤ 1 / 4) :
    0 ≤ Real.sin (ang e (k + α ^ 2)) ^ 2 - Real.sin (4 * α) ^ 2 ∧
      Real.sin (ang e (k + α ^ 2)) ^ 2 - Real.sin (4 * α) ^ 2 ≤ 16 * (|e| + k) := by
  have h1 := sin_sq_sub_sin_sq_le (by linarith) (four_mul_le_ang (e := e) hk hα hα1) (ang_le _ _)
  have h2 := ang_sq_le_sixteen e (f := k + α ^ 2) (by positivity)
  exact ⟨h1.1, h1.2.trans (by linarith)⟩

/-- The weight differs from `sin² (4α) (1 + e)` by at most `17 (|e| + k)` for `f = k + α²`. -/
theorem abs_weight_sub_le (hk : 0 ≤ k) (hα : 0 ≤ α) (hα1 : α ≤ 1 / 4) :
    |e + Real.sin (ang e (k + α ^ 2)) ^ 2 - Real.sin (4 * α) ^ 2 * (1 + e)| ≤
      17 * (|e| + k) := by
  obtain ⟨h1, h2⟩ := sin_sq_ang_sub (e := e) hk hα hα1
  have h3 := Real.sin_sq_le_one (4 * α)
  have h4 : |e * (1 - Real.sin (4 * α) ^ 2)| ≤ |e| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.sin (4 * α) ^ 2)]
    exact mul_le_of_le_one_right (abs_nonneg e) (by linarith [sq_nonneg (Real.sin (4 * α))])
  rw [show e + Real.sin (ang e (k + α ^ 2)) ^ 2 - Real.sin (4 * α) ^ 2 * (1 + e) =
    (Real.sin (ang e (k + α ^ 2)) ^ 2 - Real.sin (4 * α) ^ 2) +
      e * (1 - Real.sin (4 * α) ^ 2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h1]
  linarith

end Determinant
