/-
Inequalities for real numbers used in the slack theorem.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Real numbers

* `rpow_add_rpow_le`: `(1+s)^a + (1-s)^a ≤ 2 + C s²`.
* `slack_optimize`: from `s Z ≤ C (j + s² b)` for all small `s > 0` to `Z ≤ C' (√(j b) + j)`.
* `mul_log_sub_log_sq_le`: `x y (log x - log y)² ≤ (x - y)²`.
* `integral_sin_mul_sq_ge`: the average of `sin² (b r)` over `b ∈ [b₀, 2 b₀]` is at least `1/4` if
  `b₀ r ≥ 2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant

/-- `(1+s)^a + (1-s)^a ≤ 2 + C s²` for `|s| ≤ 1` and `a ≥ 0`. -/
theorem rpow_add_rpow_le {a s : ℝ} (ha : 0 ≤ a) (hs : |s| ≤ 1) :
    (1 + s) ^ a + (1 - s) ^ a ≤ 2 + a ^ 2 * Real.exp (a ^ 2 / 2) * s ^ 2 := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have h1 : (1 + s) ^ a ≤ Real.exp (s * a) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp s]) ha
  have h2 : (1 - s) ^ a ≤ Real.exp (-(s * a)) := by
    rw [← neg_mul, Real.exp_mul]
    exact Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp (-s)]) ha
  have h3 := Real.cosh_le_exp_half_sq (s * a)
  rw [Real.cosh_eq] at h3
  set u : ℝ := (s * a) ^ 2 / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hs3 : s ^ 2 ≤ 1 := by nlinarith
  have hu1 : u ≤ a ^ 2 / 2 := by
    rw [hu, mul_pow]
    nlinarith [sq_nonneg a]
  have h4 : Real.exp u ≤ 1 + u * Real.exp u := by
    have h5 := Real.add_one_le_exp (-u)
    have h6 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos u]
  have h7 : u * Real.exp u ≤ u * Real.exp (a ^ 2 / 2) := by gcongr
  have h8 : 2 * (u * Real.exp (a ^ 2 / 2)) = a ^ 2 * Real.exp (a ^ 2 / 2) * s ^ 2 := by
    rw [hu]; ring
  linarith

/-- The best choice of `s` in `s Z ≤ C (j + s² b)`, `0 < s ≤ s₀`, together with `Z ≤ L b`. -/
theorem slack_optimize {Z j b C₁ L s₀ : ℝ} (hj : 0 ≤ j) (hb : 0 ≤ b) (hC : 0 ≤ C₁) (hL : 0 ≤ L)
    (hs₀ : 0 < s₀) (h1 : Z ≤ L * b)
    (h2 : ∀ s, 0 < s → s ≤ s₀ → s * Z ≤ C₁ * (j + s ^ 2 * b)) :
    Z ≤ (2 * C₁ + L / s₀ ^ 2) * (√(j * b) + j) := by
  have hL' : 0 ≤ L / s₀ ^ 2 := by positivity
  have hr : 0 ≤ √(j * b) := Real.sqrt_nonneg _
  rcases hj.eq_or_lt with rfl | hj'
  · suffices h : Z ≤ 0 by simpa using h
    by_contra hZ
    push Not at hZ
    set s : ℝ := min s₀ (Z / (2 * (C₁ * b + 1))) with hs
    have hq : 0 < 2 * (C₁ * b + 1) := by positivity
    have hs0 : 0 < s := lt_min hs₀ (by positivity)
    have h3 := h2 s hs0 (min_le_left _ _)
    have h4 : s * (2 * (C₁ * b + 1)) ≤ Z := (le_div_iff₀ hq).1 (min_le_right _ _)
    have h5 : s * Z ≤ s * (C₁ * b * s) := by
      refine h3.trans (le_of_eq ?_)
      ring
    have h6 : Z ≤ C₁ * b * s := le_of_mul_le_mul_left h5 hs0
    nlinarith
  by_cases hjb : j ≤ s₀ ^ 2 * b
  · have hb' : 0 < b := by
      rcases hb.eq_or_lt with rfl | h
      · linarith
      · exact h
    set s : ℝ := √(j / b) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = j / b := Real.sq_sqrt (by positivity)
    have hs1 : s ≤ s₀ := by
      rw [hs, Real.sqrt_le_iff]
      exact ⟨hs₀.le, by rwa [div_le_iff₀ hb']⟩
    have h3 := h2 s hs0 hs1
    have h4 : j = s ^ 2 * b := by rw [hs2]; field_simp
    have h5 : √(j * b) = s * b := by
      rw [show j * b = (s * b) ^ 2 by rw [mul_pow, hs2]; field_simp]
      exact Real.sqrt_sq (by positivity)
    have h6 : s * Z ≤ s * (2 * C₁ * (s * b)) := by
      refine h3.trans (le_of_eq ?_)
      nth_rw 1 [h4]
      ring
    have h7 : Z ≤ 2 * C₁ * (s * b) := le_of_mul_le_mul_left h6 hs0
    rw [← h5] at h7
    refine h7.trans ?_
    gcongr <;> linarith
  · push Not at hjb
    have h3 : b ≤ j / s₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc Z ≤ L * (j / s₀ ^ 2) := h1.trans (by gcongr)
      _ = L / s₀ ^ 2 * j := by ring
      _ ≤ _ := by gcongr <;> linarith

/-- `x y (log x - log y)² ≤ (x - y)²` for `x, y ≥ 0`. -/
theorem mul_log_sub_log_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y * (Real.log x - Real.log y) ^ 2 ≤ (x - y) ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul]; positivity
  rcases hy.eq_or_lt with rfl | hy
  · simp only [mul_zero, zero_mul]; positivity
  have ha := Real.sqrt_pos.2 hx
  have hb := Real.sqrt_pos.2 hy
  have ha2 := Real.sq_sqrt hx.le
  have hb2 := Real.sq_sqrt hy.le
  set a := √x
  set b := √y
  have h1 : Real.log x - Real.log y = 2 * Real.log (a / b) := by
    rw [← ha2, ← hb2, Real.log_pow, Real.log_pow, Real.log_div ha.ne' hb.ne']
    push_cast; ring
  have h2 (v : ℝ) : v ^ 2 ≤ Real.sinh v ^ 2 := by
    rcases le_total 0 v with h | h
    · have := Real.self_le_sinh_iff.2 h
      gcongr
    · have h3 := Real.self_le_sinh_iff.2 (neg_nonneg.2 h)
      rw [Real.sinh_neg] at h3
      nlinarith
  have h3 := h2 (Real.log (a / b))
  rw [Real.sinh_log (by positivity)] at h3
  rw [h1]
  calc x * y * (2 * Real.log (a / b)) ^ 2 = 4 * (x * y) * Real.log (a / b) ^ 2 := by ring
    _ ≤ 4 * (x * y) * ((a / b - (a / b)⁻¹) / 2) ^ 2 := by gcongr
    _ = (x - y) ^ 2 := by
      rw [← ha2, ← hb2]
      field_simp
      ring

/-- `b₀/4 ≤ ∫_{b₀}^{2b₀} sin² (b r) db` if `b₀ r ≥ 2`. -/
theorem integral_sin_mul_sq_ge {b₀ r : ℝ} (hb : 0 < b₀) (hr : 2 ≤ b₀ * r) :
    b₀ / 4 ≤ ∫ b in b₀..2 * b₀, Real.sin (b * r) ^ 2 := by
  have hr0 : 0 < r := by
    by_contra h
    push Not at h
    nlinarith
  have h1 (t : ℝ) : |Real.sin t * Real.cos t| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t + Real.cos t),
      sq_nonneg (Real.sin t - Real.cos t)]
  rw [intervalIntegral.integral_comp_mul_right (fun t => Real.sin t ^ 2) hr0.ne', integral_sin_sq,
    smul_eq_mul]
  have h2 := (abs_le.1 (h1 (b₀ * r))).1
  have h3 := (abs_le.1 (h1 (2 * b₀ * r))).2
  rw [inv_mul_eq_div, le_div_iff₀ hr0]
  nlinarith

end Determinant
