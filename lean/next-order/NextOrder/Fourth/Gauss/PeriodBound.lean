module

public import NextOrder.Fourth.Gauss.PathRoot
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The periods: independence of the right end, bounds (F1)

The integral `side f X` over the path, its elementary rules, Cauchy's theorem between two vertical
sides, and the bound of all periods by powers of the logarithm and of `κ + λ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss

/-! ### Rules for the integral over the path -/

section Side

variable {f g : ℂ → ℂ} {X : ℝ}

theorem G2.mem_right {y : ℝ} (hy : y ∈ Icc 0 Real.pi) : (X : ℂ) + y * Complex.I ∈ pathSet X :=
  Or.inl ⟨by simp, by simpa using hy⟩

theorem G2.mem_top {x : ℝ} (hx : x ∈ Icc (-2) X) : (x : ℂ) + Real.pi * Complex.I ∈ pathSet X :=
  Or.inr (Or.inl ⟨by simp, by simpa using hx⟩)

theorem G2.mem_left {y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    ((-2 : ℝ) : ℂ) + y * Complex.I ∈ pathSet X :=
  Or.inr (Or.inr ⟨by simp, by simpa using hy⟩)

theorem G2.int_right (hf : ContinuousOn f (pathSet X)) :
    IntervalIntegrable (fun y : ℝ => f (X + y * Complex.I)) volume 0 Real.pi := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le Real.pi_pos.le]
  exact hf.comp (by fun_prop) fun y hy => G2.mem_right hy

theorem G2.int_left (hf : ContinuousOn f (pathSet X)) :
    IntervalIntegrable (fun y : ℝ => f (((-2 : ℝ) : ℂ) + y * Complex.I)) volume 0 Real.pi := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le Real.pi_pos.le]
  exact hf.comp (by fun_prop) fun y hy => G2.mem_left hy

theorem G2.int_top (hX : -2 ≤ X) (hf : ContinuousOn f (pathSet X)) :
    IntervalIntegrable (fun x : ℝ => f (x + Real.pi * Complex.I)) volume (-2) X := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hX]
  exact hf.comp (by fun_prop) fun y hy => G2.mem_top hy

theorem G2.side_congr (hX : -2 ≤ X) (h : ∀ τ ∈ pathSet X, f τ = g τ) : side f X = side g X := by
  unfold side
  congr 1
  · congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun y hy => h _ (G2.mem_right ?_)
      rwa [uIcc_of_le Real.pi_pos.le] at hy
    · refine intervalIntegral.integral_congr fun y hy => h _ (G2.mem_top ?_)
      rwa [uIcc_of_le hX] at hy
  · congr 1
    refine intervalIntegral.integral_congr fun y hy => h _ (G2.mem_left ?_)
    rwa [uIcc_of_le Real.pi_pos.le] at hy

theorem G2.side_const_mul (c : ℂ) : side (fun τ => c * f τ) X = c * side f X := by
  simp only [side, intervalIntegral.integral_const_mul]; ring

theorem G2.side_add (hX : -2 ≤ X) (hf : ContinuousOn f (pathSet X))
    (hg : ContinuousOn g (pathSet X)) :
    side (fun τ => f τ + g τ) X = side f X + side g X := by
  simp only [side]
  rw [intervalIntegral.integral_add (G2.int_right hf) (G2.int_right hg),
    intervalIntegral.integral_add (G2.int_top hX hf) (G2.int_top hX hg),
    intervalIntegral.integral_add (G2.int_left hf) (G2.int_left hg)]
  ring

/-- The integral of a derivative along the path. -/
theorem G2.side_deriv {F F' : ℂ → ℂ} (hX : -2 ≤ X) (hF : ∀ τ ∈ pathSet X, HasDerivAt F (F' τ) τ)
    (hF' : ContinuousOn F' (pathSet X)) : side F' X = F (-2) - F X := by
  have h1 : Complex.I * ∫ y : ℝ in (0 : ℝ)..Real.pi, F' (X + y * Complex.I) =
      F (X + Real.pi * Complex.I) - F X := by
    rw [← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((X : ℂ) + y * Complex.I))
      (f' := fun y : ℝ => Complex.I * F' ((X : ℂ) + y * Complex.I))
      (a := 0) (b := Real.pi) (fun y hy => ?_) ((G2.int_right hF').const_mul _)
    · rw [this]; simp
    · rw [uIcc_of_le Real.pi_pos.le] at hy
      have h2 : HasDerivAt (fun y : ℝ => (X : ℂ) + y * Complex.I) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (X : ℂ)
      exact (HasDerivAt.comp y (hF _ (G2.mem_right hy)) h2).congr_deriv (mul_comm _ _)
  have h2 : Complex.I * ∫ y : ℝ in (0 : ℝ)..Real.pi, F' (((-2 : ℝ) : ℂ) + y * Complex.I) =
      F (((-2 : ℝ) : ℂ) + Real.pi * Complex.I) - F (-2) := by
    rw [← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F (((-2 : ℝ) : ℂ) + y * Complex.I))
      (f' := fun y : ℝ => Complex.I * F' (((-2 : ℝ) : ℂ) + y * Complex.I))
      (a := 0) (b := Real.pi) (fun y hy => ?_) ((G2.int_left hF').const_mul _)
    · rw [this]; simp
    · rw [uIcc_of_le Real.pi_pos.le] at hy
      have h2 : HasDerivAt (fun y : ℝ => ((-2 : ℝ) : ℂ) + y * Complex.I) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
          ((-2 : ℝ) : ℂ)
      exact (HasDerivAt.comp y (hF _ (G2.mem_left hy)) h2).congr_deriv (mul_comm _ _)
  have h3 : ∫ x : ℝ in (-2 : ℝ)..X, F' (x + Real.pi * Complex.I) =
      F (X + Real.pi * Complex.I) - F (((-2 : ℝ) : ℂ) + Real.pi * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + Real.pi * Complex.I)) (fun x hx => ?_) (G2.int_top hX hF')
    rw [uIcc_of_le hX] at hx
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) + Real.pi * Complex.I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (Real.pi * Complex.I)
    exact (HasDerivAt.comp x (hF _ (G2.mem_top hx)) h2).congr_deriv (mul_one _)
  rw [side, h1, h2, h3]; ring

theorem G2.norm_side_le {C : ℝ} (hX : -2 ≤ X) (h : ∀ τ ∈ pathSet X, ‖f τ‖ ≤ C) :
    ‖side f X‖ ≤ C * (X + 2 + 2 * Real.pi) := by
  have h1 : ‖∫ y : ℝ in (0 : ℝ)..Real.pi, f (X + y * Complex.I)‖ ≤ C * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => h _ (G2.mem_right ?_)
    rw [uIoc_of_le Real.pi_pos.le] at hy; exact Ioc_subset_Icc_self hy
  have h2 : ‖∫ y : ℝ in (0 : ℝ)..Real.pi, f (((-2 : ℝ) : ℂ) + y * Complex.I)‖ ≤
      C * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => h _ (G2.mem_left ?_)
    rw [uIoc_of_le Real.pi_pos.le] at hy; exact Ioc_subset_Icc_self hy
  have h3 : ‖∫ x : ℝ in (-2 : ℝ)..X, f (x + Real.pi * Complex.I)‖ ≤ C * |X - -2| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => h _ (G2.mem_top ?_)
    rw [uIoc_of_le hX] at hy; exact Ioc_subset_Icc_self hy
  rw [sub_zero, abs_of_nonneg Real.pi_pos.le] at h1 h2
  rw [abs_of_nonneg (by linarith)] at h3
  refine (norm_sub_le _ _).trans ?_
  have h4 := norm_sub_le (Complex.I * ∫ y : ℝ in (0 : ℝ)..Real.pi, f (X + y * Complex.I))
    (∫ x : ℝ in (-2 : ℝ)..X, f (x + Real.pi * Complex.I))
  rw [norm_mul, Complex.norm_I, one_mul] at *
  linarith

theorem G2.perAt_congr (hX : -2 ≤ X) (h : ∀ τ ∈ pathSet X, f τ = g τ) :
    perAt f X = perAt g X := by
  rw [perAt, perAt, G2.side_congr hX fun τ hτ => by rw [h τ hτ]]

theorem G2.perAt_const_mul (c : ℝ) : perAt (fun τ => c * f τ) X = c * perAt f X := by
  have : (fun τ => (c : ℂ) * f τ / (2 * τ)) = fun τ => (c : ℂ) * (f τ / (2 * τ)) := by
    funext τ; ring
  rw [perAt, perAt, this, G2.side_const_mul, Complex.im_ofReal_mul]; ring

theorem G2.continuousOn_div (hX : 8 ≤ X) (hf : ContinuousOn f (pathSet X)) :
    ContinuousOn (fun τ => f τ / (2 * τ)) (pathSet X) :=
  hf.div (by fun_prop) fun _ hτ => mul_ne_zero two_ne_zero (G2.ne_zero hX hτ)

theorem G2.perAt_add (hX : 8 ≤ X) (hf : ContinuousOn f (pathSet X))
    (hg : ContinuousOn g (pathSet X)) :
    perAt (fun τ => f τ + g τ) X = perAt f X + perAt g X := by
  have : (fun τ => (f τ + g τ) / (2 * τ)) = fun τ => f τ / (2 * τ) + g τ / (2 * τ) := by
    funext τ; ring
  rw [perAt, perAt, perAt, this, G2.side_add (by linarith) (G2.continuousOn_div hX hf)
    (G2.continuousOn_div hX hg), Complex.add_im, add_div]

theorem G2.perAt_comb (hX : 8 ≤ X) (c e : ℝ) (hf : ContinuousOn f (pathSet X))
    (hg : ContinuousOn g (pathSet X)) :
    perAt (fun τ => c * f τ + e * g τ) X = c * perAt f X + e * perAt g X := by
  rw [G2.perAt_add (f := fun τ => c * f τ) (g := fun τ => e * g τ) hX (continuousOn_const.mul hf)
    (continuousOn_const.mul hg), G2.perAt_const_mul, G2.perAt_const_mul]

/-- **Independence of the right end** for functions which are analytic between two vertical sides
and real on the axis. -/
theorem G2.perAt_eq_of_analytic {X₀ : ℝ} (h0 : 8 ≤ X₀) (hX : X₀ ≤ X)
    (hf : ∀ τ : ℂ, X₀ ≤ τ.re → τ.im ∈ Icc 0 Real.pi → DifferentiableAt ℂ f τ)
    (hr : ∀ x : ℝ, X₀ ≤ x → (f x).im = 0)
    (hi : IntervalIntegrable (fun x : ℝ => f (x + Real.pi * Complex.I) /
      (2 * (x + Real.pi * Complex.I))) volume (-2) X₀) :
    perAt f X = perAt f X₀ := by
  set F : ℂ → ℂ := fun τ => f τ / (2 * τ) with hF
  have hne (τ : ℂ) (h : X₀ ≤ τ.re) : τ ≠ 0 := by rintro rfl; norm_num at h; linarith
  have hFd (τ : ℂ) (h : X₀ ≤ τ.re) (h' : τ.im ∈ Icc 0 Real.pi) : DifferentiableAt ℂ F τ :=
    (hf τ h h').div (by fun_prop) (mul_ne_zero two_ne_zero (hne τ h))
  have hre : ((X₀ : ℂ)).re = X₀ := Complex.ofReal_re _
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (X₀ : ℂ)
    ((X : ℂ) + Real.pi * Complex.I) (fun τ hτ => by
      have h1 := hτ.1; have h2 := hτ.2
      simp only [mem_preimage, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at h1 h2
      rw [uIcc_of_le hX] at h1; rw [uIcc_of_le Real.pi_pos.le] at h2
      exact (hFd τ h1.1 h2).differentiableWithinAt)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at key
  have h1 : (∫ x : ℝ in X₀..X, F x).im = 0 := by
    have : ∫ x : ℝ in X₀..X, F x = ((∫ x : ℝ in X₀..X, (F x).re : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hX] at hx
      apply Complex.ext
      · simp
      · have h2 : f x = ((f x).re : ℂ) := by
          apply Complex.ext <;> simp [hr x hx.1]
        have h3 : F x = (((f x).re / (2 * x) : ℝ) : ℂ) := by
          simp only [hF]; rw [h2]; push_cast; simp
        rw [h3, Complex.ofReal_im, Complex.ofReal_im]
    rw [this, Complex.ofReal_im]
  have h2 : ∫ x : ℝ in (-2 : ℝ)..X, F (x + Real.pi * Complex.I) =
      (∫ x : ℝ in (-2 : ℝ)..X₀, F (x + Real.pi * Complex.I)) +
        ∫ x : ℝ in X₀..X, F (x + Real.pi * Complex.I) := by
    refine (intervalIntegral.integral_add_adjacent_intervals hi ?_).symm
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    rw [uIcc_of_le hX] at hx
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := F) (f := fun x : ℝ => (x : ℂ) + Real.pi * Complex.I)
      (hFd _ (by simpa using hx.1) (by simpa using Real.pi_pos.le)).continuousAt (by fun_prop)
  rw [perAt, perAt, ← sub_eq_zero, ← sub_div, ← Complex.sub_im]
  have h3 : side F X - side F X₀ = -∫ x : ℝ in X₀..X, F x := by
    rw [side, side, h2]; linear_combination key
  rw [h3, Complex.neg_im, h1]; simp

end Side

/-! ### The integrands -/

theorem G2.differentiableAt_mono (a b : ℕ) (m : ℤ) {κ lam : ℝ} {τ : ℂ} (h0 : τ ≠ 0)
    (h : pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (mono a b m κ lam) τ := by
  have h1 := (G2.hasDerivAt_rp h0 h).differentiableAt
  exact (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ => Complex.exp (-(b : ℂ) * τ) * τ ^ a) τ).mul
    (h1.zpow (Or.inl (G2.rp_ne_zero h0 h)))

theorem G2.continuousOn_mono (a b : ℕ) (m : ℤ) {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (h : 0 < κ + lam) {X : ℝ} (hX : xc κ lam ≤ X) :
    ContinuousOn (mono a b m κ lam) (pathSet X) := fun _ hτ =>
  (G2.differentiableAt_mono a b m (G2.ne_zero ((G2.xc_ge h (by linarith)).trans hX) hτ)
    (pp_div_mem_slitPlane hκ hκ2 hl hl1 h hX hτ)).continuousAt.continuousWithinAt

theorem G2.mono_im (a b : ℕ) (m : ℤ) {κ lam x : ℝ} (h : 0 ≤ (pp κ lam x / (x : ℂ) ^ 2).re) :
    (mono a b m κ lam x).im = 0 := by
  rw [mono, G2.rp_ofReal h]
  have : Complex.exp (-(b : ℂ) * x) = ((Real.exp (-(b : ℝ) * x) : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  norm_cast

/-- The periods do not depend on the right end `X` of the path. -/
theorem perAt_eq_per (a b : ℕ) (m : ℤ) {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) {X : ℝ} (hX : xc κ lam ≤ X) :
    perAt (mono a b m κ lam) X = per κ lam (mono a b m κ lam) := by
  have h8 := G2.xc_ge h (by linarith)
  refine G2.perAt_eq_of_analytic h8 hX (fun τ h1 h2 => ?_) (fun x hx => ?_) ?_
  · have h0 : τ ≠ 0 := by rintro rfl; norm_num at h1; linarith
    exact G2.differentiableAt_mono a b m h0 (Or.inl (re_pp_div_pos hκ hκ2 hl hl1 h h1 h2))
  · exact G2.mono_im a b m (re_pp_div_pos hκ hκ2 hl hl1 h (τ := x) (by simpa using hx)
      (by simpa using Real.pi_pos.le)).le
  · exact G2.int_top (f := fun τ => mono a b m κ lam τ / (2 * τ)) (by linarith)
      (G2.continuousOn_div h8 (G2.continuousOn_mono a b m hκ hκ2 hl hl1 h le_rfl))

theorem act_eq (κ lam : ℝ) : act κ lam = -per κ lam (mono 0 0 1 κ lam) - √lam / 2 := by
  have : (fun τ => -rp κ lam τ) = fun τ => ((-1 : ℝ) : ℂ) * mono 0 0 1 κ lam τ := by
    funext τ; simp [mono]
  rw [act, this, per, G2.perAt_const_mul, per]; ring

theorem jac_eq (κ lam : ℝ) : jac κ lam = per κ lam (mono 1 0 (-1) κ lam) / 2 := by
  have : (fun τ => τ / (2 * rp κ lam τ)) =
      fun τ => ((1 / 2 : ℝ) : ℂ) * mono 1 0 (-1) κ lam τ := by
    funext τ
    simp only [mono, CharP.cast_eq_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, pow_one,
      zpow_neg, zpow_one, div_eq_mul_inv, mul_inv]
    push_cast; ring
  rw [jac, this, per, G2.perAt_const_mul, per]; ring

theorem xi_eq {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : 0 < κ + lam) : xi κ lam =
      per κ lam (mono 1 1 (-1) κ lam) / 3 - per κ lam (mono 2 1 (-1) κ lam) / 6 := by
  have : (fun τ => -(Complex.exp (-τ) * τ * (τ - 2)) / (6 * rp κ lam τ)) =
      fun τ => ((1 / 3 : ℝ) : ℂ) * mono 1 1 (-1) κ lam τ +
        ((-1 / 6 : ℝ) : ℂ) * mono 2 1 (-1) κ lam τ := by
    funext τ
    simp only [mono, Nat.cast_one, neg_mul, one_mul, pow_one, zpow_neg, zpow_one, div_eq_mul_inv,
      mul_inv]
    push_cast; ring
  have hc (a b : ℕ) (m : ℤ) := G2.continuousOn_mono a b m hκ hκ2 hl hl1 h le_rfl
  rw [xi, this, per, G2.perAt_comb (G2.xc_ge h (by linarith)) _ _ (hc _ _ _) (hc _ _ _), per, per]
  ring

/-! ### The bound F1 -/

/-- `ℓ = 1 + log(3/(κ+λ)) ≥ 1`, `xc ≤ 12 ℓ`. -/
theorem G2.ell_ge {κ lam : ℝ} (h : 0 < κ + lam) (h3 : κ + lam ≤ 3) :
    1 ≤ 1 + Real.log (3 / (κ + lam)) ∧ xc κ lam ≤ 12 * (1 + Real.log (3 / (κ + lam))) := by
  have h1 : 0 ≤ Real.log (3 / (κ + lam)) := Real.log_nonneg (by rw [one_le_div h]; exact h3)
  have h2 : Real.log (3 / (κ + lam)) = Real.log 3 + Real.log (1 / (κ + lam)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h4 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨by linarith, ?_⟩
  rw [xc]; linarith

/-- The size of `p`, `e^{-τ}` and `τ` on the path. -/
theorem G2.path_bounds : ∃ C ≥ (1 : ℝ), ∀ κ lam : ℝ, 0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 →
    0 < κ + lam → ∀ τ ∈ pathSet (xc κ lam),
      κ + lam ≤ C * ‖pp κ lam τ‖ ∧ ‖Complex.exp (-τ)‖ ≤ C * ‖pp κ lam τ‖ ∧
      ‖pp κ lam τ‖ ≤ C * (1 + Real.log (3 / (κ + lam))) ∧
      ‖τ‖ ≤ C * (1 + Real.log (3 / (κ + lam))) := by
  obtain ⟨c, hc, H⟩ := pp_lower
  refine ⟨161 + 8 / c, by have : 0 < 8 / c := by positivity
                          linarith, fun κ lam hκ hκ2 hl hl1 h τ hτ => ?_⟩
  obtain ⟨H1, H2, H3⟩ := H κ lam hκ hκ2 hl hl1 h
  have h3 : κ + lam ≤ 3 := by linarith
  have h8 := G2.xc_ge h h3
  obtain ⟨hell, hxc⟩ := G2.ell_ge h h3
  set l := 1 + Real.log (3 / (κ + lam))
  have hc8 : 0 < 8 / c := by positivity
  have hpi := Real.pi_lt_d2
  have hmk : τ = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im τ).symm
  have hre : -2 ≤ τ.re ∧ τ.re ≤ xc κ lam ∧ 0 ≤ τ.im ∧ τ.im ≤ Real.pi := by
    have := Real.pi_pos
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, h1.le, h2.1, h2.2⟩
    · exact ⟨h2.1, h2.2, by rw [h1]; exact this.le, h1.le⟩
    · exact ⟨h1.ge, by linarith, h2.1, h2.2⟩
  have he : ‖Complex.exp (-τ)‖ = Real.exp (-τ.re) := by rw [Complex.norm_exp]; simp
  have he8 : Real.exp (-τ.re) ≤ 8 :=
    (Real.exp_le_exp.2 (by linarith)).trans G2.exp_two.2.le
  have hn : ‖τ‖ ≤ 16 * l := by
    refine (Complex.norm_le_abs_re_add_abs_im τ).trans ?_
    rw [abs_of_nonneg hre.2.2.1]
    have : |τ.re| ≤ 12 * l := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hup : ‖pp κ lam τ‖ ≤ 161 * l := by
    have h1 : ‖pp κ lam τ‖ ≤ lam + κ * ‖τ‖ + ‖τ‖ * Real.exp (-τ.re) := by
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (lam : ℂ) (κ * τ)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hκ,
        Real.norm_of_nonneg hl] at this
      rw [norm_mul, he]; linarith
    have h2 := norm_nonneg τ
    nlinarith [mul_le_mul_of_nonneg_right hκ2 h2, mul_le_mul_of_nonneg_left he8 h2]
  -- the lower bound
  have hlow : c * (κ + lam) ≤ 3 * ‖pp κ lam τ‖ ∧ c * Real.exp (-τ.re) ≤ 8 * ‖pp κ lam τ‖ := by
    have hN := norm_nonneg (pp κ lam τ)
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h4 := H3 τ.re h1.ge τ.im h2
      rw [← hmk] at h4
      have h5 := G2.mul_exp_small h h3 h1.ge
      have h6 := Real.exp_pos (-τ.re)
      have h7 : κ + lam ≤ τ.re * κ + lam := by nlinarith
      have h9 := mul_le_mul_of_nonneg_left h7 hc.le
      have h10 : Real.exp (-τ.re) ≤ κ + lam := by nlinarith
      have h11 := mul_le_mul_of_nonneg_left h10 hc.le
      constructor <;> linarith
    · have h4 := H1 τ.re h2.1
      rw [← h1, ← hmk] at h4
      have h6 := Real.exp_pos (-τ.re)
      have h7 : κ + Real.exp (-τ.re) + lam ≤ (1 + |τ.re|) * (κ + Real.exp (-τ.re)) + lam := by
        nlinarith [mul_nonneg (abs_nonneg τ.re) (add_nonneg hκ h6.le)]
      have h9 := (mul_le_mul_of_nonneg_left h7 hc.le).trans h4
      have := mul_nonneg hc.le hκ
      have := mul_nonneg hc.le hl
      have := mul_nonneg hc.le h6.le
      constructor <;> linarith
    · have h4 := H2 τ.im h2
      rw [← h1, ← hmk] at h4
      constructor <;> nlinarith
  have hN := norm_nonneg (pp κ lam τ)
  have hl0 : 0 ≤ 8 / c * l := by positivity
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · have : κ + lam ≤ 8 / c * ‖pp κ lam τ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    linarith
  · rw [he]
    have : Real.exp (-τ.re) ≤ 8 / c * ‖pp κ lam τ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    linarith

/-- `|√p|^m = |p|^{m/2}`. -/
theorem G2.norm_rp_zpow (κ lam : ℝ) {τ : ℂ} (h0 : τ ≠ 0) (m : ℤ) :
    ‖rp κ lam τ ^ m‖ = ‖pp κ lam τ‖ ^ ((m : ℝ) / 2) := by
  have h1 : ‖pp κ lam τ‖ = ‖rp κ lam τ‖ ^ (2 : ℝ) := by
    rw [← rp_sq κ lam h0, norm_pow]; norm_cast
  rw [h1, ← Real.rpow_mul (norm_nonneg _), norm_zpow, ← Real.rpow_intCast]
  congr 1; ring

/-- Real powers of a number between `σ/C` and `C ℓ`. -/
theorem G2.rpow_bound {C N s l : ℝ} (hC : 1 ≤ C) (hs : 0 < s) (hl : 1 ≤ l) (h1 : s ≤ C * N)
    (h2 : N ≤ C * l) (e : ℝ) :
    N ^ e ≤ C ^ ⌈|e|⌉₊ * l ^ ⌈|e|⌉₊ * s ^ (min e 0) := by
  have hN : 0 < N := by
    by_contra h; push Not at h; nlinarith
  rcases le_total 0 e with he | he
  · rw [min_eq_right he, Real.rpow_zero, mul_one, ← mul_pow, abs_of_nonneg he]
    calc N ^ e ≤ (C * l) ^ e := Real.rpow_le_rpow hN.le h2 he
      _ ≤ (C * l) ^ (⌈e⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  · rw [min_eq_left he, abs_of_nonpos he]
    have h3 : s / C ≤ N := by rw [div_le_iff₀ (by linarith)]; linarith
    calc N ^ e ≤ (s / C) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) h3 he
      _ = C ^ (-e) * s ^ e := by
        rw [Real.div_rpow hs.le (by linarith), Real.rpow_neg (by linarith)]; ring
      _ ≤ C ^ (⌈-e⌉₊ : ℝ) * s ^ e := by
        gcongr
        exact Nat.le_ceil _
      _ = C ^ ⌈-e⌉₊ * 1 * s ^ e := by rw [Real.rpow_natCast, mul_one]
      _ ≤ _ := by gcongr; exact one_le_pow₀ hl

/-- F1.  All periods are bounded by powers of the logarithm and of `κ + λ`.  `a = 0` (derivatives in
`λ`) and `m = 1` (the action) are included, and `κ` up to `2`. -/
theorem per_bound (a b : ℕ) (m : ℤ) (hab : b ≤ a) : ∃ (C : ℝ) (K : ℕ), ∀ κ lam : ℝ,
    0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    |per κ lam (mono a b m κ lam)| ≤
      C * (1 + Real.log (3 / (κ + lam))) ^ K * (κ + lam) ^ (min ((b : ℝ) + m / 2) 0) := by
  have _ := hab
  obtain ⟨C, hC, H⟩ := G2.path_bounds
  set e : ℝ := (b : ℝ) + m / 2 with he
  refine ⟨22 * (C ^ b * C ^ a * C ^ ⌈|e|⌉₊), a + ⌈|e|⌉₊ + 1, fun κ lam hκ hκ2 hl hl1 h => ?_⟩
  have h3 : κ + lam ≤ 3 := by linarith
  have h8 := G2.xc_ge h h3
  obtain ⟨hell, hxc⟩ := G2.ell_ge h h3
  have H' := H κ lam hκ hκ2 hl hl1 h
  set l := 1 + Real.log (3 / (κ + lam))
  set s := κ + lam
  set B : ℝ := C ^ b * C ^ a * C ^ ⌈|e|⌉₊ * l ^ (a + ⌈|e|⌉₊) * s ^ (min e 0) with hB
  have hC0 : 0 < C := by linarith
  have hl0 : 0 < l := by linarith
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ τ ∈ pathSet (xc κ lam), ‖mono a b m κ lam τ / (2 * τ)‖ ≤ B := by
    intro τ hτ
    obtain ⟨b1, b2, b3, b4⟩ := H' τ hτ
    have h0 := G2.ne_zero h8 hτ
    have h2 := G2.two_le_norm h8 hτ
    have hN : 0 < ‖pp κ lam τ‖ := by
      by_contra hn; push Not at hn; nlinarith
    have e1 : ‖Complex.exp (-(b : ℂ) * τ)‖ ≤ C ^ b * ‖pp κ lam τ‖ ^ (b : ℝ) := by
      have : Complex.exp (-(b : ℂ) * τ) = Complex.exp (-τ) ^ b := by
        rw [← Complex.exp_natCast_mul]; congr 1; ring
      rw [this, norm_pow, Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) b2 b
    have e2 : ‖mono a b m κ lam τ‖ ≤ B := by
      rw [mono, norm_mul, norm_mul, norm_pow, G2.norm_rp_zpow κ lam h0]
      calc ‖Complex.exp (-(b : ℂ) * τ)‖ * ‖τ‖ ^ a * ‖pp κ lam τ‖ ^ ((m : ℝ) / 2)
          ≤ (C ^ b * ‖pp κ lam τ‖ ^ (b : ℝ)) * (C * l) ^ a * ‖pp κ lam τ‖ ^ ((m : ℝ) / 2) := by
            gcongr
        _ = C ^ b * C ^ a * l ^ a * ‖pp κ lam τ‖ ^ e := by
            rw [he, Real.rpow_add hN, mul_pow]; ring
        _ ≤ C ^ b * C ^ a * l ^ a * (C ^ ⌈|e|⌉₊ * l ^ ⌈|e|⌉₊ * s ^ (min e 0)) := by
            gcongr
            exact G2.rpow_bound hC h hell b1 b3 e
        _ = B := by rw [hB, pow_add]; ring
    rw [norm_div, norm_mul, Complex.norm_two]
    exact (div_le_self (norm_nonneg _) (by linarith)).trans e2
  have h4 := G2.norm_side_le (by linarith) hbd
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  rw [per, perAt, abs_div, abs_of_pos Real.pi_pos]
  calc |(side (fun τ => mono a b m κ lam τ / (2 * τ)) (xc κ lam)).im| / Real.pi
      ≤ |(side (fun τ => mono a b m κ lam τ / (2 * τ)) (xc κ lam)).im| :=
        div_le_self (abs_nonneg _) (by linarith)
    _ ≤ B * (xc κ lam + 2 + 2 * Real.pi) := (Complex.abs_im_le_norm _).trans h4
    _ ≤ B * (22 * l) := by gcongr; linarith
    _ = _ := by rw [hB]; ring

end NextOrder.Fourth.Gauss
