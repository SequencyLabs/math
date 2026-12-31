import Results.Exchange.Corrector.Base
import Results.Exchange.Corrector.Slab
import Results.Exchange.Calculus
import Results.Exchange.Repulsion

/-! Derivatives of the smoothed position, of `w = (star - c)·e`, and of `log f`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Cor

/-! ### General facts -/

/-- The derivative of the distance to a point. -/
theorem hasFDerivAt_dist {c y : E3} (hy : y ≠ c) :
    HasFDerivAt (fun u => ‖u - c‖) (innerSL ℝ (‖y - c‖⁻¹ • (y - c))) y := by
  have h0 : y - c ≠ 0 := sub_ne_zero.2 hy
  have hn : ‖y - c‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 := ((hasFDerivAt_id y).sub_const c).norm_sq
  have h2 := h1.sqrt (pow_ne_zero 2 (show ‖id y - c‖ ≠ 0 from hn))
  have e : (fun u => ‖u - c‖) = fun u => √(‖id u - c‖ ^ 2) := by
    funext u; rw [id_eq, Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine h2.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [id_eq, Real.sqrt_sq (norm_nonneg (y - c)), ContinuousLinearMap.comp_id,
    smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    real_inner_smul_left]
  field_simp

/-- Gradient from the derivative. -/
theorem gradient_of {f : E3 → ℝ} {g y : E3} (h : HasFDerivAt f (innerSL ℝ g) y) :
    gradient f y = g := by
  have : HasGradientAt f g y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact h
  exact this.gradient

/-- A radial function. -/
theorem hasFDerivAt_radial {g : ℝ → ℝ} {g1 : ℝ} {c y : E3} (hy : y ≠ c)
    (hg : HasDerivAt g g1 ‖y - c‖) :
    HasFDerivAt (fun u => g ‖u - c‖) (innerSL ℝ ((g1 * ‖y - c‖⁻¹) • (y - c))) y := by
  refine (hg.comp_hasFDerivAt y (hasFDerivAt_dist hy)).congr_fderiv ?_
  rw [← map_smul, smul_smul]

/-- The second derivative of a product, on a diagonal. -/
theorem iteratedFDeriv_two_mul {f g : E3 → ℝ} {y : E3} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : E3) :
    iteratedFDeriv ℝ 2 (fun u => f u * g u) y ![v, v]
      = f y * iteratedFDeriv ℝ 2 g y ![v, v] + g y * iteratedFDeriv ℝ 2 f y ![v, v]
        + 2 * (fderiv ℝ f y v * fderiv ℝ g y v) := by
  have ef : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ f u := by
    filter_upwards [hf.eventually (by simp)] with u hu using hu.differentiableAt (by simp)
  have eg : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ g u := by
    filter_upwards [hg.eventually (by simp)] with u hu using hu.differentiableAt (by simp)
  have e : fderiv ℝ (fun u => f u * g u) =ᶠ[𝓝 y]
      fun u => f u • fderiv ℝ g u + g u • fderiv ℝ f u := by
    filter_upwards [ef, eg] with u h1 h2 using fderiv_fun_mul h1 h2
  have df : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have dg : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h := ((hf.differentiableAt (by simp)).hasFDerivAt.smul dg.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul df.hasFDerivAt)
  have h' := (h.congr_of_eventuallyEq e).fderiv
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  ring

/-- The Laplacian of a product. -/
theorem laplacian_mul {f g : E3 → ℝ} {y : E3} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) :
    Laplacian.laplacian (fun u => f u * g u) y
      = f y * Laplacian.laplacian g y + g y * Laplacian.laplacian f y
        + 2 * ⟪gradient f y, gradient g y⟫_ℝ := by
  have b := stdOrthonormalBasis ℝ E3
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    ← b.sum_inner_mul_inner (gradient f y) (gradient g y), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_mul hf hg, inner_gradient_left, real_inner_comm, inner_gradient_left]

/-- A linear function `u ↦ (u - c)·e`. -/
theorem linear_facts (c e y : E3) :
    ContDiffAt ℝ 2 (fun u => ⟪u - c, e⟫_ℝ) y ∧
    gradient (fun u => ⟪u - c, e⟫_ℝ) y = e ∧
    Laplacian.laplacian (fun u => ⟪u - c, e⟫_ℝ) y = 0 := by
  have h1 : ∀ u : E3, HasFDerivAt (fun u => ⟪u - c, e⟫_ℝ) (innerSL ℝ e) u := by
    intro u
    have h := (innerSL ℝ e).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const c)
    have e' : (fun u => ⟪u - c, e⟫_ℝ) = (innerSL ℝ e) ∘ fun u => id u - c := by
      funext u; simp [real_inner_comm]
    rw [e']
    exact h.congr_fderiv (ContinuousLinearMap.comp_id _)
  have hc : ContDiffAt ℝ 2 (fun u => ⟪u - c, e⟫_ℝ) y :=
    (contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const
  refine ⟨hc, gradient_of (h1 y), ?_⟩
  have h2 : fderiv ℝ (fun u => ⟪u - c, e⟫_ℝ) = fun _ => innerSL ℝ e :=
    funext fun u => (h1 u).fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [iteratedFDeriv_two_apply, h2]
  simp

/-! ### The smoothed position -/

variable {a : ℝ} {c e y : E3}

/-- `b(r/R₀)`. -/
def B0 (a r : ℝ) : ℝ := sig (r / R0 a - 1)
/-- Its derivative in `r`. -/
def B1 (a r : ℝ) : ℝ := sig1 (r / R0 a - 1) / R0 a
/-- Its second derivative in `r`. -/
def B2 (a r : ℝ) : ℝ := sig2 (r / R0 a - 1) / R0 a ^ 2

/-- The derivative of the smoothed position at `y`. -/
def Pm (a : ℝ) (c y : E3) : E3 →L[ℝ] E3 :=
  B0 a ‖y - c‖ • ContinuousLinearMap.id ℝ E3
    + (B1 a ‖y - c‖ * ‖y - c‖⁻¹) • (innerSL ℝ (y - c)).smulRight (y - c)

/-- The value of `Pm`. -/
theorem Pm_apply (v : E3) : Pm a c y v
    = B0 a ‖y - c‖ • v + (B1 a ‖y - c‖ * ‖y - c‖⁻¹ * ⟪y - c, v⟫_ℝ) • (y - c) := by
  simp [Pm, smul_smul, inner_sub_left]

/-- `Pm` is symmetric. -/
theorem Pm_sym (u v : E3) : ⟪Pm a c y u, v⟫_ℝ = ⟪u, Pm a c y v⟫_ℝ := by
  rw [Pm_apply, Pm_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm u (y - c)]
  ring

/-- The derivatives of `b(r/R₀)`. -/
theorem hasDerivAt_B0 (a r : ℝ) : HasDerivAt (B0 a) (B1 a r) r ∧ HasDerivAt (B1 a) (B2 a r) r := by
  have h : HasDerivAt (fun r => r / R0 a - 1) (1 / R0 a) r :=
    ((hasDerivAt_id r).div_const (R0 a)).sub_const 1
  refine ⟨?_, ?_⟩
  · exact ((hasDerivAt_sig _).comp r h).congr_deriv (by unfold B1; ring)
  · exact (((hasDerivAt_sig1 _).comp r h).div_const (R0 a)).congr_deriv (by unfold B2; ring)

/-- `b(r/R₀)` is `C²`. -/
theorem contDiff_B0 (a : ℝ) : ContDiff ℝ 2 (B0 a) :=
  contDiff_sig.comp ((contDiff_id.div_const (R0 a)).sub contDiff_const)

/-- The smoothed position has derivative `Pm`. -/
theorem hasFDerivAt_star (hy : y ≠ c) : HasFDerivAt (star a c) (Pm a c y) y := by
  have h1 := (hasDerivAt_B0 a ‖y - c‖).1.comp_hasFDerivAt y (hasFDerivAt_dist hy)
  have h2 := (h1.smul ((hasFDerivAt_id y).sub_const c)).const_add c
  have e : star a c = fun u => c + ((B0 a ∘ fun u => ‖u - c‖) u) • (id u - c) := rfl
  rw [e]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Function.comp_apply, id_eq, smul_eq_mul, real_inner_smul_left, Pm_apply]
  congr 2
  ring

/-- Below `R₀` the smoothing gives no derivative. -/
theorem B_low (hR : 0 < R0 a) {r : ℝ} (h : r ≤ R0 a) : B0 a r = 0 ∧ B1 a r = 0 ∧ B2 a r = 0 := by
  have ht : r / R0 a - 1 ≤ 0 := by
    have : r / R0 a ≤ 1 := (div_le_one hR).2 h
    linarith
  obtain ⟨h1, h2, h3⟩ := sig_low ht
  simp [B0, B1, B2, h1, h2, h3]

/-- Above `2R₀` the smoothing does nothing. -/
theorem B_high (hR : 0 < R0 a) {r : ℝ} (h : 2 * R0 a ≤ r) : B0 a r = 1 ∧ B1 a r = 0 := by
  have ht : 1 ≤ r / R0 a - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hR]; linarith
  rcases eq_or_lt_of_le ht with ht | ht
  · simp [B0, B1, ← ht, sig, sig1]
  · obtain ⟨h1, h2, _⟩ := sig_high ht
    simp [B0, B1, h1, h2]

/-- `b'' = 0` beyond `2R₀`. -/
theorem B_top (hR : 0 < R0 a) {r : ℝ} (h : 2 * R0 a < r) : B1 a r = 0 ∧ B2 a r = 0 := by
  have ht : 1 < r / R0 a - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hR]; linarith
  obtain ⟨_, h2, h3⟩ := sig_high ht
  simp [B1, B2, h2, h3]

/-- Sizes: `r b'` and `r b''`. -/
theorem B_size (hR : 15 ≤ R0 a) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ B0 a r ∧ B0 a r ≤ 1 ∧ |B1 a r| * r ≤ 4 ∧ r * |B2 a r| + 4 * |B1 a r| ≤ 3 := by
  have hR0 : 0 < R0 a := by linarith
  obtain ⟨b0, b1, b2, b3⟩ := sig_bounds (r / R0 a - 1)
  have c1 : |B1 a r| ≤ 2 / R0 a := by
    unfold B1
    rw [abs_div, abs_of_pos hR0]
    exact div_le_div_of_nonneg_right b2 hR0.le
  have c2 : |B2 a r| ≤ 15 / R0 a ^ 2 := by
    unfold B2
    rw [abs_div, abs_of_pos (pow_pos hR0 2)]
    exact div_le_div_of_nonneg_right b3 (sq_nonneg _)
  refine ⟨b0, b1, ?_⟩
  rcases le_or_gt r (2 * R0 a) with h | h
  · have d1 : |B1 a r| * r ≤ 4 := by
      refine (mul_le_mul c1 h hr (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    refine ⟨d1, ?_⟩
    have d2 : r * |B2 a r| ≤ 30 / R0 a := by
      refine (mul_le_mul h c2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    have d3 : 30 / R0 a + 4 * (2 / R0 a) = 38 / R0 a := by ring
    have d4 : 38 / R0 a ≤ 3 := by
      rw [div_le_iff₀ hR0]; linarith
    linarith
  · obtain ⟨h1, h2⟩ := B_top hR0 h
    rw [h1, h2]
    norm_num

/-- `‖Pm v‖ ≤ 5‖v‖`. -/
theorem Pm_norm (hR : 15 ≤ R0 a) (v : E3) : ‖Pm a c y v‖ ≤ 5 * ‖v‖ := by
  obtain ⟨b0, b1, b2, _⟩ := B_size hR (norm_nonneg (y - c))
  rw [Pm_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖B0 a ‖y - c‖ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg b0]
    exact mul_le_of_le_one_left (norm_nonneg _) b1
  have h2 : ‖(B1 a ‖y - c‖ * ‖y - c‖⁻¹ * ⟪y - c, v⟫_ℝ) • (y - c)‖ ≤ 4 * ‖v‖ := by
    rcases eq_or_ne ‖y - c‖ 0 with h | h
    · rw [norm_eq_zero.1 h, smul_zero, norm_zero]; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_norm]
    have h3 := abs_real_inner_le_norm (y - c) v
    calc |B1 a ‖y - c‖| * ‖y - c‖⁻¹ * |⟪y - c, v⟫_ℝ| * ‖y - c‖
        = (|B1 a ‖y - c‖|) * |⟪y - c, v⟫_ℝ| := by field_simp
      _ ≤ |B1 a ‖y - c‖| * (‖y - c‖ * ‖v‖) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = (|B1 a ‖y - c‖| * ‖y - c‖) * ‖v‖ := by ring
      _ ≤ 4 * ‖v‖ := mul_le_mul_of_nonneg_right b2 (norm_nonneg _)
  linarith

/-- `Pm = 0` below `R₀`. -/
theorem Pm_low (hR : 0 < R0 a) (h : ‖y - c‖ ≤ R0 a) (v : E3) : Pm a c y v = 0 := by
  obtain ⟨h1, h2, _⟩ := B_low hR h
  rw [Pm_apply, h1, h2]
  simp

/-- `Pm = 1` above `2R₀`. -/
theorem Pm_high (hR : 0 < R0 a) (h : 2 * R0 a ≤ ‖y - c‖) (v : E3) : Pm a c y v = v := by
  obtain ⟨h1, h2⟩ := B_high hR h
  rw [Pm_apply, h1, h2]
  simp

/-- The smoothed position is not farther than the position. -/
theorem star_dist (a : ℝ) (c y : E3) : ‖star a c y - c‖ ≤ ‖y - c‖ := by
  have e : star a c y - c = sig (‖y - c‖ / R0 a - 1) • (y - c) := by
    unfold star; rw [add_sub_cancel_left]
  obtain ⟨b0, b1, _, _⟩ := sig_bounds (‖y - c‖ / R0 a - 1)
  rw [e, norm_smul, Real.norm_of_nonneg b0]
  exact mul_le_of_le_one_left (norm_nonneg _) b1

/-! ### `w = b(r/R₀) (y - c)·e` -/

/-- `(y_* - c)·e`. -/
def wf (a : ℝ) (c e u : E3) : ℝ := B0 a ‖u - c‖ * ⟪u - c, e⟫_ℝ

/-- The smoothed position along `e`. -/
theorem inner_star (z u : E3) : ⟪z - star a c u, e⟫_ℝ = ⟪z - c, e⟫_ℝ - wf a c e u := by
  have h : z - star a c u = (z - c) - B0 a ‖u - c‖ • (u - c) := by
    unfold star B0; abel
  rw [h, inner_sub_left, real_inner_smul_left]
  rfl

/-- The Laplacian of `w`. -/
def lw (a : ℝ) (c e y : E3) : ℝ :=
  ⟪y - c, e⟫_ℝ * (B2 a ‖y - c‖ + 4 * B1 a ‖y - c‖ / ‖y - c‖)

/-- Smoothness, gradient and Laplacian of `w`. -/
theorem wf_facts (hy : y ≠ c) :
    ContDiffAt ℝ 2 (wf a c e) y ∧ gradient (wf a c e) y = Pm a c y e ∧
    Laplacian.laplacian (wf a c e) y = lw a c e y := by
  have h0 : y - c ≠ 0 := sub_ne_zero.2 hy
  have hB : ContDiffAt ℝ 2 (B0 a) ‖y - c‖ := (contDiff_B0 a).contDiffAt
  have hn : ContDiffAt ℝ 2 (fun u : E3 => ‖u - c‖) y :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ h0
  have hf : ContDiffAt ℝ 2 (fun u => B0 a ‖u - c‖) y :=
    ContDiffAt.comp (g := B0 a) (f := fun u : E3 => ‖u - c‖) y hB hn
  obtain ⟨l1, l2, l3⟩ := linear_facts c e y
  obtain ⟨r1, r2⟩ := radial hy hB
  have d1 : deriv (B0 a) = B1 a := funext fun r => (hasDerivAt_B0 a r).1.deriv
  have d2 : deriv (B1 a) = B2 a := funext fun r => (hasDerivAt_B0 a r).2.deriv
  rw [d1] at r1 r2
  rw [d2] at r2
  have hw : wf a c e = fun u => B0 a ‖u - c‖ * ⟪u - c, e⟫_ℝ := rfl
  refine ⟨hf.mul l1, ?_, ?_⟩
  · have h1 := hasFDerivAt_radial hy (hasDerivAt_B0 a ‖y - c‖).1
    have h2 : HasFDerivAt (fun u => ⟪u - c, e⟫_ℝ) (innerSL ℝ e) y := by
      have h := (l1.differentiableAt (by simp)).hasFDerivAt
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      rw [← inner_gradient_left, l2, innerSL_apply_apply]
    refine gradient_of ?_
    rw [hw]
    refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, Pm_apply, inner_add_left, real_inner_smul_left]
    rw [div_eq_mul_inv] at *
    ring
  · rw [hw, laplacian_mul hf l1, l2, l3, r1, r2]
    unfold lw
    rw [real_inner_smul_left]
    ring

/-! ### The logarithm of the repulsion function -/

/-- `(log f)'`. -/
def L1 (x : ℝ) : ℝ := frep1 x / frep x

/-- `f ≥ 1` on the half line. -/
theorem one_le_frep {x : ℝ} (hx : 0 ≤ x) : 1 ≤ frep x := by
  unfold frep
  have : 0 ≤ ∫ t in (0 : ℝ)..x, frep1 t :=
    intervalIntegral.integral_nonneg hx fun t ht => (frep_bounds ht.1).1.le
  linarith

/-- `L1 ≥ 0`. -/
theorem L1_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ L1 x :=
  div_nonneg (frep_bounds hx).1.le (le_trans zero_le_one (one_le_frep hx))

/-- The derivative of `log f`. -/
theorem hasDerivAt_logf {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t => Real.log (frep t)) (L1 x) x := by
  have h : HasDerivAt frep (frep1 x) x := by
    rw [← (frep_ode x).1]
    exact (contDiff_frep.differentiable (by simp) x).hasDerivAt
  exact h.log (by have := one_le_frep hx; positivity)

/-- `|d| + d·e ≥ 0` for a unit vector `e`. -/
theorem X_nonneg (he : ‖e‖ = 1) (d : E3) : 0 ≤ ‖d‖ + ⟪d, e⟫_ℝ := by
  have := (abs_le.1 (abs_real_inner_le_norm d e)).1
  rw [he, mul_one] at this
  linarith

/-- The gradient of `log f(|d| + d·e)` and its size. -/
theorem gE_facts {d : E3} (he : ‖e‖ = 1) (hd : d ≠ 0) :
    HasFDerivAt (fun d => Real.log (frep (‖d‖ + ⟪d, e⟫_ℝ)))
      (innerSL ℝ (L1 (‖d‖ + ⟪d, e⟫_ℝ) • (‖d‖⁻¹ • d + e))) d ∧
    L1 (‖d‖ + ⟪d, e⟫_ℝ) * ‖‖d‖⁻¹ • d + e‖
      ≤ 2 * min 1 (√(‖d‖ * (1 + (‖d‖ + ⟪d, e⟫_ℝ))))⁻¹ := by
  have hX := X_nonneg he d
  have h1 : HasFDerivAt (fun d : E3 => ‖d‖) (innerSL ℝ (‖d‖⁻¹ • d)) d := by
    have h := hasFDerivAt_dist (c := 0) hd
    simpa only [sub_zero] using h
  have h2 : HasFDerivAt (fun d : E3 => ⟪d, e⟫_ℝ) (innerSL ℝ e) d := by
    have h := (innerSL ℝ e).hasFDerivAt (x := d)
    have e' : (fun d : E3 => ⟪d, e⟫_ℝ) = innerSL ℝ e := by
      funext u; simp [real_inner_comm]
    rw [e']
    exact h
  have h3 : HasFDerivAt (fun d => Real.log (frep (‖d‖ + ⟪d, e⟫_ℝ)))
      (innerSL ℝ (L1 (‖d‖ + ⟪d, e⟫_ℝ) • (‖d‖⁻¹ • d + e))) d := by
    refine ((hasDerivAt_logf hX).comp_hasFDerivAt d (h1.add h2)).congr_fderiv ?_
    rw [← map_add, ← map_smul]
  refine ⟨h3, ?_⟩
  have h4 := (frep_E3 he hd).2.2
  rw [gradient_of h3, norm_smul, Real.norm_of_nonneg (L1_nonneg hX)] at h4
  exact h4

end Results.Exchange.Cor
