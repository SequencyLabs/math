module

public import NextOrder.Fourth.OneVariable.GreenAlgebra
public import NextOrder.Assembly.Calculus

/-!
# Functions of the resolvent as contour integrals

The contour is the circle `|z + r| = r`, with the points `zc r θ`.  It touches the spectrum of
`H = -h²∂² - V` at the Fermi energy `z = 0` only, and there the weight `(-z)^s` vanishes.

* `integral_wt_div`: Cauchy's formula up to the boundary of the disc,
  `max(-E,0)^s P(E) = (2πi)⁻¹ ∮ (-z)^s P(z) (z-E)⁻¹ dz`.
* `inner_kf_contour`: the same for the resolvent `(H-z)⁻¹`, written as a function of `(H+c)⁻¹`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace ComplexConjugate Real

namespace NextOrder.Fourth.OV

/-! ## Geometry of the circle -/

/-- The points of the contour. -/
def zc (r θ : ℝ) : ℂ := circleMap (-r) r θ

theorem continuous_zc (r : ℝ) : Continuous (zc r) := continuous_circleMap _ _

theorem zc_add (r θ : ℝ) : zc r θ + r = r * cexp (θ * I) := by simp [zc, circleMap]

theorem norm_zc_add {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖zc r θ + r‖ = r := by
  rw [zc_add, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem norm_zc {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖zc r θ‖ = 2 * r * |Real.sin (θ/2)| := by
  have h1 : zc r θ = r * (cexp (I * θ) - 1) := by simp [zc, circleMap]; ring_nf
  rw [h1, norm_mul, norm_exp_I_mul_ofReal_sub_one, norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.norm_eq_abs, abs_mul]
  norm_num; ring

section Circle
variable {r : ℝ} {z : ℂ}

theorem re_circle (hr : 0 < r) (hz : ‖z + r‖ = r) : z.re = -(‖z‖^2/(2*r)) := by
  have h1 : ‖z + r‖^2 = r^2 := by rw [hz]
  rw [← normSq_eq_norm_sq, normSq_apply] at h1
  have h2 : ‖z‖^2 = z.re * z.re + z.im * z.im := by rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero] at h1
  rw [h2]
  field_simp
  linarith

theorem norm_le_circle (hr : 0 < r) (hz : ‖z + r‖ = r) : ‖z‖ ≤ 2*r := by
  have h1 : ‖z‖ ≤ ‖z + r‖ + ‖(r:ℂ)‖ := by simpa using norm_sub_le (z + r) (r:ℂ)
  rw [hz, norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
  linarith

theorem im_sq_circle (hr : 0 < r) (hz : ‖z + r‖ = r) :
    z.im^2 = ‖z‖^2 * (1 - ‖z‖^2/(4*r^2)) := by
  have h2 : ‖z‖^2 = z.re^2 + z.im^2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h3 := re_circle hr hz
  have h4 : z.im^2 = ‖z‖^2 - z.re^2 := by linarith
  rw [h4, h3]; field_simp; ring

/-- Distance to the points of the spectrum. -/
theorem norm_sub_circle (hr : 0 < r) (hz : ‖z + r‖ = r) {E : ℝ} (hE : -(r/2) ≤ E) :
    ‖z‖/2 ≤ ‖(E:ℂ) - z‖ := by
  have h1 : ‖(E:ℂ) - z‖^2 = E^2 + E*(‖z‖^2/r) + ‖z‖^2 := by
    have h2 : ‖z‖^2 = z.re^2 + z.im^2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have h3 := re_circle hr hz
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im]
    have : (E - z.re) * (E - z.re) + (0 - z.im) * (0 - z.im) = E^2 - 2*E*z.re + ‖z‖^2 := by
      rw [h2]; ring
    rw [this, h3]; field_simp; ring
  have h4 : ‖z‖^2/2 ≤ ‖(E:ℂ) - z‖^2 := by
    rw [h1]
    have h5 : -(r/2) * (‖z‖^2/r) ≤ E * (‖z‖^2/r) := by gcongr
    have h6 : -(r/2) * (‖z‖^2/r) = -(‖z‖^2/2) := by field_simp
    nlinarith [sq_nonneg E]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 (le_trans ?_ h4)
  rw [div_pow]; nlinarith [sq_nonneg ‖z‖]

theorem norm_add_circle (hr : 0 < r) (hz : ‖z + r‖ = r) {w : ℝ} (h0 : 0 < w) (h1 : w ≤ r) :
    w ≤ ‖-(w:ℂ) - z‖ ∧ ‖-(w:ℂ) - z‖ ≤ 2*r + w := by
  constructor
  · have h2 : ‖z + r‖ ≤ ‖-(w:ℂ) - z‖ + ‖((r - w : ℝ) : ℂ)‖ := by
      have : z + r = -(-(w:ℂ) - z) + ((r - w : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    rw [hz, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
    linarith
  · have h2 := norm_sub_le (-(w:ℂ)) z
    rw [norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos h0] at h2
    linarith [norm_le_circle hr hz]

theorem slit_circle (hr : 0 < r) (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) {w : ℝ} (h1 : w < 2*r) :
    -(w:ℂ) - z ∈ slitPlane := by
  by_cases h : z.im = 0
  · left
    have h2 := im_sq_circle hr hz
    have h3 := norm_pos_iff.2 hz0
    rw [h] at h2
    have h4 : 1 - ‖z‖^2/(4*r^2) = 0 := by
      rcases mul_eq_zero.1 (show ‖z‖^2 * (1 - ‖z‖^2/(4*r^2)) = 0 by rw [← h2]; ring) with h | h
      · exact absurd h (by positivity)
      · exact h
    have h5 := re_circle hr hz
    have h6 : ‖z‖^2 = 4*r^2 := by field_simp at h4; linarith
    rw [h6] at h5
    have h7 : z.re = -(2*r) := by rw [h5]; field_simp; ring
    simp only [sub_re, neg_re, ofReal_re, h7]; linarith
  · right; simpa using h

/-- `Re κ` for `κ = (-w-z)^{1/2}`: it is at least a multiple of `|z|`. -/
theorem re_sqrt_circle (hr : 0 < r) {v0 : ℝ} (hv : 0 < v0) : ∃ c, 0 < c ∧ ∀ z : ℂ, ‖z + r‖ = r →
    ∀ w : ℝ, v0 ≤ w → w ≤ r → c * ‖z‖ ≤ ((-(w:ℂ) - z) ^ ((1/2 : ℝ) : ℂ)).re := by
  refine ⟨√(min (v0/(8*r^2)) (1/(24*r))), Real.sqrt_pos.2 (by positivity), fun z hz w h0 h1 => ?_⟩
  set m := min (v0/(8*r^2)) (1/(24*r)) with hm
  have hm0 : 0 < m := by positivity
  set Q := -(w:ℂ) - z with hQ
  set κ := Q ^ ((1/2 : ℝ) : ℂ) with hκ
  have k1 : κ^2 = Q := by rw [hκ, ← cpow_nat_mul]; norm_num
  have k2 : 0 ≤ κ.re := by
    rw [hκ, cpow_ofReal_re]
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [neg_pi_lt_arg Q]
    · linarith [arg_le_pi Q]
  have k3 : 2 * κ.re^2 = ‖Q‖ + Q.re := by
    have a1 : ‖κ‖^2 = ‖Q‖ := by rw [← norm_pow, k1]
    have a2 : Q.re = κ.re^2 - κ.im^2 := by rw [← k1, sq, mul_re]; ring
    rw [← normSq_eq_norm_sq, normSq_apply] at a1
    linarith
  obtain ⟨b1, b2⟩ := norm_add_circle hr hz (hv.trans_le h0) h1
  have hre : Q.re = -w + ‖z‖^2/(2*r) := by
    rw [hQ]; simp only [sub_re, neg_re, ofReal_re, re_circle hr hz]; ring
  have key : 2 * (m * ‖z‖^2) ≤ ‖Q‖ + Q.re := by
    rcases le_or_gt 0 Q.re with h2 | h2
    · have h3 := norm_le_circle hr hz
      have h4 : m * ‖z‖^2 ≤ v0/(8*r^2) * (2*r)^2 := by
        gcongr; exact min_le_left _ _
      have h5 : v0/(8*r^2) * (2*r)^2 = v0/2 := by field_simp; ring
      linarith
    · have h3 : ‖z‖^2 < 2*r*w := by
        rw [hre] at h2
        have : ‖z‖^2/(2*r) < w := by linarith
        rw [div_lt_iff₀ (by positivity)] at this; linarith
      have h4 : ‖z‖^2/2 ≤ Q.im^2 := by
        have a1 : Q.im^2 = z.im^2 := by rw [hQ]; simp
        rw [a1, im_sq_circle hr hz]
        have a2 : ‖z‖^2/(4*r^2) ≤ 1/2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith [sq_nonneg ‖z‖]
      have h5 : (‖Q‖ + Q.re) * (‖Q‖ - Q.re) = Q.im^2 := by
        have : ‖Q‖^2 = Q.re^2 + Q.im^2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
        nlinarith
      have h6 : ‖Q‖ - Q.re ≤ 6*r := by
        have := (abs_le.1 (abs_re_le_norm Q)).1
        linarith
      have h7 : 0 ≤ ‖Q‖ + Q.re := by
        have := (abs_le.1 (abs_re_le_norm Q)).1
        linarith
      have h8 : m * ‖z‖^2 ≤ 1/(24*r) * ‖z‖^2 := by gcongr; exact min_le_right _ _
      have h9 : ‖z‖^2/2 ≤ (‖Q‖ + Q.re) * (6*r) := by
        rw [← h5] at h4; exact h4.trans (by gcongr)
      have h10 : 2*(1/(24*r) * ‖z‖^2) = ‖z‖^2/2/(6*r) := by field_simp; ring
      calc 2 * (m * ‖z‖^2) ≤ 2*(1/(24*r) * ‖z‖^2) := by linarith
        _ = ‖z‖^2/2/(6*r) := h10
        _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; exact h9
  refine (pow_le_pow_iff_left₀ (by positivity) k2 two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hm0.le]
  linarith

end Circle

/-! ## Integrability at the Fermi energy -/

theorem integrableOn_norm_zc_rpow {r a : ℝ} (hr : 0 < r) (ha : -1 < a) (ha0 : a ≤ 0) :
    IntegrableOn (fun θ => ‖zc r θ‖ ^ a) (Ioo 0 (2*π)) := by
  have hpi := Real.pi_pos
  have h1 : IntegrableOn (fun θ : ℝ => θ ^ a) (Ioo 0 (2*π)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2*π)
      ha).1
    exact this.mono_set Ioo_subset_Ioc_self
  have h2 : IntegrableOn (fun θ : ℝ => (2*π - θ) ^ a) (Ioo 0 (2*π)) := by
    have := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2*π)
      ha).comp_sub_left (2*π)).symm.1
    simp only [sub_zero, sub_self] at this
    exact this.mono_set Ioo_subset_Ioc_self
  refine Integrable.mono' ((h1.add h2).const_mul ((4*r/(2*π)) ^ a)) ?_ ?_
  · exact ((continuous_zc r).norm.measurable.pow_const _).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => ?_
    have a0 : 0 < 2*π - θ := by linarith [hθ.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have key (t : ℝ) (ht : 0 < t) (h : 4*r/(2*π) * t ≤ ‖zc r θ‖) :
        ‖zc r θ‖ ^ a ≤ (4*r/(2*π)) ^ a * t ^ a := by
      rw [← Real.mul_rpow (by positivity) ht.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h ha0
    simp only [Pi.add_apply, mul_add]
    have p1 : 0 ≤ (4*r/(2*π)) ^ a * θ ^ a := by
      have := hθ.1; positivity
    have p2 : 0 ≤ (4*r/(2*π)) ^ a * (2*π - θ) ^ a := by positivity
    rcases le_or_gt θ π with h | h
    · refine (key θ hθ.1 ?_).trans (by linarith)
      rw [norm_zc hr]
      have s1 := Real.mul_le_sin (x := θ/2) (by linarith [hθ.1]) (by linarith)
      have s2 := le_abs_self (Real.sin (θ/2))
      have : 4*r/(2*π) * θ = 2*r*(2/π*(θ/2)) := by field_simp; ring
      rw [this]; gcongr; linarith
    · refine (key (2*π - θ) a0 ?_).trans (by linarith)
      rw [norm_zc hr]
      have s1 := Real.mul_le_sin (x := π - θ/2) (by linarith [hθ.2]) (by linarith)
      rw [Real.sin_pi_sub] at s1
      have s2 := le_abs_self (Real.sin (θ/2))
      have : 4*r/(2*π) * (2*π - θ) = 2*r*(2/π*(π - θ/2)) := by field_simp; ring
      rw [this]; gcongr; linarith

theorem integrableOn_norm_zc {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun θ => ‖zc r θ‖ ^ (-(1/2) : ℝ)) (Ioo 0 (2*π)) :=
  integrableOn_norm_zc_rpow hr (by norm_num) (by norm_num)

/-! ## Cauchy's formula up to the boundary -/

/-- The weight: `f(E) = ∫ wt(θ) (E - z(θ))⁻¹ dθ` for `f(E) = max(-E,0)^s`. -/
def wt (s r θ : ℝ) : ℂ :=
  -((2 * π * I : ℂ)⁻¹ * (circleMap 0 r θ * I) * (-zc r θ) ^ (s : ℂ))

section Scalar
variable {s r : ℝ}

theorem zc_ne (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) : zc r θ ≠ 0 := by
  rw [← norm_pos_iff, norm_zc hr]
  have : 0 < Real.sin (θ/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have := abs_pos_of_pos this
  positivity

theorem neg_re_zc (hr : 0 < r) (θ : ℝ) : 0 ≤ (-zc r θ).re := by
  rw [neg_re, re_circle hr (norm_zc_add hr θ), neg_neg]; positivity

theorem continuous_wt (hs : 0 < s) (hr : 0 < r) : Continuous (wt s r) := by
  have h1 : Continuous fun θ => (-zc r θ) ^ (s : ℂ) :=
    continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp
      (f := fun θ => -zc r θ) (g := fun z : ℂ => z ^ (s:ℂ))
      (continuousAt_cpow_const_of_re_pos (.inl (neg_re_zc hr θ)) (by simpa using hs))
      (continuous_zc r).neg.continuousAt
  unfold wt
  exact ((continuous_const.mul ((continuous_circleMap 0 r).mul continuous_const)).mul h1).neg

theorem norm_wt_le (hs : 0 < s) (hr : 0 < r) (θ : ℝ) : ‖wt s r θ‖ ≤ r * ‖zc r θ‖ ^ s := by
  have h1 : ‖(-zc r θ) ^ (s : ℂ)‖ ≤ ‖zc r θ‖ ^ s := by
    rcases eq_or_ne (zc r θ) 0 with h | h
    · rw [h, neg_zero, zero_cpow (by simpa using hs.ne'), norm_zero, Real.zero_rpow hs.ne']
    · rw [norm_cpow_of_ne_zero (neg_ne_zero.2 h)]
      simp [norm_neg]
  have h2 : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  have h3 : ‖(2 * π * I : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have := Real.pi_gt_three
    norm_num; linarith
  rw [wt, norm_neg, norm_mul, norm_mul, norm_mul, norm_I, mul_one, h2]
  calc _ ≤ 1 * r * ‖zc r θ‖ ^ s := by gcongr
    _ = _ := by ring

/-- The bound that makes all integrals over the contour converge. -/
theorem norm_wt_div_le (hs : 1/2 ≤ s) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    ‖wt s r θ‖ / ‖zc r θ‖ ≤ r * (2*r) ^ (s - 1/2) * ‖zc r θ‖ ^ (-(1/2) : ℝ) := by
  have h0 := norm_pos_iff.2 (zc_ne hr hθ)
  have h1 := norm_wt_le (by linarith : 0 < s) hr θ
  rw [div_le_iff₀ h0]
  refine h1.trans ?_
  have h2 : ‖zc r θ‖ ^ s = ‖zc r θ‖ ^ (s - 1/2) * ‖zc r θ‖ ^ (-(1/2) : ℝ) * ‖zc r θ‖ := by
    conv_rhs => rw [← Real.rpow_one ‖zc r θ‖, Real.rpow_one, ← Real.rpow_add h0]
    nth_rewrite 3 [← Real.rpow_one ‖zc r θ‖]
    rw [← Real.rpow_add h0]; congr 1; ring
  rw [h2]
  have h3 : ‖zc r θ‖ ^ (s - 1/2) ≤ (2*r) ^ (s - 1/2) :=
    Real.rpow_le_rpow h0.le (norm_le_circle hr (norm_zc_add hr θ)) (by linarith)
  calc _ ≤ r * ((2*r) ^ (s - 1/2) * ‖zc r θ‖ ^ (-(1/2) : ℝ) * ‖zc r θ‖) := by gcongr
    _ = _ := by ring

theorem continuousOn_f (hs : 0 < s) {P : ℂ → ℂ} (hP : Differentiable ℂ P) :
    ContinuousOn (fun z : ℂ => (-z) ^ (s:ℂ) * P z) (closedBall (-r : ℂ) r) := by
  refine ContinuousOn.mul (fun z hz => ?_) hP.continuous.continuousOn
  have h1 : 0 ≤ (-z).re := by
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
    have := (abs_le.1 ((abs_re_le_norm (z + r)).trans hz)).2
    simp at this ⊢; linarith
  exact (ContinuousAt.comp (f := fun z : ℂ => -z) (g := fun z : ℂ => z ^ (s:ℂ))
    (continuousAt_cpow_const_of_re_pos (.inl h1) (by simpa using hs))
    continuous_neg.continuousAt).continuousWithinAt

theorem differentiableAt_f {P : ℂ → ℂ} (hP : Differentiable ℂ P) {z : ℂ}
    (hz : z ∈ ball (-r : ℂ) r) : DifferentiableAt ℂ (fun z : ℂ => (-z) ^ (s:ℂ) * P z) z := by
  have h1 : -z ∈ slitPlane := by
    left
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
    have := (abs_lt.1 ((abs_re_le_norm (z + r)).trans_lt hz)).2
    simp at this ⊢; linarith
  exact (differentiableAt_id.neg.cpow_const h1).mul (hP z)

/-- From the angle to the contour integral. -/
theorem integral_wt_mul (F : ℂ → ℂ) : ∫ θ in Ioo 0 (2*π), wt s r θ * F (zc r θ) =
    -((2 * π * I : ℂ)⁻¹ * ∮ z in C(-r, r), (-z) ^ (s:ℂ) * F z) := by
  rw [circleIntegral, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [wt, deriv_circleMap, smul_eq_mul, zc]; ring

/-- Polynomials integrate to `0`. -/
theorem integral_wt_poly (hs : 0 < s) (hr : 0 < r) {P : ℂ → ℂ} (hP : Differentiable ℂ P) :
    ∫ θ in Ioo 0 (2*π), wt s r θ * P (zc r θ) = 0 := by
  rw [integral_wt_mul, circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
    countable_empty (continuousOn_f hs hP) fun z hz => differentiableAt_f hP hz.1]
  simp

theorem integral_wt_ne (hs : 0 < s) (hr : 0 < r) {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    {E : ℝ} (hE : -(r/2) ≤ E) (h0 : E ≠ 0) :
    ∫ θ in Ioo 0 (2*π), wt s r θ * (P (zc r θ) / ((E:ℂ) - zc r θ)) =
      ((max (-E) 0 ^ s : ℝ) : ℂ) * P E := by
  rw [integral_wt_mul (F := fun z => P z / ((E:ℂ) - z))]
  have e1 : (∮ z in C(-r, r), (-z) ^ (s:ℂ) * (P z / ((E:ℂ) - z))) =
      -∮ z in C(-r, r), (z - E)⁻¹ • ((-z) ^ (s:ℂ) * P z) := by
    rw [neg_eq_neg_one_mul (∮ z in C(-r, r), (z - E)⁻¹ • ((-z) ^ (s:ℂ) * P z)),
      ← circleIntegral.integral_const_mul]
    congr 1; funext z
    rw [smul_eq_mul, ← neg_sub z (E:ℂ), div_neg, div_eq_mul_inv]; ring
  rw [e1]
  rcases lt_or_gt_of_ne h0 with h | h
  · have hw : (E:ℂ) ∈ ball (-r : ℂ) r := by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add, ← ofReal_add, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    rw [circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty hw
      (continuousOn_f hs hP) fun z hz => differentiableAt_f hP hz.1, max_eq_left (by linarith),
      ofReal_cpow (by linarith), smul_eq_mul, mul_neg, neg_neg, ofReal_neg]
    have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    field_simp
  · rw [max_eq_right (by linarith), Real.zero_rpow hs.ne', ofReal_zero, zero_mul]
    have hne : ∀ z ∈ closedBall (-r : ℂ) r, z - E ≠ 0 := fun z hz h1 => by
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_eq_zero.1 h1, ← ofReal_add, norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)] at hz
      linarith
    have d1 : ∀ z ∈ ball (-r : ℂ) r, DifferentiableAt ℂ
        (fun z : ℂ => (z - E)⁻¹ • ((-z) ^ (s:ℂ) * P z)) z := fun z hz =>
      ((differentiableAt_id.sub_const (E:ℂ)).fun_inv
        (hne z (ball_subset_closedBall hz))).fun_smul (differentiableAt_f hP hz)
    have c1 : ContinuousOn (fun z : ℂ => (z - E)⁻¹ • ((-z) ^ (s:ℂ) * P z))
        (closedBall (-r : ℂ) r) :=
      ((continuous_id.sub continuous_const).continuousOn.inv₀ hne).smul (continuousOn_f hs hP)
    rw [circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      c1 fun z hz => d1 z hz.1]
    simp

theorem exists_bound_P (hP : ℂ → ℂ) (h : Continuous hP) (r : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ θ, ‖hP (zc r θ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (-r:ℂ) |r|).exists_bound_of_continuousOn h.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun θ => (hM _ (circleMap_mem_sphere' _ _ _)).trans
    (le_max_left _ _)⟩

/-- The pointwise bound for the Cauchy integrand. -/
theorem norm_integrand_le (hs : 1/2 ≤ s) (hr : 0 < r) {P : ℂ → ℂ} {M : ℝ}
    (hM : ∀ θ, ‖P (zc r θ)‖ ≤ M) {E : ℝ} (hE : -(r/2) ≤ E) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    ‖wt s r θ * (P (zc r θ) / ((E:ℂ) - zc r θ))‖ ≤
      2 * M * (r * (2*r) ^ (s - 1/2) * ‖zc r θ‖ ^ (-(1/2) : ℝ)) := by
  have h0 := norm_pos_iff.2 (zc_ne hr hθ)
  have h1 := norm_sub_circle hr (norm_zc_add hr θ) hE
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [norm_mul, norm_div]
  calc _ ≤ ‖wt s r θ‖ * (M / (‖zc r θ‖/2)) := by gcongr; exact hM θ
    _ = 2 * M * (‖wt s r θ‖ / ‖zc r θ‖) := by field_simp
    _ ≤ _ := by gcongr; exact norm_wt_div_le hs hr hθ

/-- **Cauchy's formula**, including the point `E = 0` of the contour. -/
theorem integral_wt_div (hs : 1/2 ≤ s) (hr : 0 < r) {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    {E : ℝ} (hE : -(r/2) ≤ E) :
    ∫ θ in Ioo 0 (2*π), wt s r θ * (P (zc r θ) / ((E:ℂ) - zc r θ)) =
      ((max (-E) 0 ^ s : ℝ) : ℂ) * P E := by
  have hs0 : 0 < s := by linarith
  rcases eq_or_ne E 0 with rfl | h0
  swap
  · exact integral_wt_ne hs0 hr hP hE h0
  obtain ⟨M, -, hM⟩ := exists_bound_P P hP.continuous r
  have hlim : Tendsto (fun E : ℝ => ∫ θ in Ioo 0 (2*π),
      wt s r θ * (P (zc r θ) / ((E:ℂ) - zc r θ))) (𝓝[>] 0)
      (𝓝 (∫ θ in Ioo 0 (2*π), wt s r θ * (P (zc r θ) / (((0:ℝ):ℂ) - zc r θ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun θ => 2 * M * (r * (2*r) ^ (s - 1/2) * ‖zc r θ‖ ^ (-(1/2) : ℝ))) ?_ ?_ ?_ ?_
    · refine .of_forall fun E => ?_
      exact ((continuous_wt hs0 hr).measurable.mul
        ((hP.continuous.comp (continuous_zc r)).measurable.div
          (continuous_const.sub (continuous_zc r)).measurable)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with E hE
      exact (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ =>
        norm_integrand_le hs hr hM (by have := mem_Ioi.1 hE; linarith) hθ
    · exact ((integrableOn_norm_zc hr).const_mul _).const_mul _
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => ?_
      refine Tendsto.const_mul _ (Tendsto.div tendsto_const_nhds ?_ ?_)
      · exact ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).sub_const _
      · simpa using zc_ne hr hθ
  have h2 : Tendsto (fun E : ℝ => ∫ θ in Ioo 0 (2*π),
      wt s r θ * (P (zc r θ) / ((E:ℂ) - zc r θ))) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0:ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with E hE
    have := mem_Ioi.1 hE
    rw [integral_wt_ne hs0 hr hP (by linarith) this.ne', max_eq_right (by linarith),
      Real.zero_rpow hs0.ne']; simp
  rw [tendsto_nhds_unique hlim h2, neg_zero, max_self, Real.zero_rpow hs0.ne']; simp

end Scalar

/-! ## Functions of the resolvent -/

section Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {s r c δ : ℝ}

/-- The function `a ↦ (E+c)² max(-E,0)^s`, `E = 1/a - c`, continued by `0` for `a ≤ δ`. -/
def kf (s c δ : ℝ) (a : ℝ) : ℝ := max (c - (max a δ)⁻¹) 0 ^ s * ((max a δ)⁻¹)^2

theorem continuous_kf (hs : 0 < s) (hδ : 0 < δ) : Continuous (kf s c δ) := by
  have h1 : Continuous fun a : ℝ => (max a δ)⁻¹ :=
    (continuous_id.max continuous_const).inv₀ fun a => (hδ.trans_le (le_max_right _ _)).ne'
  exact (((continuous_const.sub h1).max continuous_const).rpow_const fun _ => .inr hs.le).mul
    (h1.pow 2)

/-- `B(z) = (H - z)⁻¹ = A (1 - (z+c)A)⁻¹`. -/
def resB (A : E →L[ℂ] E) (c : ℝ) (z : ℂ) : E →L[ℂ] E :=
  cfc (fun a : ℂ => a / (1 - (z + c) * a)) A

/-- The spectral condition: `0 ≤ A ≤ (c - r/2)⁻¹`. -/
def SpecIn (A : E →L[ℂ] E) (r c : ℝ) : Prop :=
  ∀ a ∈ spectrum ℝ A, 0 ≤ a ∧ a * (c - r/2) ≤ 1

theorem den_ge (hr : 0 < r) {z : ℂ} (hz : ‖z + r‖ = r) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a * (c - r/2) ≤ 1) :
    a * (‖z‖/2) ≤ ‖1 - (z + c) * (a:ℂ)‖ := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  have h2 : 1 - (z + c) * (a:ℂ) = a * (((a⁻¹ - c : ℝ) : ℂ) - z) := by
    have : (a:ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
    push_cast; field_simp; ring
  rw [h2, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h0]
  gcongr
  refine norm_sub_circle hr hz ?_
  have : c - r/2 ≤ a⁻¹ := by
    rw [← one_div, le_div_iff₀ h0]; linarith
  linarith

theorem den_ne (hr : 0 < r) {z : ℂ} (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a * (c - r/2) ≤ 1) : 1 - (z + c) * (a:ℂ) ≠ 0 := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rw [← norm_pos_iff]
  have := norm_pos_iff.2 hz0
  exact lt_of_lt_of_le (by positivity) (den_ge hr hz h0.le h1)

variable {A : E →L[ℂ] E}

theorem spec_complex (hA : IsSelfAdjoint A) (hsp : SpecIn A r c) :
    ∀ a ∈ spectrum ℂ A, a = (a.re : ℂ) ∧ 0 ≤ a.re ∧ a.re * (c - r/2) ≤ 1 := fun a ha => by
  have h1 := hA.mem_spectrum_eq_re ha
  refine ⟨h1, hsp a.re ?_⟩
  rw [h1] at ha
  exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (r := a.re)).1 ha

theorem continuousOn_res (hr : 0 < r) (hA : IsSelfAdjoint A) (hsp : SpecIn A r c)
    {z : ℂ} (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) :
    ContinuousOn (fun a : ℂ => a / (1 - (z + c) * a)) (spectrum ℂ A) := by
  refine continuousOn_id.div (by fun_prop) fun a ha => ?_
  obtain ⟨h1, h2, h3⟩ := spec_complex hA hsp a ha
  rw [h1]; exact den_ne hr hz hz0 h2 h3

/-- `B = A(1 + (z+c)B)`. -/
theorem resB_eq (hr : 0 < r) (hA : IsSelfAdjoint A) (hsp : SpecIn A r c)
    {z : ℂ} (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) :
    resB A c z = A * (1 + (z + c) • resB A c z) := by
  have hn : IsStarNormal A := hA.isStarNormal
  have h1 := continuousOn_res hr hA hsp hz hz0
  have h2 : ∀ a ∈ spectrum ℂ A, 1 - (z + c) * a ≠ 0 := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := spec_complex hA hsp a ha
    rw [h1]; exact den_ne hr hz hz0 h2 h3
  have h3 : ContinuousOn (fun a : ℂ => (z + c) * (a / (1 - (z + c) * a))) (spectrum ℂ A) :=
    continuousOn_const.mul h1
  have h4 : ContinuousOn (fun a : ℂ => 1 + (z + c) * (a / (1 - (z + c) * a))) (spectrum ℂ A) :=
    continuousOn_const.add h3
  have e1 : 1 + (z + c) • resB A c z =
      cfc (fun a : ℂ => 1 + (z + c) * (a / (1 - (z + c) * a))) A := by
    rw [cfc_const_add _ _ A h3, cfc_const_mul _ _ A h1, resB, map_one]
  have e2 : A * cfc (fun a : ℂ => 1 + (z + c) * (a / (1 - (z + c) * a))) A =
      cfc (fun a : ℂ => a * (1 + (z + c) * (a / (1 - (z + c) * a)))) A := by
    rw [cfc_mul (fun a : ℂ => a) (fun a : ℂ => 1 + (z + c) * (a / (1 - (z + c) * a))) A
      continuousOn_id h4, cfc_id' ℂ A]
  rw [e1, e2, resB]
  refine cfc_congr fun a ha => ?_
  have h := div_mul_cancel₀ a (h2 a ha)
  change a / (1 - (z + c) * a) = a * (1 + (z + c) * (a / (1 - (z + c) * a)))
  linear_combination h

theorem norm_resB_le (hr : 0 < r) (hA : IsSelfAdjoint A) (hsp : SpecIn A r c)
    {z : ℂ} (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) : ‖resB A c z‖ ≤ 2 / ‖z‖ := by
  have h0 := norm_pos_iff.2 hz0
  refine norm_cfc_le (by positivity) fun a ha => ?_
  obtain ⟨h1, h2, h3⟩ := spec_complex hA hsp a ha
  rw [h1, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg h2,
    div_le_div_iff₀ (norm_pos_iff.2 (den_ne hr hz hz0 h2 h3)) h0]
  have := den_ge hr hz h2 h3
  linarith

theorem star_resB (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (c : ℝ) (z : ℂ) :
    star (resB A c z) = resB A c (conj z) := by
  rw [resB, resB, ← cfc_star]
  refine cfc_congr fun a ha => ?_
  have h1 := hA.mem_spectrum_eq_re ha
  rw [h1]; simp

theorem integral_wt_kf (hs : 1/2 ≤ s) (hr : 0 < r) (hδ : 0 < δ) (hδc : δ * c ≤ 1) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a * (c - r/2) ≤ 1) :
    ∫ θ in Ioo 0 (2*π), wt s r θ * (zc r θ + c)^2 * (a / (1 - (zc r θ + c) * a)) =
      (kf s c δ a : ℂ) := by
  have hs0 : 0 < s := by linarith
  have hsmall : a ≤ δ → kf s c δ a = 0 := fun h => by
    rw [kf, max_eq_right h, max_eq_right, Real.zero_rpow hs0.ne', zero_mul]
    rw [sub_nonpos, ← one_div, le_div_iff₀ hδ]; linarith
  rcases h0.eq_or_lt with rfl | ha
  · rw [hsmall hδ.le]; simp
  have hE : -(r/2) ≤ a⁻¹ - c := by
    have : c - r/2 ≤ a⁻¹ := by rw [← one_div, le_div_iff₀ ha]; linarith
    linarith
  have h2 := integral_wt_div hs hr (P := fun z => (z + c)^2) (by fun_prop) hE
  have h3 : ∫ θ in Ioo 0 (2*π), wt s r θ * (zc r θ + c)^2 * (a / (1 - (zc r θ + c) * a)) =
      ∫ θ in Ioo 0 (2*π), wt s r θ * ((zc r θ + c)^2 / (((a⁻¹ - c : ℝ) : ℂ) - zc r θ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have a1 := den_ne hr (norm_zc_add hr θ) (zc_ne hr hθ) ha.le h1
    have a2 : (a:ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have a3 : 1 - (zc r θ + c) * (a:ℂ) = a * (((a⁻¹ - c : ℝ) : ℂ) - zc r θ) := by
      push_cast; field_simp; ring
    have a4 : ((a⁻¹ - c : ℝ) : ℂ) - zc r θ ≠ 0 := fun h => a1 (by rw [a3, h, mul_zero])
    change _ * _ * (_ / _) = _
    rw [a3]; field_simp
  rw [h3, h2]
  have h4 : ((a⁻¹ - c : ℝ) : ℂ) + c = ((a⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [h4]
  rcases le_or_gt a δ with h | h
  · rw [hsmall h, max_eq_right, Real.zero_rpow hs0.ne']; · simp
    have : c ≤ a⁻¹ := by
      rw [← one_div, le_div_iff₀ ha]
      rcases le_or_gt 0 c with hc | hc
      · nlinarith
      · nlinarith
    linarith
  · rw [kf, max_eq_left h.le, neg_sub]; push_cast; ring

/-- **Functions of the resolvent as contour integrals.** -/
theorem inner_kf_contour (hs : 1/2 ≤ s) (hr : 0 < r) (hδ : 0 < δ) (hδc : δ * c ≤ 1)
    (hA : IsSelfAdjoint A) (hsp : SpecIn A r c) (u v : E) :
    IntegrableOn (fun θ => wt s r θ * (zc r θ + c)^2 * ⟪u, resB A c (zc r θ) v⟫_ℂ)
        (Ioo 0 (2*π)) ∧
    ⟪u, fcal (kf s c δ) A v⟫_ℂ =
      ∫ θ in Ioo 0 (2*π), wt s r θ * (zc r θ + c)^2 * ⟪u, resB A c (zc r θ) v⟫_ℂ := by
  have : IsStarNormal A := hA.isStarNormal
  have hs0 : 0 < s := by linarith
  let f : ℝ → ℂ → ℂ := fun θ a => wt s r θ * (zc r θ + c)^2 * (a / (1 - (zc r θ + c) * a))
  let bd : ℝ → ℝ := fun θ => 2 * (2*r + |c|)^2 *
    (r * (2*r) ^ (s - 1/2) * ‖zc r θ‖ ^ (-(1/2) : ℝ))
  have hf : ContinuousOn (Function.uncurry f) (Ioo 0 (2*π) ×ˢ spectrum ℂ A) := by
    have c1 := continuous_wt hs0 hr
    have c2 := continuous_zc r
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    rintro ⟨θ, a⟩ ⟨hθ, ha⟩
    obtain ⟨h1, h2, h3⟩ := spec_complex hA hsp a ha
    change 1 - (zc r θ + c) * a ≠ 0
    rw [h1]; exact den_ne hr (norm_zc_add hr θ) (zc_ne hr hθ) h2 h3
  have hb : ∀ᵐ θ ∂(volume.restrict (Ioo 0 (2*π))), ∀ a ∈ spectrum ℂ A, ‖f θ a‖ ≤ bd θ := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ a ha => ?_
    obtain ⟨h1, h2, h3⟩ := spec_complex hA hsp a ha
    have hz := norm_zc_add hr θ
    have h0 := norm_pos_iff.2 (zc_ne hr hθ)
    have b1 : ‖a / (1 - (zc r θ + c) * a)‖ ≤ 2 / ‖zc r θ‖ := by
      rw [h1, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg h2,
        div_le_div_iff₀ (norm_pos_iff.2 (den_ne hr hz (zc_ne hr hθ) h2 h3)) h0]
      have := den_ge hr hz h2 h3
      linarith
    have b2 : ‖zc r θ + c‖ ≤ 2*r + |c| := by
      refine (norm_add_le _ _).trans (add_le_add (norm_le_circle hr hz) ?_)
      rw [norm_real, Real.norm_eq_abs]
    calc ‖f θ a‖ = ‖wt s r θ‖ * ‖zc r θ + c‖^2 * ‖a / (1 - (zc r θ + c) * a)‖ := by
          simp only [f, norm_mul, norm_pow]
      _ ≤ ‖wt s r θ‖ * (2*r + |c|)^2 * (2 / ‖zc r θ‖) := by gcongr
      _ = 2 * (2*r + |c|)^2 * (‖wt s r θ‖ / ‖zc r θ‖) := by ring
      _ ≤ _ := by simp only [bd]; gcongr; exact norm_wt_div_le hs hr hθ
  have hB : HasFiniteIntegral bd (volume.restrict (Ioo 0 (2*π))) :=
    ((integrableOn_norm_zc hr).const_mul _ |>.const_mul _).2
  have h1 : fcal (kf s c δ) A = cfc (fun a : ℂ => ∫ θ in Ioo 0 (2*π), f θ a) A := by
    rw [fcal, cfc_real_eq_complex _ hA]
    refine cfc_congr fun a ha => ?_
    obtain ⟨h1, h2, h3⟩ := spec_complex hA hsp a ha
    rw [← integral_wt_kf hs hr hδ hδc h2 h3, ← h1]
  have h2 := cfc_setIntegral measurableSet_Ioo f bd A hf hb hB
  have h3 := integrableOn_cfc measurableSet_Ioo f bd A hf hb hB
  have h4 : EqOn (fun θ => cfc (f θ) A)
      (fun θ => (wt s r θ * (zc r θ + c)^2) • resB A c (zc r θ)) (Ioo 0 (2*π)) := fun θ hθ =>
    cfc_const_mul _ _ A (continuousOn_res hr hA hsp (norm_zc_add hr θ) (zc_ne hr hθ))
  have h5 := (integrableOn_congr_fun h4 measurableSet_Ioo).1 h3
  have h6 : IntegrableOn (fun θ => ⟪u, ((wt s r θ * (zc r θ + c)^2) • resB A c (zc r θ)) v⟫_ℂ)
      (Ioo 0 (2*π)) := (h5.apply_continuousLinearMap v).const_inner u
  have h7 : (fun θ => ⟪u, ((wt s r θ * (zc r θ + c)^2) • resB A c (zc r θ)) v⟫_ℂ) =
      fun θ => wt s r θ * (zc r θ + c)^2 * ⟪u, resB A c (zc r θ) v⟫_ℂ := by
    funext θ; exact inner_smul_right _ _ _
  rw [h7] at h6
  refine ⟨h6, ?_⟩
  rw [h1, h2, setIntegral_congr_fun measurableSet_Ioo h4, ContinuousLinearMap.integral_apply h5,
    ← integral_inner (h5.apply_continuousLinearMap v), ← h7]

end Operator

end NextOrder.Fourth.OV
