module

public import NextOrder.Fourth.OneVariable.Contour
public import NextOrder.Assembly.Calculus

/-!
# The contour integrals of `(-w-z)^{-(2k+1)/2}`

`integral_wt_g0_pow`: the integral of `(-z)^s (-w-z)^{-(2k+1)/2}` over the contour is a multiple of
the `k`-th derivative `Nk s k` of `v ↦ (2π)⁻¹ ∫ max(v-p²,0)^s dp`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

namespace NextOrder.Fourth.OV

/-- `∫ dp/(p²+Q) = π Q^{-1/2}` for complex `Q` off the negative half-line. -/
theorem integral_inv_sq_add {Q : ℂ} (hQ : Q ∈ slitPlane)
    (hi : Integrable fun p : ℝ => ((p:ℂ)^2 + Q)⁻¹) :
    ∫ p : ℝ, ((p:ℂ)^2 + Q)⁻¹ = π * Q ^ (-(1/2) : ℂ) := by
  set κ := Q ^ ((1/2 : ℝ) : ℂ) with hκ
  have k1 : κ^2 = Q := by rw [hκ, ← cpow_nat_mul]; norm_num
  have hQ0 := slitPlane_ne_zero hQ
  have k2 : 0 < κ.re := by
    rw [hκ, cpow_ofReal_re]
    refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hQ0) _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [neg_pi_lt_arg Q]
    · have := (arg_le_pi Q).lt_of_ne (slitPlane_arg_ne_pi hQ)
      linarith
  have k3 : κ ≠ 0 := fun h => by rw [h] at k2; simp at k2
  have k4 : Q ^ (-(1/2) : ℂ) = κ⁻¹ := by rw [cpow_neg, hκ]; norm_num
  have sm (p : ℝ) : (p:ℂ) - I * κ ∈ slitPlane := by right; simp; exact k2.ne'
  have sp (p : ℝ) : (p:ℂ) + I * κ ∈ slitPlane := by right; simp; exact k2.ne'
  let F : ℝ → ℂ := fun p => (2 * I * κ)⁻¹ * (log ((p:ℂ) - I * κ) - log ((p:ℂ) + I * κ))
  have hF (p : ℝ) : HasDerivAt F ((p:ℂ)^2 + Q)⁻¹ p := by
    have h1 : HasDerivAt (fun p : ℂ => (2 * I * κ)⁻¹ * (log (p - I * κ) - log (p + I * κ)))
        ((2 * I * κ)⁻¹ * (((p:ℂ) - I * κ)⁻¹ - ((p:ℂ) + I * κ)⁻¹)) (p:ℂ) := by
      have a1 := ((hasDerivAt_id' (p:ℂ)).sub_const (I * κ)).clog (sm p)
      have a2 := ((hasDerivAt_id' (p:ℂ)).add_const (I * κ)).clog (sp p)
      have := (a1.fun_sub a2).const_mul (2 * I * κ)⁻¹
      simpa only [one_div] using this
    refine h1.comp_ofReal.congr_deriv ?_
    have n1 := slitPlane_ne_zero (sm p)
    have n2 := slitPlane_ne_zero (sp p)
    have n3 : (p:ℂ)^2 + Q = ((p:ℂ) - I * κ) * ((p:ℂ) + I * κ) := by
      rw [← k1]; ring_nf; rw [I_sq]; ring
    rw [n3]
    field_simp
    ring
  -- the limits
  have lim (s : ℂ) : Tendsto (fun q : ℝ => log (1 + s / q)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ => 1 + s / (q:ℂ)) atTop (𝓝 1) := by
      have : Tendsto (fun q : ℝ => s * ((q⁻¹ : ℝ) : ℂ)) atTop (𝓝 (s * ((0:ℝ):ℂ))) :=
        ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul s
      simp only [ofReal_zero, mul_zero] at this
      simpa [div_eq_mul_inv] using this.const_add 1
    have h2 := (continuousAt_clog one_mem_slitPlane).tendsto.comp h1
    rw [log_one] at h2
    exact h2
  have e1 (s : ℂ) (hs : s.im ≠ 0) (q : ℝ) (hq : 0 < q) :
      log ((q:ℂ) + s) = Real.log q + log (1 + s / q) := by
    have h0 : (q:ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
    have h1 : (q:ℂ) + s = q * (1 + s / q) := by field_simp
    have h2 : 1 + s / (q:ℂ) ≠ 0 := by
      intro h
      have h3 : (q:ℂ) + s = 0 := by rw [h1, h, mul_zero]
      have := congrArg Complex.im h3
      simp at this; exact hs this
    rw [h1, log_ofReal_mul hq h2]
  have him : (I * κ).im = κ.re := by simp
  have him' : (-(I * κ)).im = -κ.re := by simp
  have ltop : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ => (2 * I * κ)⁻¹ * (log (1 + (-(I*κ)) / q) - log (1 + (I*κ) / q)))
        atTop (𝓝 0) := by simpa using ((lim (-(I*κ))).sub (lim (I*κ))).const_mul (2 * I * κ)⁻¹
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    simp only [F]
    rw [sub_eq_add_neg (q:ℂ), e1 _ (by rw [him']; linarith) q hq,
      e1 _ (by rw [him]; exact k2.ne') q hq]
    ring
  have lbot : Tendsto F atBot (𝓝 (-(π / κ))) := by
    have h1 : Tendsto (fun q : ℝ => (2 * I * κ)⁻¹ * (log (1 + (I*κ) / q) - log (1 + (-(I*κ)) / q)
        - 2 * π * I)) atTop (𝓝 ((2 * I * κ)⁻¹ * (0 - 0 - 2 * π * I))) :=
      (((lim (I*κ)).sub (lim (-(I*κ)))).sub_const _).const_mul _
    have h2 : (2 * I * κ)⁻¹ * (0 - 0 - 2 * π * I) = -(π / κ) := by field_simp; ring
    rw [h2] at h1
    have h3 := h1.comp tendsto_neg_atBot_atTop
    refine h3.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with p hp
    have hq : 0 < -p := by linarith
    simp only [F, Function.comp_apply]
    have w1 : (p:ℂ) - I * κ = -(((-p : ℝ) : ℂ) + I * κ) := by push_cast; ring
    have w2 : (p:ℂ) + I * κ = -(((-p : ℝ) : ℂ) + -(I * κ)) := by push_cast; ring
    have l1 : log (-(((-p : ℝ) : ℂ) + I * κ)) = log (((-p : ℝ) : ℂ) + I * κ) - π * I := by
      rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos (by simp; exact k2)]
      push_cast; ring
    have l2 : log (-(((-p : ℝ) : ℂ) + -(I * κ))) = log (((-p : ℝ) : ℂ) + -(I * κ)) + π * I := by
      rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg (by simp; exact k2)]
      push_cast; ring
    rw [w1, w2, l1, l2, e1 _ (by rw [him]; exact k2.ne') _ hq, e1 _ (by rw [him']; linarith) _ hq]
    ring
  rw [integral_of_hasDerivAt_of_tendsto hF hi lbot ltop, k4]
  rw [zero_sub, neg_neg, div_eq_mul_inv]

/-- The denominators, uniformly in `p`. -/
theorem den_unif {r : ℝ} (hr : 0 < r) : ∃ k, 0 < k ∧ ∀ z : ℂ, ‖z + r‖ = r → ∀ v, 0 ≤ v → v ≤ r/2 →
    ∀ p : ℝ, k * ‖z‖ * (1 + p^2) ≤ ‖((p^2 - v : ℝ) : ℂ) - z‖ := by
  refine ⟨min (1/(2*(1 + 6*r))) (1/(2*r) * (1/(2*(1 + 1/(6*r))))), by positivity,
    fun z hz v h0 h1 p => ?_⟩
  set k := min (1/(2*(1 + 6*r))) (1/(2*r) * (1/(2*(1 + 1/(6*r))))) with hk
  have hk0 : 0 < k := by positivity
  have hz2 := norm_le_circle hr hz
  have hn := norm_nonneg z
  rcases le_or_gt (p^2) (6*r) with h | h
  · refine le_trans ?_ (norm_sub_circle hr hz (E := p^2 - v) (by nlinarith [sq_nonneg p]))
    have a1 : k ≤ 1/(2*(1 + 6*r)) := min_le_left _ _
    calc k * ‖z‖ * (1 + p^2) ≤ 1/(2*(1 + 6*r)) * ‖z‖ * (1 + 6*r) := by gcongr
      _ = _ := by field_simp
  · have a1 : k ≤ 1/(2*r) * (1/(2*(1 + 1/(6*r)))) := min_le_right _ _
    have a2 : p^2/2 ≤ ‖((p^2 - v : ℝ) : ℂ) - z‖ := by
      have := norm_sub_norm_le ((p^2 - v : ℝ) : ℂ) z
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
      linarith
    refine le_trans ?_ a2
    have a3 : 1 + p^2 ≤ (1 + 1/(6*r)) * p^2 := by
      have : 1 ≤ 1/(6*r) * p^2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    calc k * ‖z‖ * (1 + p^2) ≤
        (1/(2*r) * (1/(2*(1 + 1/(6*r))))) * (2*r) * ((1 + 1/(6*r)) * p^2) := by
          gcongr
      _ = _ := by field_simp

/-- **The leading term.** -/
theorem integral_wt_g0 {s r : ℝ} (hs : 1/2 ≤ s) (hr : 0 < r) {v : ℝ} (hv : 0 < v) (hvr : v ≤ r/2) :
    ∫ θ in Ioo 0 (2*π), wt s r θ * g0 (zc r θ) v =
      (((π)⁻¹ * ∫ p : ℝ, max (v - p^2) 0 ^ s : ℝ) : ℂ) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨k, hk, hden⟩ := den_unif hr
  have hp0 : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  let f : ℝ → ℝ → ℂ := fun θ p => wt s r θ * (((p^2 - v : ℝ) : ℂ) - zc r θ)⁻¹
  have hb (θ : ℝ) (hθ : θ ∈ Ioo 0 (2*π)) (p : ℝ) : ‖f θ p‖ ≤
      (k⁻¹ * (r * (2*r) ^ (s - 1/2) * ‖zc r θ‖ ^ (-(1/2) : ℝ))) * (1 + p^2)⁻¹ := by
    have h0 := norm_pos_iff.2 (zc_ne hr hθ)
    have h1 := hden (zc r θ) (norm_zc_add hr θ) v hv.le hvr p
    have h2 := norm_wt_div_le hs hr hθ
    simp only [f, norm_mul, norm_inv]
    calc _ ≤ ‖wt s r θ‖ * (k * ‖zc r θ‖ * (1 + p^2))⁻¹ := by gcongr
      _ = k⁻¹ * (‖wt s r θ‖ / ‖zc r θ‖) * (1 + p^2)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioo 0 (2*π))).prod volume) := by
    have h1 := ((integrableOn_norm_zc hr).const_mul (r * (2*r) ^ (s - 1/2))).const_mul k⁻¹
    refine (h1.mul_prod integrable_inv_one_add_sq).mono' ?_ ?_
    · have c1 := continuous_wt hs0 hr
      have c2 := continuous_zc r
      exact ((c1.comp continuous_fst).measurable.mul
        (by fun_prop : Continuous fun x : ℝ × ℝ => ((x.2^2 - v : ℝ) : ℂ) - zc r x.1).measurable.inv
          ).aestronglyMeasurable
    · have : ∀ᵐ x ∂((volume.restrict (Ioo 0 (2*π))).prod (volume : Measure ℝ)),
          x.1 ∈ Ioo 0 (2*π) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [this] with x hx
      exact hb x.1 hx x.2
  have e1 : ∀ θ ∈ Ioo 0 (2*π), wt s r θ * g0 (zc r θ) v = (π:ℂ)⁻¹ * ∫ p, f θ p := fun θ hθ => by
    have hz := norm_zc_add hr θ
    have hQ := slit_circle hr hz (zc_ne hr hθ) (w := v) (by linarith)
    have h2 : (fun p : ℝ => ((p:ℂ)^2 + (-(v:ℂ) - zc r θ))⁻¹) =
        fun p : ℝ => (((p^2 - v : ℝ) : ℂ) - zc r θ)⁻¹ := by
      funext p; congr 1; push_cast; ring
    have h0 := norm_pos_iff.2 (zc_ne hr hθ)
    have hi : Integrable fun p : ℝ => ((p:ℂ)^2 + (-(v:ℂ) - zc r θ))⁻¹ := by
      rw [h2]
      refine (integrable_inv_one_add_sq.const_mul (k * ‖zc r θ‖)⁻¹).mono'
        (Measurable.aestronglyMeasurable (Measurable.inv
          (by fun_prop : Continuous fun p : ℝ => ((p^2 - v : ℝ) : ℂ) - zc r θ).measurable))
        (.of_forall fun p => ?_)
      rw [norm_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) (hden _ hz v hv.le hvr p)
    have h3 := integral_inv_sq_add hQ hi
    simp only [f]
    rw [integral_const_mul, ← h2, h3, g0]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo e1, integral_const_mul,
    integral_integral_swap hint]
  have e2 : ∀ p : ℝ, ∫ θ in Ioo 0 (2*π), f θ p = ((max (v - p^2) 0 ^ s : ℝ) : ℂ) := fun p => by
    have h := integral_wt_div hs hr (P := fun _ => 1) (differentiable_const _) (E := p^2 - v)
      (by nlinarith [sq_nonneg p])
    simp only [mul_one, neg_sub, one_div] at h
    exact h
  simp_rw [e2]
  rw [ofReal_mul, ofReal_inv]
  congr 1
  exact integral_ofReal

/-- The coefficients of the higher terms: differentiation in `v`. -/
theorem hasDerivAt_integral_g0 {s r : ℝ} (hs : 1/2 ≤ s) (hr : 0 < r) (k : ℕ) {v : ℝ} (hv : 0 < v)
    (hvr : v < r) :
    HasDerivAt (fun v : ℝ => ∫ θ in Ioo 0 (2*π), wt s r θ * g0 (zc r θ) v ^ (2*k+1))
      ((2*k+1)/2 * ∫ θ in Ioo 0 (2*π), wt s r θ * g0 (zc r θ) v ^ (2*(k+1)+1)) v := by
  have hs0 : 0 < s := by linarith
  set ε := min (v/2) (r - v) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hball : ∀ w ∈ ball v ε, v/2 ≤ w ∧ w < r := fun w hw => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hw
    have h1 := min_le_left (v/2) (r - v)
    have h2 := min_le_right (v/2) (r - v)
    constructor <;> linarith [hw.1, hw.2]
  have hg (θ : ℝ) (hθ : θ ∈ Ioo 0 (2*π)) (w : ℝ) (hw : w ∈ ball v ε) :
      ‖g0 (zc r θ) w‖ ≤ (v/2) ^ (-(1/2) : ℝ) := by
    obtain ⟨h1, h2⟩ := hball w hw
    have h3 := (norm_add_circle hr (norm_zc_add hr θ) (w := w) (by linarith) h2.le).1
    have h4 := slit_circle hr (norm_zc_add hr θ) (zc_ne hr hθ) (w := w) (by linarith)
    have e : (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) := by push_cast; ring
    rw [g0, e, norm_cpow_of_ne_zero (slitPlane_ne_zero h4)]
    simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (h1.trans h3) (by norm_num)
  have hm (w : ℝ) (j : ℕ) : AEStronglyMeasurable (fun θ => wt s r θ * g0 (zc r θ) w ^ j)
      (volume.restrict (Ioo 0 (2*π))) := by
    have c1 := (continuous_wt hs0 hr).measurable
    have c2 : Measurable fun θ => g0 (zc r θ) w := by
      unfold g0
      exact (measurable_const.sub (continuous_zc r).measurable).pow_const _
    exact (c1.mul (c2.pow_const j)).aestronglyMeasurable
  have hwt (θ : ℝ) : ‖wt s r θ‖ ≤ r * (2*r) ^ s :=
    (norm_wt_le hs0 hr θ).trans (by
      gcongr; exact norm_le_circle hr (norm_zc_add hr θ))
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 (2*π))) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo 0 (2*π)))
    (F := fun (w : ℝ) θ => wt s r θ * g0 (zc r θ) w ^ (2*k+1))
    (F' := fun (w : ℝ) θ => (2*k+1)/2 * (wt s r θ * g0 (zc r θ) w ^ (2*(k+1)+1)))
    (bound := fun _ => ‖((2*k+1)/2 : ℂ)‖ * (r * (2*r) ^ s * ((v/2) ^ (-(1/2) : ℝ)) ^ (2*(k+1)+1)))
    (x₀ := v) (s := ball v ε) (ball_mem_nhds v hε0) (.of_forall fun w => hm w _) ?_
    ((hm v _).const_mul _) ?_ (integrable_const _) ?_
  · rw [integral_const_mul] at key
    exact key.2
  · refine Integrable.mono' (integrable_const (r * (2*r) ^ s * ((v/2) ^ (-(1/2) : ℝ)) ^ (2*k+1)))
      (hm v _) ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => ?_)
    rw [norm_mul, norm_pow]
    have := hg θ hθ v (mem_ball_self hε0)
    exact mul_le_mul (hwt θ) (pow_le_pow_left₀ (norm_nonneg _) this _) (by positivity)
      (by positivity)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ w hw => ?_
    rw [norm_mul, norm_mul, norm_pow]
    have := hg θ hθ w hw
    gcongr
    exact hwt θ
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ w hw => ?_
    obtain ⟨h1, h2⟩ := hball w hw
    have h4 := slit_circle hr (norm_zc_add hr θ) (zc_ne hr hθ) (w := w) (by linarith)
    refine (((hasDerivAt_g0 h4).pow (2*k+1)).const_mul (wt s r θ)).congr_deriv ?_
    push_cast
    ring_nf

theorem integrable_wt_g0_pow {s r : ℝ} (hs : 1/2 ≤ s) (hr : 0 < r) (j : ℕ) {v : ℝ} (hv : 0 < v)
    (hvr : v < r) : IntegrableOn (fun θ => wt s r θ * g0 (zc r θ) v ^ j) (Ioo 0 (2*π)) := by
  have hs0 : 0 < s := by linarith
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 (2*π))) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have c2 : Measurable fun θ => g0 (zc r θ) v := by
    unfold g0
    exact (measurable_const.sub (continuous_zc r).measurable).pow_const _
  refine Integrable.mono' (integrable_const (r * (2*r) ^ s * (v ^ (-(1/2) : ℝ)) ^ j))
    (((continuous_wt hs0 hr).measurable.mul (c2.pow_const j)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => ?_)
  have h3 := (norm_add_circle hr (norm_zc_add hr θ) hv hvr.le).1
  have h4 := slit_circle hr (norm_zc_add hr θ) (zc_ne hr hθ) (w := v) (by linarith)
  have hg : ‖g0 (zc r θ) v‖ ≤ v ^ (-(1/2) : ℝ) := by
    have e : (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) := by push_cast; ring
    rw [g0, e, norm_cpow_of_ne_zero (slitPlane_ne_zero h4)]
    simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_rpow_of_nonpos hv h3 (by norm_num)
  have hwt : ‖wt s r θ‖ ≤ r * (2*r) ^ s :=
    (norm_wt_le hs0 hr θ).trans (by gcongr; exact norm_le_circle hr (norm_zc_add hr θ))
  rw [norm_mul, norm_pow]
  exact mul_le_mul hwt (pow_le_pow_left₀ (norm_nonneg _) hg _) (by positivity) (by positivity)

/-- `∫ max(1-p²,0)^s dp`. -/
def cS (s : ℝ) : ℝ := ∫ p : ℝ, max (1 - p^2) 0 ^ s

/-- The `k`-th derivative of `v ↦ (2π)⁻¹ cS s v^{s+1/2}`. -/
def Nk (s : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  (∏ i ∈ Finset.range k, (s + 1/2 - i)) * (cS s / (2*π)) * v ^ (s + 1/2 - k : ℝ)

theorem integral_max_pow {s v : ℝ} (hv : 0 < v) :
    ∫ p : ℝ, max (v - p^2) 0 ^ s = cS s * v ^ (s + 1/2) := by
  have h1 := Measure.integral_comp_mul_left (fun p : ℝ => max (v - p^2) 0 ^ s) (√v)
  have h0 : 0 < √v := Real.sqrt_pos.2 hv
  have h2 : ∀ p : ℝ, max (v - (√v * p)^2) 0 ^ s = v ^ s * max (1 - p^2) 0 ^ s := fun p => by
    rw [mul_pow, Real.sq_sqrt hv.le, ← Real.mul_rpow hv.le (le_max_right _ _),
      mul_max_of_nonneg _ _ hv.le]
    congr 2 <;> ring
  simp_rw [h2] at h1
  rw [integral_const_mul, abs_of_pos (inv_pos.2 h0), smul_eq_mul, inv_mul_eq_div,
    eq_div_iff h0.ne'] at h1
  rw [← h1, cS, Real.rpow_add hv, ← Real.sqrt_eq_rpow]; ring

/-- **The integrals of all odd powers** of `g = (-v-z)^{-1/2}`. -/
theorem integral_wt_g0_pow {s r : ℝ} (hs : 1/2 ≤ s) (hr : 0 < r) (k : ℕ) :
    ∀ v, 0 < v → v < r/2 → ∫ θ in Ioo 0 (2*π), wt s r θ * g0 (zc r θ) v ^ (2*k+1) =
      ((2 * (∏ i ∈ Finset.range k, (2 / (2*i+1) : ℝ)) * Nk s k v : ℝ) : ℂ) := by
  induction k with
  | zero =>
    intro v hv hvr
    simp only [mul_zero, zero_add, pow_one, Finset.range_zero, Finset.prod_empty, Nk,
      CharP.cast_eq_zero, sub_zero, one_mul, mul_one]
    rw [integral_wt_g0 hs hr hv hvr.le, integral_max_pow hv]
    congr 1
    have := Real.pi_ne_zero
    field_simp
  | succ k ih =>
    intro v hv hvr
    have h1 := hasDerivAt_integral_g0 hs hr k hv (by linarith)
    have h2 : HasDerivAt (fun v : ℝ => ((2 * (∏ i ∈ Finset.range k, (2 / (2*i+1) : ℝ)) *
        Nk s k v : ℝ) : ℂ))
      ((2 * (∏ i ∈ Finset.range k, (2 / (2*i+1) : ℝ)) * Nk s (k+1) v : ℝ) : ℂ) v := by
      have h3 : HasDerivAt (Nk s k) (Nk s (k+1) v) v := by
        have := (Real.hasDerivAt_rpow_const (p := s + 1/2 - k) (Or.inl hv.ne')).const_mul
          ((∏ i ∈ Finset.range k, (s + 1/2 - i)) * (cS s / (2*π)))
        refine this.congr_deriv ?_
        rw [Nk, Finset.prod_range_succ]
        have e : (s + 1/2 - ((k+1 : ℕ) : ℝ)) = s + 1/2 - k - 1 := by push_cast; ring
        rw [e]; ring
      exact (h3.const_mul _).ofReal_comp
    have h4 : (fun v : ℝ => ∫ θ in Ioo 0 (2*π), wt s r θ * g0 (zc r θ) v ^ (2*k+1)) =ᶠ[𝓝 v]
        fun v : ℝ => ((2 * (∏ i ∈ Finset.range k, (2 / (2*i+1) : ℝ)) * Nk s k v : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds hv hvr] with w hw using ih w hw.1 hw.2
    have h5 := h1.unique (h2.congr_of_eventuallyEq h4)
    have h6 : ((2*k+1)/2 : ℂ) ≠ 0 := by
      have : ((2*k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast at this
      exact div_ne_zero this two_ne_zero
    rw [Finset.prod_range_succ]
    have h7 : ((2*k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine mul_left_cancel₀ h6 (h5.trans ?_)
    push_cast at h7 ⊢
    field_simp

end NextOrder.Fourth.OV
