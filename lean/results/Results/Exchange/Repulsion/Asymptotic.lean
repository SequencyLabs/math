import Results.Exchange.Repulsion.Moments
import Results.Exchange.Imports

/-! Package B9, helpers: `√ξ · ∫₀^π e^(-ξ sin²(t/2)) cos²(t/2) dt → √π`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Real intervalIntegral Set

namespace Results.Exchange.Repulsion

/-- The substitution `u = sin(t/2)`. -/
theorem mA_eq_interval (ξ : ℝ) :
    mA ξ = ∫ u in (0 : ℝ)..1, 2 * exp (-ξ * u ^ 2) * √(1 - u ^ 2) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := fun t => sin (t / 2)) (f' := fun t => cos (t / 2) / 2)
    (g := fun u => 2 * exp (-ξ * u ^ 2) * √(1 - u ^ 2))
    (fun t _ => hasDerivAt_sin_half t) (Continuous.continuousOn (by fun_prop)) (by fun_prop)
  simp only [zero_div, sin_zero, sin_pi_div_two] at h
  rw [← h]
  unfold mA mom
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le pi_pos.le] at ht
  have hc : 0 ≤ cos (t / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  have hs : √(1 - sin (t / 2) ^ 2) = cos (t / 2) := by rw [← cos_sq', sqrt_sq hc]
  simp only [Function.comp, cq, hs]
  ring

/-- The same integral over the half line: the integrand vanishes beyond `1`. -/
theorem mA_eq_Ioi (ξ : ℝ) :
    mA ξ = ∫ u in Ioi (0 : ℝ), 2 * exp (-ξ * u ^ 2) * √(1 - u ^ 2) := by
  rw [mA_eq_interval, intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self fun u hu => ?_).symm
  have h1 : 1 < u := lt_of_not_ge fun h => hu.2 ⟨hu.1, h⟩
  have h2 : 1 - u ^ 2 ≤ 0 := by nlinarith
  rw [sqrt_eq_zero'.2 h2, mul_zero]

/-- After scaling by `√ξ`. -/
theorem sqrt_mul_mA {ξ : ℝ} (hξ : 0 < ξ) :
    √ξ * mA ξ = ∫ w in Ioi (0 : ℝ), 2 * exp (-w ^ 2) * √(1 - w ^ 2 / ξ) := by
  have hr : 0 < √ξ := sqrt_pos.2 hξ
  have h := integral_comp_mul_left_Ioi
    (fun w : ℝ => 2 * exp (-w ^ 2) * √(1 - w ^ 2 / ξ)) 0 hr
  rw [mul_zero] at h
  have hf : (fun u : ℝ => 2 * exp (-(√ξ * u) ^ 2) * √(1 - (√ξ * u) ^ 2 / ξ))
      = fun u => 2 * exp (-ξ * u ^ 2) * √(1 - u ^ 2) := by
    funext u
    have h1 : (√ξ * u) ^ 2 = ξ * u ^ 2 := by rw [mul_pow, sq_sqrt hξ.le]
    rw [h1, mul_div_cancel_left₀ _ hξ.ne', neg_mul]
  rw [hf, ← mA_eq_Ioi, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- `√ξ A(ξ) → √π`. -/
theorem tendsto_sqrt_mul_mA : Tendsto (fun ξ => √ξ * mA ξ) atTop (𝓝 √π) := by
  have hlim : Tendsto (fun ξ : ℝ => ∫ w in Ioi (0 : ℝ), 2 * exp (-w ^ 2) * √(1 - w ^ 2 / ξ))
      atTop (𝓝 (∫ w in Ioi (0 : ℝ), 2 * exp (-w ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => 2 * exp (-w ^ 2))
      (Eventually.of_forall fun ξ => Continuous.aestronglyMeasurable (by fun_prop)) ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with ξ hξ
      refine Eventually.of_forall fun w => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [sqrt_le_one]
      have : 0 ≤ w ^ 2 / ξ := div_nonneg (sq_nonneg _) hξ.le
      linarith
    · have h := (integrable_exp_neg_mul_sq one_pos).const_mul 2
      simp only [neg_one_mul] at h
      exact h.integrableOn
    · refine Eventually.of_forall fun w => ?_
      have h0 : Tendsto (fun ξ : ℝ => w ^ 2 / ξ) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds tendsto_id
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).sqrt
      rw [sub_zero, sqrt_one] at h1
      simpa using h1.const_mul (2 * exp (-w ^ 2))
  have hval : ∫ w in Ioi (0 : ℝ), 2 * exp (-w ^ 2) = √π := by
    have h := integral_gaussian_Ioi 1
    simp only [neg_one_mul, div_one] at h
    rw [MeasureTheory.integral_const_mul, h]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  exact (sqrt_mul_mA hξ).symm

end Results.Exchange.Repulsion
