/-
D69N formalization, node K7 (`K7_GradientRepresentation`): a function on `ℝ³` that tends to zero
is recovered from its gradient.  Proved here.
-/
module

public import D69N.Route.Statements
public import D69N.Foundations.HydrogenTrial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# K7: the gradient representation

`ψ(x) = -(1/4π) ∫ ∇ψ(y)·(y - x) |y - x|⁻³ dy` for `ψ : ℝ³ → ℝ` tending to `0` at infinity.

Both clauses of the node follow from one theorem, `K7.representation`, for functions `ψ` that are
differentiable almost everywhere and absolutely continuous along every ray issuing from `x`.  In
polar coordinates `y = x + rω` at `x` the factor `r²` cancels the kernel, and the integral is
`∫_{S²} ∫_0^∞ ∇ψ(x + rω)·ω dr dω`.  For almost every `ω`, `ψ` is differentiable at `x + rω` for
almost every `r > 0`, so the inner integrand is the derivative of `r ↦ ψ(x + rω)`, and the
fundamental theorem of calculus for absolutely continuous functions gives `-ψ(x)`.

* `C¹` functions are differentiable everywhere, and `C¹` along rays.
* Lipschitz functions are differentiable almost everywhere (Rademacher), and Lipschitz along rays.

No mollification is needed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Metric Module Filter
open scoped Topology

namespace D69N

namespace K7

/-! ## Polar coordinates at the origin -/

/-- Integrability on `(0,∞)` against `volumeIoiPow n`, that is, with the weight `rⁿ`. -/
theorem integrable_volumeIoiPow_iff (n : ℕ) (w : ℝ → ℝ) :
    Integrable (fun r : Ioi (0:ℝ) => w r.val) (Measure.volumeIoiPow n)
      ↔ IntegrableOn (fun r => r ^ n * w r) (Ioi (0:ℝ)) := by
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp),
    integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine integrable_congr (ae_of_all _ fun r => ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (pow_nonneg (mem_Ioi.1 r.2).le _)]

/-- The integral on `(0,∞)` against `volumeIoiPow n` has the weight `rⁿ`. -/
theorem integral_volumeIoiPow_eq (n : ℕ) (w : ℝ → ℝ) :
    ∫ r : Ioi (0:ℝ), w r.val ∂(Measure.volumeIoiPow n) = ∫ r in Ioi (0:ℝ), r ^ n * w r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_subtype_comap measurableSet_Ioi (fun r => (r ^ n).toNNReal • w r)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.1 hr).le _), smul_eq_mul]

/-- Polar coordinates on `ℝ³ ∖ {0}` preserve the measure. -/
theorem measurePreserving_polar :
    MeasurePreserving (homeomorphUnitSphereProd E3) ((volume : Measure E3).comap (↑))
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rwa [show finrank ℝ E3 = 3 from finrank_euclideanSpace_fin] at hmp

/-- The inverse of polar coordinates is `(ω, r) ↦ rω`. -/
theorem polar_smul (z : ({0}ᶜ : Set E3)) :
    (homeomorphUnitSphereProd E3 z).2.val • ((homeomorphUnitSphereProd E3 z).1 : E3) = z.val := by
  have hz : ‖(z : E3)‖ ≠ 0 := norm_ne_zero_iff.2 z.2
  rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul,
    mul_inv_cancel₀ hz, one_smul]

theorem integrable_polar {F : E3 → ℝ} (hF : Integrable F) :
    Integrable (fun p : sphere (0 : E3) 1 × Ioi (0:ℝ) => F (p.2.val • (p.1 : E3)))
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
  refine (measurePreserving_polar.integrable_comp_emb (Homeomorph.measurableEmbedding _)).1 ?_
  refine ((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1
    hF.integrableOn).congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, polar_smul]

/-- For integrable `F` on `ℝ³` and almost every direction `ω`, `r ↦ r² F(rω)` is integrable. -/
theorem ae_integrableOn_ray {F : E3 → ℝ} (hF : Integrable F) :
    ∀ᵐ ω : sphere (0 : E3) 1 ∂(volume : Measure E3).toSphere,
      IntegrableOn (fun r : ℝ => r ^ 2 * F (r • (ω : E3))) (Ioi 0) := by
  filter_upwards [(integrable_polar hF).prod_right_ae] with ω hω
  exact (integrable_volumeIoiPow_iff 2 fun r => F (r • (ω : E3))).1 hω

/-- **Polar coordinates in `ℝ³`**: `∫ F = ∫_{S²} ∫_0^∞ r² F(rω) dr dω`. -/
theorem integral_eq_polar {F : E3 → ℝ} (hF : Integrable F) :
    ∫ z, F z = ∫ ω : sphere (0 : E3) 1, (∫ r in Ioi (0:ℝ), r ^ 2 * F (r • (ω : E3)))
      ∂(volume : Measure E3).toSphere := by
  have h1 : ∫ z, F z = ∫ p : sphere (0 : E3) 1 × Ioi (0:ℝ), F (p.2.val • (p.1 : E3))
      ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [← measurePreserving_polar.integral_comp (Homeomorph.measurableEmbedding _)]
    simp only [polar_smul]
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  rw [h1, integral_prod _ (integrable_polar hF)]
  exact integral_congr_ae (ae_of_all _ fun ω =>
    integral_volumeIoiPow_eq 2 fun r => F (r • (ω : E3)))

/-- What holds almost everywhere in `ℝ³` holds, for almost every direction `ω`, at almost every
point of the ray `{rω : r > 0}`. -/
theorem ae_ray_of_ae {P : E3 → Prop} (hP : ∀ᵐ z : E3, P z) :
    ∀ᵐ ω : sphere (0 : E3) 1 ∂(volume : Measure E3).toSphere, ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))),
      P (r • (ω : E3)) := by
  have h1 : ∀ᵐ p ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)),
      P (p.2.val • (p.1 : E3)) := by
    rw [← measurePreserving_polar.map_eq, (Homeomorph.measurableEmbedding _).ae_map_iff]
    simp only [polar_smul]
    have h2 := ae_restrict_of_ae (s := ({0}ᶜ : Set E3)) hP
    rwa [ae_restrict_iff_subtype (measurableSet_singleton _).compl] at h2
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with ω hω
  rw [ae_restrict_iff_subtype measurableSet_Ioi]
  rw [Measure.volumeIoiPow, ae_withDensity_iff (by fun_prop)] at hω
  filter_upwards [hω] with r hr
  exact hr (by simpa using (mem_Ioi.1 r.2).ne')

/-- The area of the unit sphere of `ℝ³` is `4π`. -/
theorem toSphere_real_univ : (volume : Measure E3).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_unitBall_E3]
  push_cast
  ring

/-! ## One ray -/

/-- **One ray.**  If `r ↦ ψ(x + rω)` is absolutely continuous on every `[0, R]`, `ψ` is
differentiable at almost every point of the ray and tends to `0` along it, and
`r ↦ ∇ψ(x + rω)·ω` is integrable, then `∫_0^∞ ∇ψ(x + rω)·ω dr = -ψ(x)`. -/
theorem integral_ray {ψ : E3 → ℝ} {x ω : E3}
    (hac : ∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval (fun r : ℝ => ψ (x + r • ω)) 0 R)
    (hdiff : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))), DifferentiableAt ℝ ψ (x + r • ω))
    (hlim : Tendsto (fun r : ℝ => ψ (x + r • ω)) atTop (𝓝 0))
    (hint : IntegrableOn (fun r : ℝ => fderiv ℝ ψ (x + r • ω) ω) (Ioi 0)) :
    ∫ r in Ioi (0:ℝ), fderiv ℝ ψ (x + r • ω) ω = -ψ x := by
  have hderiv : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))),
      deriv (fun r : ℝ => ψ (x + r • ω)) r = fderiv ℝ ψ (x + r • ω) ω := by
    filter_upwards [hdiff] with r hr
    have h1 : HasDerivAt (fun r : ℝ => x + r • ω) ω r := by
      simpa using ((hasDerivAt_id r).smul_const ω).const_add x
    exact (hr.hasFDerivAt.comp_hasDerivAt r h1).deriv
  have h1 : Tendsto (fun R : ℝ => ∫ r in (0:ℝ)..R, fderiv ℝ ψ (x + r • ω) ω) atTop
      (𝓝 (∫ r in Ioi (0:ℝ), fderiv ℝ ψ (x + r • ω) ω)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h2 : Tendsto (fun R : ℝ => ψ (x + R • ω) - ψ x) atTop (𝓝 (0 - ψ x)) :=
    hlim.sub_const _
  rw [zero_sub] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  have h3 := (hac R hR).integral_deriv_eq_sub
  simp only [zero_smul, add_zero] at h3
  rw [← h3, intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hderiv)

/-! ## The representation -/

/-- **Gradient representation, general form.**  Let `ψ : ℝ³ → ℝ` be differentiable almost
everywhere, absolutely continuous along every ray issuing from `x`, tend to `0` at infinity, and
let `∇ψ(y)·(y - x)|y - x|⁻³` be integrable.  Then
`ψ(x) = -(1/4π) ∫ ∇ψ(y)·(y - x)|y - x|⁻³ dy`. -/
theorem representation {ψ : E3 → ℝ} {x : E3}
    (hac : ∀ (ω : E3) (R : ℝ), 0 ≤ R →
      AbsolutelyContinuousOnInterval (fun r : ℝ => ψ (x + r • ω)) 0 R)
    (hdiff : ∀ᵐ y, DifferentiableAt ℝ ψ y) (hlim : Tendsto ψ (cocompact E3) (𝓝 0))
    (hint : Integrable (fun y => fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3)) :
    ψ x = -(1 / (4 * Real.pi)) * ∫ y, fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3 := by
  set F : E3 → ℝ := fun z => fderiv ℝ ψ (x + z) z / ‖z‖ ^ 3 with hF_def
  have hFint : Integrable F := by
    simpa [hF_def] using hint.comp_add_left x
  have hFeq : ∫ y, fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3 = ∫ z, F z := by
    rw [← integral_add_left_eq_self _ x]
    simp [hF_def]
  have hdiff' : ∀ᵐ z : E3, DifferentiableAt ℝ ψ (x + z) :=
    (measurePreserving_add_left volume x).quasiMeasurePreserving.ae hdiff
  -- the weight cancels the kernel
  have hw : ∀ (ω : sphere (0 : E3) 1) (r : ℝ), r ∈ Ioi (0:ℝ) →
      r ^ 2 * F (r • (ω : E3)) = fderiv ℝ ψ (x + r • (ω : E3)) (ω : E3) := by
    intro ω r hr
    have hr0 : (0:ℝ) < r := hr
    have hω : ‖(ω : E3)‖ = 1 := by simp
    simp only [hF_def, norm_smul, hω, mul_one, map_smul, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos hr0]
    field_simp
  have hray : ∀ᵐ ω : sphere (0 : E3) 1 ∂(volume : Measure E3).toSphere,
      ∫ r in Ioi (0:ℝ), r ^ 2 * F (r • (ω : E3)) = -ψ x := by
    filter_upwards [ae_integrableOn_ray hFint, ae_ray_of_ae hdiff'] with ω h1 h2
    rw [setIntegral_congr_fun measurableSet_Ioi (hw ω)]
    refine integral_ray (hac ω) h2 (hlim.comp ?_)
      ((integrableOn_congr_fun (hw ω) measurableSet_Ioi).1 h1)
    rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hω : ‖(ω : E3)‖ = 1 := by simp
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-‖x‖) tendsto_id)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have h3 : ‖r • (ω : E3)‖ = r := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr]
    have h4 := norm_sub_le (x + r • (ω : E3)) x
    rw [add_sub_cancel_left, h3] at h4
    simp only [id]
    linarith
  rw [hFeq, integral_eq_polar hFint, integral_congr_ae hray, integral_const, toSphere_real_univ,
    smul_eq_mul]
  have := Real.pi_ne_zero
  field_simp

/-! ## The kernel of a Lipschitz function with compact support -/

theorem abs_kernel_le (L : E3 →L[ℝ] ℝ) (v : E3) : |L v / ‖v‖ ^ 3| ≤ ‖L‖ / ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [abs_div, abs_of_pos (pow_pos hv' 3), div_le_div_iff₀ (pow_pos hv' 3) (pow_pos hv' 2)]
  have h := L.le_opNorm v
  rw [Real.norm_eq_abs] at h
  calc |L v| * ‖v‖ ^ 2 ≤ ‖L‖ * ‖v‖ * ‖v‖ ^ 2 := by gcongr
    _ = ‖L‖ * ‖v‖ ^ 3 := by ring

theorem measurable_kernel (ψ : E3 → ℝ) (x : E3) :
    Measurable (fun y => fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3) := by
  have h : Measurable (fun y => fderiv ℝ ψ y (y - x)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((measurable_fderiv ℝ ψ).prodMk (measurable_id.sub_const x))
  exact h.div (by fun_prop)

/-- `|∇ψ(y)·(y - x)|/|y - x|³ ≤ |∇ψ(y)|/|y - x|²`, so the first is integrable if the second is. -/
theorem integrable_kernel_of_norm {ψ : E3 → ℝ} {x : E3}
    (h : Integrable (fun y => ‖fderiv ℝ ψ y‖ / ‖y - x‖ ^ 2)) :
    Integrable (fun y => fderiv ℝ ψ y (y - x) / ‖y - x‖ ^ 3) :=
  h.mono' (measurable_kernel ψ x).aestronglyMeasurable
    (ae_of_all _ fun y => abs_kernel_le (fderiv ℝ ψ y) (y - x))

/-- `|y - x|⁻²` is integrable on every ball about `x` in `ℝ³`. -/
theorem integrableOn_ball_inv_sq (x : E3) (R : ℝ) :
    Integrable (fun y : E3 => (ball x R).indicator (fun y => 1 / ‖y - x‖ ^ 2) y) := by
  have h : Integrable (fun z : E3 => (Iio R).indicator (fun r : ℝ => 1 / r ^ 2) ‖z‖) := by
    rw [integrable_comp_norm_E3_iff fun r => (Iio R).indicator (fun r : ℝ => 1 / r ^ 2) r]
    have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 R) := by simp
    have h2 : IntegrableOn ((Iio R).indicator fun _ : ℝ => (1:ℝ)) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      exact h1
    refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    by_cases hR : r ∈ Iio R
    · simp only [indicator_of_mem hR]
      field_simp
    · simp only [indicator_of_notMem hR, mul_zero]
  refine (h.comp_sub_right x).congr (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : ‖y - x‖ < R
  · rw [indicator_of_mem (by exact hy : ‖y - x‖ ∈ Iio R),
      indicator_of_mem (by rwa [mem_ball, dist_eq_norm] : y ∈ ball x R)]
  · rw [indicator_of_notMem (by exact hy : ‖y - x‖ ∉ Iio R),
      indicator_of_notMem (by rwa [mem_ball, dist_eq_norm] : y ∉ ball x R)]

/-- For Lipschitz `ψ` with compact support, `|∇ψ(y)| |y - x|⁻²` is integrable. -/
theorem integrable_norm_of_lipschitz {ψ : E3 → ℝ} {M : NNReal} (hL : LipschitzWith M ψ)
    (hc : HasCompactSupport ψ) (x : E3) :
    Integrable (fun y => ‖fderiv ℝ ψ y‖ / ‖y - x‖ ^ 2) := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball x
  refine ((integrableOn_ball_inv_sq x R).const_mul (M : ℝ)).mono'
    ((measurable_fderiv ℝ ψ).norm.div (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hy : y ∈ ball x R
  · rw [indicator_of_mem hy, mul_one_div]
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ hL
  · have h0 : fderiv ℝ ψ y = 0 := by
      by_contra hne
      exact hy (hR (support_fderiv_subset ℝ hne))
    simp [h0, indicator_of_notMem hy]

end K7

/-- **K7, gradient representation.**  `ψ(x) = -(1/4π) ∫ ∇ψ(y)·(y - x) |y - x|⁻³ dy` for
`ψ ∈ C¹(ℝ³)` tending to `0` at infinity with `∫ |∇ψ(y)| |y - x|⁻² dy < ∞`, and for Lipschitz `ψ`
with compact support, when the integrand is integrable. -/
theorem K7_GradientRepresentation_holds : K7_GradientRepresentation := by
  refine ⟨fun ψ hψ hlim x hint => ?_, fun ψ M hL hc x => ?_⟩
  · refine K7.representation (fun ω R _ => ?_)
      (ae_of_all _ fun y => (hψ.differentiable one_ne_zero).differentiableAt) hlim
      (K7.integrable_kernel_of_norm hint)
    have h : ContDiff ℝ 1 (fun r : ℝ => ψ (x + r • ω)) := hψ.comp (by fun_prop)
    exact h.contDiffOn.absolutelyContinuousOnInterval
  · have hint := K7.integrable_kernel_of_norm (K7.integrable_norm_of_lipschitz hL hc x)
    refine ⟨hint, K7.representation (fun ω R _ => ?_) hL.ae_differentiableAt
      hc.is_zero_at_infty hint⟩
    have h : ContDiff ℝ 1 (fun r : ℝ => x + r • ω) := by fun_prop
    exact hL.comp_absolutelyContinuousOnInterval h.contDiffOn.absolutelyContinuousOnInterval

end D69N
