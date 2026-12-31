import Results.Wall.Harnack.Weight

/-! The weighted mean value property in `ℝ³` is equivalent to harmonicity. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff Convolution
open D69N (E3)

noncomputable section

namespace Results.Wall.Harnack

/-- Norm bound for the points of a weighted average. -/
theorem norm_add_smul_le {x z : E3} {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : ‖z‖ ≤ 1) :
    ‖x + ρ • z‖ ≤ ‖x‖ + ρ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hρ]
  nlinarith

/-- Mean value property of a `C²` function whose Laplacian vanishes on a ball. -/
theorem mv_of_laplacian_zero {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) (x : E3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hΔ : ∀ y, ‖y - x‖ ≤ ρ → Laplacian.laplacian H y = 0) :
    ∫ z, H (x + ρ • z) * w z = H x * Iw := by
  set A : ℝ → ℝ := fun s => ∫ z, H (x + (s * ρ) • z) * w z with hA
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt A 0 s := by
    intro s hs
    have h := hasDerivAt_avg (H := H) (hH.of_le one_le_two) (fun _ => x) (fun _ => 0)
      (fun t => hasDerivAt_const t x) continuous_const (fun t => t * ρ) (fun _ => ρ)
      (fun t => hasDerivAt_mul_const ρ) continuous_const s
    have e : ∫ z, fderiv ℝ H (x + (s * ρ) • z) (0 + ρ • z) * w z = 0 := by
      have e1 : ∀ z : E3, fderiv ℝ H (x + (s * ρ) • z) (0 + ρ • z) * w z
          = ρ * (fderiv ℝ H (x + (s * ρ) • z) z * w z) := fun z => by
        rw [zero_add, map_smul, smul_eq_mul, mul_assoc]
      simp_rw [e1]
      rw [integral_const_mul, integral_radial hH]
      have e2 : ∀ z : E3, Laplacian.laplacian H (x + (s * ρ) • z) * χ z = 0 := by
        intro z
        by_cases hz : ‖z‖ ≤ 1
        · rw [hΔ, zero_mul]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hρ)]
          calc s * ρ * ‖z‖ ≤ 1 * ρ * 1 := by
                gcongr
                exact hs.2
            _ = ρ := by ring
        · rw [χ_zero (not_le.1 hz).le, mul_zero]
      simp [e2]
    rw [e] at h
    exact h
  have hc := constant_of_has_deriv_right_zero (f := A) (a := 0) (b := 1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    1 (Set.right_mem_Icc.2 zero_le_one)
  simp only [hA, one_mul, zero_mul, zero_smul, add_zero] at hc
  rw [hc, integral_const_mul, Iw]

/-- A `C²` function with the mean value property at `x` has vanishing Laplacian at `x`. -/
theorem laplacian_zero_of_mv {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) (x : E3) {ρ : ℝ} (hρ : 0 < ρ)
    (hmv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ z, H (x + (s * ρ) • z) * w z = H x * Iw) :
    Laplacian.laplacian H x = 0 := by
  set B : ℝ → ℝ := fun s => ∫ z, Laplacian.laplacian H (x + (s * ρ) • z) * χ z with hB
  have hB0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, B s = 0 := by
    intro s hs
    have h := hasDerivAt_avg (H := H) (hH.of_le one_le_two) (fun _ => x) (fun _ => 0)
      (fun t => hasDerivAt_const t x) continuous_const (fun t => t * ρ) (fun _ => ρ)
      (fun t => hasDerivAt_mul_const ρ) continuous_const s
    have h0 : HasDerivAt (fun t => ∫ z, H (x + (t * ρ) • z) * w z) 0 s := by
      refine (hasDerivAt_const s (H x * Iw)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hmv t ht
    have e := h.unique h0
    have e1 : ∀ z : E3, fderiv ℝ H (x + (s * ρ) • z) (0 + ρ • z) * w z
        = ρ * (fderiv ℝ H (x + (s * ρ) • z) z * w z) := fun z => by
      rw [zero_add, map_smul, smul_eq_mul, mul_assoc]
    simp_rw [e1] at e
    rw [integral_const_mul, integral_radial hH] at e
    have hs0 : s * ρ ≠ 0 := (mul_pos hs.1 hρ).ne'
    have : ρ * -(s * ρ / 2) ≠ 0 :=
      mul_ne_zero hρ.ne' (neg_ne_zero.2 (div_ne_zero hs0 two_ne_zero))
    rw [← mul_assoc] at e
    exact (mul_eq_zero.1 e).resolve_left this
  have hBc : Continuous B := by
    have e : B = fun s => ∫ z in B1, Laplacian.laplacian H (x + (s * ρ) • z) * χ z := by
      funext s
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      rw [χ_zero (one_lt_of_notMem hz).le, mul_zero]
    rw [e]
    refine continuous_parametric_integral_of_continuous ?_ (isCompact_closedBall (0 : E3) 1)
    have h1 : Continuous fun p : ℝ × E3 => x + (p.1 * ρ) • p.2 := by fun_prop
    exact ((continuous_laplacian hH).comp h1).mul (continuous_χ.comp continuous_snd)
  have hlim : Tendsto B (𝓝[>] 0) (𝓝 (B 0)) := hBc.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  have hlim0 : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with s hs
    exact (hB0 s hs).symm
  have h00 := tendsto_nhds_unique hlim hlim0
  simp only [hB, zero_mul, zero_smul, add_zero] at h00
  rw [integral_const_mul] at h00
  exact (mul_eq_zero.1 h00).resolve_right integral_χ_neg.ne

/-- The weighted mean value identity on all balls inside the ball of radius `r`. -/
def MVI (r : ℝ) (u : E3 → ℝ) : Prop :=
  ∀ (x : E3) (ρ : ℝ), 0 < ρ → ‖x‖ + ρ < r → ∫ z, u (x + ρ • z) * w z = u x * Iw

/-- Change of variables for an affine dilation. -/
theorem integral_affine (f : E3 → ℝ) (x : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z, f (x + ρ • z) = (ρ ^ 3)⁻¹ * ∫ t, f t := by
  have h := Measure.integral_comp_smul (volume : Measure E3) (fun y => f (x + y)) ρ
  rw [h, integral_add_left_eq_self, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_nonneg (by positivity)]

/-- A continuous function with the mean value identity is smooth. -/
theorem smooth_of_mvi {r : ℝ} {u : E3 → ℝ} (hu : ContinuousOn u (Metric.ball 0 r))
    (hmv : MVI r u) : ContDiffOn ℝ ∞ u (Metric.ball 0 r) := by
  intro x0 hx0
  rw [mem_ball_zero_iff] at hx0
  refine ContDiffAt.contDiffWithinAt ?_
  set ρ : ℝ := (r - ‖x0‖) / 3 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  set R : ℝ := ‖x0‖ + 2 * ρ with hR
  have hRr : R < r := by rw [hR, hρdef]; linarith
  set H : E3 → ℝ := (Metric.closedBall 0 R).indicator u with hH
  set W : E3 → ℝ := fun y => w (ρ⁻¹ • y) with hW
  have hHi : Integrable H := by
    rw [hH, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (hu.mono (Metric.closedBall_subset_ball hRr)).integrableOn_compact
      (isCompact_closedBall _ _)
  have hWc : HasCompactSupport W := hasCompactSupport_w.comp_smul (inv_ne_zero hρ.ne')
  have hWd : ContDiff ℝ ∞ W := contDiff_w.comp (contDiff_id.const_smul ρ⁻¹)
  have hconv := hWc.contDiff_convolution_right (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) hHi.locallyIntegrable hWd
  set V := H ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W with hV
  have key : ∀ x ∈ Metric.ball x0 ρ, u x = V x * (ρ ^ 3 * Iw)⁻¹ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hxn : ‖x‖ < ‖x0‖ + ρ := by
      have := norm_add_le x0 (x - x0)
      rw [add_sub_cancel] at this
      linarith
    have hxr : ‖x‖ + ρ < r := by
      rw [hρdef] at hxn ⊢
      linarith
    have h1 := integral_affine (fun t => H t * W (x - t)) x hρ
    have h2 : ∀ z : E3, H (x + ρ • z) * W (x - (x + ρ • z)) = u (x + ρ • z) * w z := by
      intro z
      have e : W (x - (x + ρ • z)) = w z := by
        simp only [hW, sub_add_cancel_left, smul_neg, inv_smul_smul₀ hρ.ne', w_neg]
      rw [e]
      by_cases hz : ‖z‖ < 1
      · rw [hH, Set.indicator_of_mem]
        rw [mem_closedBall_zero_iff]
        refine (norm_add_smul_le hρ.le hz.le).trans ?_
        rw [hR]
        linarith
      · rw [w_zero (not_lt.1 hz), mul_zero, mul_zero]
    simp_rw [h2] at h1
    rw [hmv x ρ hρ hxr] at h1
    have h3 : V x = ∫ t, H t * W (x - t) := by
      rw [hV, convolution_def]
      rfl
    rw [h3]
    have hρ3 : ρ ^ 3 ≠ 0 := pow_ne_zero _ hρ.ne'
    have h4 : ∫ t, H t * W (x - t) = ρ ^ 3 * (u x * Iw) := by
      rw [h1, mul_inv_cancel_left₀ hρ3]
    rw [h4]
    field_simp [hρ3, Iw_pos.ne']
  refine ((hconv.mul (contDiff_const (c := (ρ ^ 3 * Iw)⁻¹))).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x0 hρ] with x hx using key x hx

/-- A smooth global function which agrees with `u` near the closed ball of radius `a < r`. -/
theorem exists_cutoff {r a : ℝ} {n : ℕ∞} {u : E3 → ℝ} (ha : 0 ≤ a) (har : a < r)
    (hu : ContDiffOn ℝ n u (Metric.ball 0 r)) :
    ∃ H : E3 → ℝ, ContDiff ℝ n H ∧ ∀ y : E3, ‖y‖ ≤ a → H =ᶠ[𝓝 y] u := by
  let f : ContDiffBump (0 : E3) :=
    ⟨(a + r) / 2, ((a + r) / 2 + r) / 2, by linarith, by linarith⟩
  refine ⟨fun y => f y * u y, ?_, fun y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport f
    · have hyr : y ∈ Metric.ball (0 : E3) r := by
        rw [f.tsupport_eq] at hy
        refine Metric.closedBall_subset_ball ?_ hy
        show ((a + r) / 2 + r) / 2 < r
        linarith
      exact f.contDiff.contDiffAt.mul (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hyr))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  · have hy' : y ∈ Metric.ball (0 : E3) f.rIn := by
      rw [mem_ball_zero_iff]
      show ‖y‖ < (a + r) / 2
      linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz
    rw [f.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]

/-- A harmonic function satisfies the mean value identity. -/
theorem mvi_of_harmonic {r : ℝ} {h : E3 → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 r)) : MVI r h := by
  intro x ρ hρ hxr
  obtain ⟨H, hH, he⟩ := exists_cutoff (n := 2) (by positivity : 0 ≤ ‖x‖ + ρ) hxr
    (by exact_mod_cast hh.contDiffOn)
  have hH2 : ContDiff ℝ 2 H := by exact_mod_cast hH
  have h1 := mv_of_laplacian_zero hH2 x hρ.le fun y hy => by
    have hyn : ‖y‖ ≤ ‖x‖ + ρ := by
      have := norm_add_le x (y - x)
      rw [add_sub_cancel] at this
      linarith
    have hyr : y ∈ Metric.ball (0 : E3) r := by
      rw [mem_ball_zero_iff]; linarith
    rw [(InnerProductSpace.laplacian_congr_nhds (he y hyn)).self_of_nhds]
    exact (hh y hyr).2.self_of_nhds
  have e1 : H x = h x := (he x (by linarith)).self_of_nhds
  have e2 : ∀ z : E3, H (x + ρ • z) * w z = h (x + ρ • z) * w z := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · rw [(he _ (norm_add_smul_le hρ.le hz)).self_of_nhds]
    · rw [w_zero (not_le.1 hz).le, mul_zero, mul_zero]
  simp_rw [e2] at h1
  rw [h1, e1]

/-- A continuous function with the mean value identity is harmonic. -/
theorem harmonic_of_mvi {r : ℝ} {u : E3 → ℝ} (hu : ContinuousOn u (Metric.ball 0 r))
    (hmv : MVI r u) : InnerProductSpace.HarmonicOnNhd u (Metric.ball 0 r) := by
  have hs := smooth_of_mvi hu hmv
  have hΔ : ∀ y ∈ Metric.ball (0 : E3) r, Laplacian.laplacian u y = 0 := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    set ρ : ℝ := (r - ‖y‖) / 2 with hρdef
    have hρ : 0 < ρ := by rw [hρdef]; linarith
    have hyr : ‖y‖ + ρ < r := by rw [hρdef]; linarith
    obtain ⟨H, hH, he⟩ := exists_cutoff (n := 2) (by positivity : 0 ≤ ‖y‖ + ρ) hyr
      (hs.of_le (WithTop.coe_le_coe.2 le_top))
    have hH2 : ContDiff ℝ 2 H := by exact_mod_cast hH
    have eH : H y = u y := (he y (by linarith)).self_of_nhds
    rw [← (InnerProductSpace.laplacian_congr_nhds (he y (by linarith))).self_of_nhds]
    refine laplacian_zero_of_mv hH2 y hρ fun s hs' => ?_
    have hsρ : 0 < s * ρ := mul_pos hs'.1 hρ
    have hsρ' : s * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hs'.2.le
    have e2 : ∀ z : E3, H (y + (s * ρ) • z) * w z = u (y + (s * ρ) • z) * w z := by
      intro z
      by_cases hz : ‖z‖ ≤ 1
      · rw [(he _ ((norm_add_smul_le hsρ.le hz).trans (by linarith))).self_of_nhds]
      · rw [w_zero (not_le.1 hz).le, mul_zero, mul_zero]
    simp_rw [e2]
    rw [eH]
    exact hmv y (s * ρ) hsρ (by linarith)
  intro y hy
  refine ⟨(hs.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top), ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hΔ z hz

end Results.Wall.Harnack
