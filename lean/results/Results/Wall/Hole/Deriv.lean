import Results.Wall.Smear

/-! Package A25, part 3: the energy as a function of the added place. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.Wall.Hole

/-- The derivatives of a function which is `1/|x|` far out are bounded. -/
theorem bounded_derivs {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ} (hη : 0 < η)
    (heq : ∀ x : E3, η ≤ ‖x‖ → h x = 1 / ‖x‖) :
    ∃ M : ℝ, (∀ x, ‖h x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ h x‖ ≤ M) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ M := by
  have h2 : ContDiff ℝ 2 h := contDiff_infty.1 hh 2
  have h1' : ContDiff ℝ 1 (fderiv ℝ h) := h2.fderiv_right (by norm_num)
  have hd : Differentiable ℝ h := h2.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (fderiv ℝ h) := h1'.differentiable (by norm_num)
  have c0 : Continuous h := h2.continuous
  have c1 : Continuous (fderiv ℝ h) := h1'.continuous
  have c2 : Continuous (fderiv ℝ (fderiv ℝ h)) := h1'.continuous_fderiv (by norm_num)
  have bd : ∀ f : E3 → ℝ, Continuous f → ∃ M : ℝ, ∀ x, ‖x‖ ≤ 2 * η → f x ≤ M := by
    intro f hf
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) (2 * η)).exists_bound_of_continuousOn
      hf.continuousOn
    exact ⟨M, fun x hx => (le_abs_self _).trans (hM x (mem_closedBall_zero_iff.2 hx))⟩
  obtain ⟨M0, h0⟩ := bd _ c0.norm
  obtain ⟨M1, h1⟩ := bd _ c1.norm
  have c2n : Continuous fun x => ‖fderiv ℝ (fderiv ℝ h) x‖ := by
    exact Continuous.norm (E := E3 →L[ℝ] E3 →L[ℝ] ℝ) c2
  obtain ⟨M2, h3⟩ := bd _ c2n
  set U : Set E3 := {x | η < ‖x‖} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hsc : ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, t • x ∈ U := by
    intro t ht x hx
    have hx' : η < ‖x‖ := hx
    change η < ‖t • x‖
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)]
    exact hx'.trans_le (le_mul_of_one_le_left (norm_nonneg _) ht)
  -- homogeneity
  have e0 : ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, h (t • x) = t⁻¹ * h x := by
    intro t ht x hx
    rw [heq _ (le_of_lt (hsc t ht x hx)), heq x (le_of_lt hx), norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans ht)]
    rw [one_div, one_div, mul_inv]
  have e1 : ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, t • fderiv ℝ h (t • x) = t⁻¹ • fderiv ℝ h x := by
    intro t ht x hx
    have hev : (fun y => h (t • y)) =ᶠ[𝓝 x] fun y => t⁻¹ • h y := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      exact e0 t ht y hy
    have := hev.fderiv_eq (𝕜 := ℝ)
    rwa [fderiv_comp_smul, fderiv_fun_const_smul (hd x)] at this
  have e2 : ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U,
      (t * t) • fderiv ℝ (fderiv ℝ h) (t • x) = t⁻¹ • fderiv ℝ (fderiv ℝ h) x := by
    intro t ht x hx
    have hev : (fun y => t • fderiv ℝ h (t • y)) =ᶠ[𝓝 x] fun y => t⁻¹ • fderiv ℝ h y := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      exact e1 t ht y hy
    have := hev.fderiv_eq (𝕜 := ℝ)
    have hds : DifferentiableAt ℝ (fun y => fderiv ℝ h (t • y)) x :=
      (hd1 (t • x)).comp x (differentiableAt_id.const_smul t)
    rwa [fderiv_fun_const_smul hds, fderiv_comp_smul, fderiv_fun_const_smul (hd1 x),
      smul_smul] at this
  have far : ∀ y : E3, 2 * η < ‖y‖ → ∃ t : ℝ, 1 ≤ t ∧ ∃ x ∈ U, ‖x‖ ≤ 2 * η ∧ y = t • x := by
    intro y hy
    have hy0 : 0 < ‖y‖ := lt_trans (by positivity) hy
    refine ⟨‖y‖ / (2 * η), ?_, (2 * η / ‖y‖) • y, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity), one_mul]; exact hy.le
    · change η < ‖(2 * η / ‖y‖) • y‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
      linarith
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
    · rw [smul_smul]
      have : ‖y‖ / (2 * η) * (2 * η / ‖y‖) = 1 := by field_simp
      rw [this, one_smul]
  have hinv : ∀ t : ℝ, 1 ≤ t → ‖t⁻¹‖ ≤ 1 := fun t ht => by
    rw [norm_inv, Real.norm_of_nonneg (zero_le_one.trans ht)]
    exact inv_le_one_of_one_le₀ ht
  refine ⟨max (max M0 M1) M2, fun y => ?_, fun y => ?_, fun y => ?_⟩
  all_goals rcases le_or_gt ‖y‖ (2 * η) with hy | hy
  · exact (h0 y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
  · obtain ⟨t, ht, x, hx, hxn, rfl⟩ := far y hy
    rw [e0 t ht x hx, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hinv t ht)).trans ?_
    exact (h0 x hxn).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h1 y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
  · obtain ⟨t, ht, x, hx, hxn, rfl⟩ := far y hy
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
    have e : fderiv ℝ h (t • x) = t⁻¹ • t⁻¹ • fderiv ℝ h x := by
      rw [← e1 t ht x hx, inv_smul_smul₀ ht0]
    rw [e, norm_smul, norm_smul]
    refine (mul_le_of_le_one_left (by positivity) (hinv t ht)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (hinv t ht)).trans ?_
    exact (h1 x hxn).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h3 y hy).trans (le_max_right _ _)
  · obtain ⟨t, ht, x, hx, hxn, rfl⟩ := far y hy
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
    have htt : t * t ≠ 0 := mul_ne_zero ht0 ht0
    have e : fderiv ℝ (fderiv ℝ h) (t • x) = (t * t)⁻¹ • t⁻¹ • fderiv ℝ (fderiv ℝ h) x := by
      rw [← e2 t ht x hx, inv_smul_smul₀ htt]
    have htt1 : 1 ≤ t * t := one_le_mul_of_one_le_of_one_le ht ht
    have sm : ∀ (c : ℝ), 1 ≤ c → ∀ T : E3 →L[ℝ] E3 →L[ℝ] ℝ, ‖c⁻¹ • T‖ ≤ ‖T‖ :=
      fun c hc T => (ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) (hinv c hc))
    rw [e]
    refine (sm _ htt1 _).trans ((sm t ht _).trans ?_)
    exact (h3 x hxn).trans (le_max_right _ _)

end Results.Wall.Hole
