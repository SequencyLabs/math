import Results.Wall.Harnack.MeanValue

/-! Derivative estimates for functions with the mean value property. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff Nat
open D69N (E3)

noncomputable section

namespace Results.Wall.Harnack

/-- Smooth functions with the mean value identity on the ball of radius `r`. -/
def MV (r : ℝ) (u : E3 → ℝ) : Prop := ContDiffOn ℝ ∞ u (Metric.ball 0 r) ∧ MVI r u

/-- A harmonic function is smooth and has the mean value identity. -/
theorem mv_of_harmonic {r : ℝ} {h : E3 → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 r)) : MV r h :=
  ⟨smooth_of_mvi (fun x hx => (hh x hx).1.continuousAt.continuousWithinAt)
    (mvi_of_harmonic hh), mvi_of_harmonic hh⟩

/-- The directional derivative. -/
def Dd (e : E3) (u : E3 → ℝ) : E3 → ℝ := fun x => fderiv ℝ u x e

/-- The directional derivative of a function with the mean value property has it too. -/
theorem mv_Dd {r : ℝ} {u : E3 → ℝ} (hu : MV r u) (e : E3) : MV r (Dd e u) := by
  constructor
  · exact (hu.1.fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply contDiffOn_const
  intro x ρ hρ hxr
  set a : ℝ := (‖x‖ + ρ + r) / 2 with ha
  have har : a < r := by rw [ha]; linarith
  have h0a : 0 ≤ a := by
    have := norm_nonneg x
    rw [ha]; linarith
  obtain ⟨H, hH, he⟩ := exists_cutoff (n := ⊤) h0a har hu.1
  have hH1 : ContDiff ℝ 1 H := hH.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • e) e t := fun t => by
    have := ((hasDerivAt_id t).smul_const e).const_add x
    simpa using this
  have h1 := hasDerivAt_avg (H := H) hH1 (fun t => x + t • e) (fun _ => e) hc continuous_const
    (fun _ => ρ) (fun _ => 0) (fun t => hasDerivAt_const t ρ) continuous_const 0
  have h2 : HasDerivAt (fun t : ℝ => H (x + t • e) * Iw) (fderiv ℝ H x e * Iw) 0 := by
    have h3 := ((hH1.differentiable one_ne_zero) (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hc 0)
    simp only [zero_smul, add_zero] at h3
    exact h3.mul_const _
  have h4 : (fun t : ℝ => ∫ z, H (x + t • e + ρ • z) * w z)
      =ᶠ[𝓝 0] fun t : ℝ => H (x + t • e) * Iw := by
    have hlim : Tendsto (fun t : ℝ => ‖x + t • e‖) (𝓝 0) (𝓝 ‖x‖) := by
      have : Continuous fun t : ℝ => ‖x + t • e‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hlim.eventually_lt_const (show ‖x‖ < a - ρ by rw [ha]; linarith)] with t ht
    have e2 : ∀ z : E3, H (x + t • e + ρ • z) * w z = u (x + t • e + ρ • z) * w z := by
      intro z
      by_cases hz : ‖z‖ ≤ 1
      · rw [(he _ ((norm_add_smul_le hρ.le hz).trans (by linarith))).self_of_nhds]
      · rw [w_zero (not_le.1 hz).le, mul_zero, mul_zero]
    simp_rw [e2]
    rw [hu.2 _ ρ hρ (by linarith), (he _ (by linarith : ‖x + t • e‖ ≤ a)).self_of_nhds]
  have h5 := h1.unique (h2.congr_of_eventuallyEq h4)
  simp only [zero_smul, add_zero] at h5
  have e3 : ∀ z : E3, fderiv ℝ H (x + ρ • z) e * w z = Dd e u (x + ρ • z) * w z := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · have := (he _ ((norm_add_smul_le hρ.le hz).trans (by linarith : ‖x‖ + ρ ≤ a))).fderiv_eq
        (𝕜 := ℝ)
      simp only [Dd, this]
    · rw [w_zero (not_le.1 hz).le, mul_zero, mul_zero]
  simp_rw [e3] at h5
  have h6 : ‖x‖ ≤ a := by rw [ha]; linarith
  rw [h5, (he x h6).fderiv_eq]
  rfl

/-- The derivative of a function with the mean value property, through the weight. -/
theorem rep_deriv {r : ℝ} {u : E3 → ℝ} (hu : MV r u) (e x : E3) {ρ : ℝ} (hρ : 0 < ρ)
    (hxr : ‖x‖ + ρ < r) :
    ρ * (Dd e u x * Iw) = -∫ z, u (x + ρ • z) * fderiv ℝ w z e := by
  set a : ℝ := ‖x‖ + ρ with ha
  obtain ⟨H, hH, he⟩ := exists_cutoff (n := ⊤) (by positivity : 0 ≤ a) hxr hu.1
  have hH1 : ContDiff ℝ 1 H := hH.of_le (WithTop.coe_le_coe.2 le_top)
  have hwd : ContDiff ℝ 1 w := contDiff_w
  have hg : ∀ z : E3, HasFDerivAt (fun z : E3 => x + ρ • z) (ρ • ContinuousLinearMap.id ℝ E3) z :=
    fun z => ((hasFDerivAt_id z).const_smul ρ).const_add x
  have hfd : ∀ z, HasFDerivAt (fun z => H (x + ρ • z))
      ((fderiv ℝ H (x + ρ • z)).comp (ρ • ContinuousLinearMap.id ℝ E3)) z := fun z => by
    have h1 := ((hH1.differentiable one_ne_zero) (x + ρ • z)).hasFDerivAt
    exact h1.comp (f := fun z : E3 => x + ρ • z) z (hg z)
  have haff : Continuous fun z : E3 => x + ρ • z := by fun_prop
  have hfc : Continuous fun z => H (x + ρ • z) := hH1.continuous.comp haff
  have hdf : ∀ z, fderiv ℝ (fun z => H (x + ρ • z)) z e = ρ * fderiv ℝ H (x + ρ • z) e := by
    intro z
    rw [(hfd z).fderiv]
    simp
  have hdfc : Continuous fun z => fderiv ℝ (fun z => H (x + ρ • z)) z e := by
    simp only [hdf]
    exact continuous_const.mul
      (((hH1.continuous_fderiv one_ne_zero).comp haff).clm_apply continuous_const)
  have hwc : Continuous fun z => fderiv ℝ w z e :=
    (hwd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hws : HasCompactSupport fun z => fderiv ℝ w z e :=
    hasCompactSupport_w.fderiv_apply ℝ e
  have ibp : ∫ z, H (x + ρ • z) * fderiv ℝ w z e
      = -∫ z, fderiv ℝ (fun z => H (x + ρ • z)) z e * w z := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun z _ => (hfd z).differentiableAt) (fun z _ => (hwd.differentiable one_ne_zero) z)
    · exact (hdfc.mul continuous_w).integrable_of_hasCompactSupport hasCompactSupport_w.mul_left
    · exact (hfc.mul hwc).integrable_of_hasCompactSupport hws.mul_left
    · exact (hfc.mul continuous_w).integrable_of_hasCompactSupport hasCompactSupport_w.mul_left
  have e1 : ∀ z : E3, u (x + ρ • z) * fderiv ℝ w z e = H (x + ρ • z) * fderiv ℝ w z e := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · rw [(he _ (norm_add_smul_le hρ.le hz)).self_of_nhds]
    · have hz' : w =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show z ∈ {y : E3 | (1 : ℝ) < ‖y‖} from not_le.1 hz)] with y hy
        exact w_zero (le_of_lt hy)
      rw [hz'.fderiv_eq]
      simp
  have e2 : ∀ z : E3, fderiv ℝ (fun z => H (x + ρ • z)) z e * w z
      = ρ * (Dd e u (x + ρ • z) * w z) := by
    intro z
    rw [hdf, mul_assoc]
    by_cases hz : ‖z‖ ≤ 1
    · rw [(he _ (norm_add_smul_le hρ.le hz)).fderiv_eq]
      rfl
    · rw [w_zero (not_le.1 hz).le, mul_zero, mul_zero, mul_zero, mul_zero]
  simp_rw [e1]
  rw [ibp, neg_neg]
  simp_rw [e2]
  rw [integral_const_mul, (mv_Dd hu e).2 x ρ hρ hxr]

/-- The volume of the unit ball. -/
def Vb : ℝ := volume.real B1

/-- A bound for the derivative of the weight. -/
theorem exists_Mw : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E3, ‖fderiv ℝ w z‖ ≤ M := by
  have hc : Continuous (fderiv ℝ w) := (contDiff_w (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hasCompactSupport_w.fderiv ℝ).exists_bound_of_continuous hc
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The bound for the derivative of the weight. -/
def Mw : ℝ := exists_Mw.choose

/-- The bound is nonnegative. -/
theorem Mw_nonneg : 0 ≤ Mw := exists_Mw.choose_spec.1

/-- The bound bounds. -/
theorem norm_fderiv_w_le (z : E3) : ‖fderiv ℝ w z‖ ≤ Mw := exists_Mw.choose_spec.2 z

/-- A function with the mean value property is integrable on small balls. -/
theorem integrableOn_shift {r : ℝ} {u : E3 → ℝ} (hu : MV r u) (x : E3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hxr : ‖x‖ + ρ < r) : IntegrableOn (fun z => u (x + ρ • z)) B1 := by
  refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
  refine hu.1.continuousOn.comp (by fun_prop : Continuous fun z : E3 => x + ρ • z).continuousOn ?_
  intro z hz
  rw [mem_ball_zero_iff]
  exact (norm_add_smul_le hρ (mem_B1.1 hz)).trans_lt hxr

/-- The derivative is controlled by the integral of the function on a ball. -/
theorem grad_le {r : ℝ} {u : E3 → ℝ} (hu : MV r u) (e x : E3) {ρ : ℝ} (hρ : 0 < ρ)
    (hxr : ‖x‖ + ρ < r) :
    |Dd e u x| * Iw * ρ ≤ Mw * ‖e‖ * ∫ z in B1, |u (x + ρ • z)| := by
  have h := rep_deriv hu e x hρ hxr
  have h1 : |Dd e u x| * Iw * ρ = |ρ * (Dd e u x * Iw)| := by
    rw [abs_mul, abs_mul, abs_of_pos hρ, abs_of_pos Iw_pos]
    ring
  rw [h1, h, abs_neg, ← integral_const_mul, ← integral_indicator
    Metric.isClosed_closedBall.measurableSet, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun z => ?_)
  · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (integrableOn_shift hu x hρ.le hxr).abs.const_mul _
  by_cases hz : z ∈ B1
  · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_w_le z) e) (abs_nonneg _)
  · have hz' : w =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show z ∈ {y : E3 | (1 : ℝ) < ‖y‖} from one_lt_of_notMem hz)] with y hy
          using w_zero (le_of_lt hy)
    rw [Set.indicator_of_notMem hz, hz'.fderiv_eq]
    simp

/-- The Harnack constant. -/
def Pc : ℝ := 343 / k (25 / 49)

/-- The Harnack constant is positive. -/
theorem Pc_pos : 0 < Pc := div_pos (by norm_num) (k_pos (by norm_num))

/-- Comparison of the integral on a small ball with the value at the centre. -/
theorem comparison {r : ℝ} {h : E3 → ℝ} (hr : 0 < r) (hh : MV r h)
    (hpos : ∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ h τ) {x : E3} (hx : ‖x‖ ≤ r / 2) :
    ∫ z in B1, h (x + (r / 8) • z) ≤ Pc * Iw * h 0 := by
  set ρ : ℝ := r / 8 with hρ
  set R : ℝ := 7 * r / 8 with hR
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hR0 : 0 < R := by rw [hR]; linarith
  have h7 : ρ / R = 1 / 7 := by
    rw [hρ, hR]
    field_simp
  have hm : 0 < k (25 / 49) := k_pos (by norm_num)
  have h1 := hh.2 0 R hR0 (by rw [hR, norm_zero]; linarith)
  simp only [zero_add] at h1
  set f : E3 → ℝ := fun z => h (R • z) * w z with hf
  have h2 : ∫ z, f (R⁻¹ • x + (1 / 7 : ℝ) • z) = 343 * ∫ t, f t := by
    rw [integral_affine f _ (by norm_num : (0 : ℝ) < 1 / 7)]
    norm_num
  have e1 : ∀ z : E3, R • (R⁻¹ • x + (1 / 7 : ℝ) • z) = x + ρ • z := by
    intro z
    rw [smul_add, smul_inv_smul₀ hR0.ne', smul_smul]
    congr 2
    rw [← h7]
    field_simp
  have hfi : Integrable f := by
    have e : f = (B1).indicator f := by
      funext z
      by_cases hz : z ∈ B1
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        simp [hf, w_zero (one_lt_of_notMem hz).le]
    rw [e, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    have h3 := integrableOn_shift hh 0 hR0.le (by rw [norm_zero, hR]; linarith)
    simp only [zero_add] at h3
    refine h3.mul_bdd (c := 1) continuous_w.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (w_nonneg z)]
    exact w_le_one z
  have hfi' : Integrable fun z => f (R⁻¹ • x + (1 / 7 : ℝ) • z) :=
    (hfi.comp_add_left (R⁻¹ • x)).comp_smul (by norm_num : (1 / 7 : ℝ) ≠ 0)
  have hfnn : ∀ t, 0 ≤ f t := by
    intro t
    by_cases ht : ‖t‖ < 1
    · refine mul_nonneg (hpos _ ?_) (w_nonneg t)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR0.le]
      have := mul_le_mul_of_nonneg_left ht.le hR0.le
      rw [hR] at this ⊢
      linarith
    · simp [hf, w_zero (not_lt.1 ht)]
  have h4 : ∫ z in B1, k (25 / 49) * h (x + ρ • z) ≤ ∫ z, f (R⁻¹ • x + (1 / 7 : ℝ) • z) := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine integral_mono ?_ hfi' fun z => ?_
    · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact (integrableOn_shift hh x hρ0.le (by rw [hρ]; linarith)).const_mul _
    by_cases hz : z ∈ B1
    · rw [Set.indicator_of_mem hz]
      have hzn := mem_B1.1 hz
      have hxz : ‖x + ρ • z‖ ≤ r / 2 + ρ :=
        (norm_add_smul_le hρ0.le hzn).trans (by linarith)
      have h0 : 0 ≤ h (x + ρ • z) := by
        refine hpos _ ?_
        rw [mem_ball_zero_iff]
        refine hxz.trans_lt ?_
        rw [hρ]; linarith
      have hn : ‖R⁻¹ • x + (1 / 7 : ℝ) • z‖ ≤ 5 / 7 := by
        have e : R⁻¹ • x + (1 / 7 : ℝ) • z = R⁻¹ • (x + ρ • z) := by
          rw [← e1 z, inv_smul_smul₀ hR0.ne']
        rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), inv_mul_le_iff₀ hR0]
        refine hxz.trans (le_of_eq ?_)
        rw [hR, hρ]
        ring
      have hwz : k (25 / 49) ≤ w (R⁻¹ • x + (1 / 7 : ℝ) • z) := by
        refine k_anti ?_
        have := pow_le_pow_left₀ (norm_nonneg _) hn 2
        refine this.trans (le_of_eq ?_)
        norm_num
      simp only [hf, e1]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hwz h0
    · rw [Set.indicator_of_notMem hz]
      exact hfnn _
  rw [integral_const_mul, h2, h1] at h4
  rw [Pc, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-- Harnack inequality on the half ball. -/
theorem harnack_pt {r : ℝ} {h : E3 → ℝ} (hr : 0 < r) (hh : MV r h)
    (hpos : ∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ h τ) {x : E3} (hx : ‖x‖ ≤ r / 2) :
    h x ≤ Pc * h 0 := by
  have hρ0 : 0 < r / 8 := by linarith
  have hxr : ‖x‖ + r / 8 < r := by linarith
  have h1 := hh.2 x (r / 8) hρ0 hxr
  have h2 : ∫ z, h (x + (r / 8) • z) * w z ≤ ∫ z in B1, h (x + (r / 8) • z) := by
    have e : ∫ z, h (x + (r / 8) • z) * w z = ∫ z in B1, h (x + (r / 8) • z) * w z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      rw [w_zero (one_lt_of_notMem hz).le, mul_zero]
    rw [e]
    have hi := integrableOn_shift hh x hρ0.le hxr
    refine setIntegral_mono_on ?_ hi Metric.isClosed_closedBall.measurableSet fun z hz => ?_
    · refine hi.mul_bdd (c := 1) continuous_w.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (w_nonneg z)]
      exact w_le_one z
    refine mul_le_of_le_one_right (hpos _ ?_) (w_le_one z)
    rw [mem_ball_zero_iff]
    exact (norm_add_smul_le hρ0.le (mem_B1.1 hz)).trans_lt hxr
  have h3 := h2.trans (comparison hr hh hpos hx)
  rw [h1] at h3
  have : h x * Iw ≤ (Pc * h 0) * Iw := by linarith
  exact le_of_mul_le_mul_right this Iw_pos

/-- The growth constant of the derivatives. -/
def Lc : ℝ := Mw * Vb / Iw

/-- The growth constant is nonnegative. -/
theorem Lc_nonneg : 0 ≤ Lc :=
  div_nonneg (mul_nonneg Mw_nonneg measureReal_nonneg) Iw_pos.le

/-- All iterated directional derivatives keep the mean value property. -/
theorem mv_iter {r : ℝ} {u : E3 → ℝ} (hu : MV r u) (e : E3) (m : ℕ) : MV r ((Dd e)^[m] u) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact mv_Dd ih e

/-- Bound for the derivatives of order `m` on the quarter ball. -/
theorem iter_bound {r : ℝ} {h : E3 → ℝ} (hr : 0 < r) (hh : MV r h)
    (hpos : ∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ h τ) {e : E3} (he : ‖e‖ = 1) (m : ℕ) {x : E3}
    (hx : ‖x‖ ≤ r / 4) :
    |((Dd e)^[m] h) x| ≤ (4 * Lc * m / r) ^ m * (Pc * h 0) := by
  have h00 : 0 ≤ h 0 := hpos 0 (Metric.mem_ball_self hr)
  have hP : 0 ≤ Pc * h 0 := mul_nonneg Pc_pos.le h00
  have hhalf : ∀ y : E3, ‖y‖ ≤ r / 2 → |h y| ≤ Pc * h 0 := by
    intro y hy
    have hyr : y ∈ Metric.ball (0 : E3) r := by rw [mem_ball_zero_iff]; linarith
    rw [abs_of_nonneg (hpos y hyr)]
    exact harnack_pt hr hh hpos hy
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact hhalf x (by linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set δ : ℝ := r / (4 * m) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hmδ : (m : ℝ) * δ = r / 4 := by
    rw [hδ]
    field_simp
  have key : ∀ j : ℕ, j ≤ m → ∀ y : E3, ‖y‖ ≤ r / 2 - j * δ →
      |((Dd e)^[j] h) y| ≤ (Lc / δ) ^ j * (Pc * h 0) := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact hhalf y (by simpa using hy)
    | succ j ih =>
      intro hj y hy
      push_cast at hy
      set S : ℝ := (Lc / δ) ^ j * (Pc * h 0) with hS
      have hjδ : 0 ≤ (j : ℝ) * δ := by positivity
      have hyr : ‖y‖ + δ < r := by nlinarith
      rw [Function.iterate_succ_apply']
      have h1 := grad_le (mv_iter hh e j) e y hδ0 hyr
      have h2 : ∫ z in B1, |((Dd e)^[j] h) (y + δ • z)| ≤ S * Vb := by
        have hi := (integrableOn_shift (mv_iter hh e j) y hδ0.le hyr).abs
        have h3 : ∫ z in B1, |((Dd e)^[j] h) (y + δ • z)| ≤ ∫ _z in B1, S := by
          refine setIntegral_mono_on hi
            (integrableOn_const (isCompact_closedBall (0 : E3) 1).measure_lt_top.ne)
            Metric.isClosed_closedBall.measurableSet fun z hz => ?_
          refine ih (Nat.le_of_succ_le hj) _ ?_
          refine (norm_add_smul_le hδ0.le (mem_B1.1 hz)).trans ?_
          linarith
        rw [setIntegral_const, smul_eq_mul] at h3
        rw [mul_comm]
        exact h3
      have h3 : |Dd e ((Dd e)^[j] h) y| * Iw * δ ≤ Mw * (S * Vb) := by
        rw [he, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 Mw_nonneg)
      have e1 : (Lc / δ) ^ (j + 1) * (Pc * h 0) = Mw * (S * Vb) / (Iw * δ) := by
        rw [hS, pow_succ, Lc]
        field_simp
      rw [e1, le_div_iff₀ (mul_pos Iw_pos hδ0), ← mul_assoc]
      exact h3
  have h1 := key m le_rfl x (by rw [hmδ]; linarith)
  have e1 : Lc / δ = 4 * Lc * m / r := by
    rw [hδ]
    field_simp
  rwa [e1] at h1

/-- The radius constant of the Taylor series. -/
def Ac : ℝ := 4 * Lc * Real.exp 1 + 4

/-- The radius constant is at least `4`. -/
theorem four_le_Ac : 4 ≤ Ac := by
  have : 0 ≤ 4 * Lc * Real.exp 1 :=
    mul_nonneg (mul_nonneg (by norm_num) Lc_nonneg) (Real.exp_pos 1).le
  unfold Ac
  linarith

/-- Factorial bound for the derivatives of order `m` on the quarter ball. -/
theorem iter_bound_factorial {r : ℝ} {h : E3 → ℝ} (hr : 0 < r) (hh : MV r h)
    (hpos : ∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ h τ) {e : E3} (he : ‖e‖ = 1) (m : ℕ) {x : E3}
    (hx : ‖x‖ ≤ r / 4) :
    |((Dd e)^[m] h) x| / m ! ≤ (Ac / r) ^ m * (Pc * h 0) := by
  have hP : 0 ≤ Pc * h 0 := mul_nonneg Pc_pos.le (hpos 0 (Metric.mem_ball_self hr))
  have hfac : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hfac]
  refine (iter_bound hr hh hpos he m hx).trans ?_
  have h1 : (m : ℝ) ^ m ≤ Real.exp 1 ^ m * m ! := by
    have h2 := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
    rw [div_le_iff₀ hfac] at h2
    rwa [← Real.exp_natCast_mul, mul_one]
  have h3 : (4 * Lc * m / r) ^ m ≤ (Ac / r) ^ m * m ! := by
    have e1 : (4 * Lc * m / r) ^ m = (4 * Lc / r) ^ m * (m : ℝ) ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    have hL : 0 ≤ 4 * Lc / r := div_nonneg (mul_nonneg (by norm_num) Lc_nonneg) hr.le
    rw [e1]
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hL m)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ m) hfac.le
    · exact mul_nonneg hL (Real.exp_pos 1).le
    · rw [div_mul_eq_mul_div]
      gcongr
      unfold Ac
      linarith
  calc (4 * Lc * m / r) ^ m * (Pc * h 0) ≤ (Ac / r) ^ m * m ! * (Pc * h 0) :=
        mul_le_mul_of_nonneg_right h3 hP
    _ = (Ac / r) ^ m * (Pc * h 0) * m ! := by ring

end Results.Wall.Harnack
