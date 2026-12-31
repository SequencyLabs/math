import Results.Wall.TwoCharge.Cut

/-! A Poincare inequality on balls, in the form `∫∫ ‖h x - h y‖² ≤ 32 b² |B| ∫_B |∇h|²`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Convolution RealInnerProductSpace
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoCharge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A linear map on `ℝ³` is bounded by its values on the basis (Hilbert-Schmidt bound). -/
theorem norm_clm_sq_le (L : E3 →L[ℝ] H) (v : E3) :
    ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ a, ‖L (bv a)‖ ^ 2 := by
  have hv : v = ∑ a, v a • bv a := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simpa [bv] using this.symm
  have h1 : ‖L v‖ ≤ ∑ a, |v a| * ‖L (bv a)‖ := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have h2 : ‖v‖ ^ 2 = ∑ a, |v a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs]
  rw [h2]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The mean value bound along a segment, in `L²` form. -/
theorem norm_sub_sq_le {h : E3 → H} (hh : ContDiff ℝ ∞ h) (x y : E3) :
    ‖h x - h y‖ ^ 2 ≤ ‖x - y‖ ^ 2 *
      ∫ θ in Icc (0 : ℝ) 1, ∑ a, ‖pdv a h (y + θ • (x - y))‖ ^ 2 := by
  set d : ℝ → H := fun θ => fderiv ℝ h (y + θ • (x - y)) (x - y) with hd
  have hdc : Continuous d :=
    ((hh.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hline : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => h (y + θ • (x - y))) (d θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => y + θ • (x - y)) (x - y) θ := by
      simpa using ((hasDerivAt_id θ).smul_const (x - y)).const_add y
    exact ((hh.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt θ h1
  have hftc : h x - h y = ∫ θ in (0 : ℝ)..1, d θ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hline θ)
      (hdc.intervalIntegrable _ _)]
    simp
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hftc
  set μ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hμ1 : μ.real univ = 1 := by
    rw [hμ, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  have i1 : Integrable (fun θ => ‖d θ‖) μ := hdc.norm.integrableOn_Icc
  have i2 : Integrable (fun θ => ‖d θ‖ ^ 2) μ := (hdc.norm.pow 2).integrableOn_Icc
  have hJ : (∫ θ, ‖d θ‖ ∂μ) ^ 2 ≤ ∫ θ, ‖d θ‖ ^ 2 ∂μ := by
    set m := ∫ θ, ‖d θ‖ ∂μ with hm
    have h0 : 0 ≤ ∫ θ, (‖d θ‖ - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have e : (fun θ => (‖d θ‖ - m) ^ 2) = fun θ => ‖d θ‖ ^ 2 - 2 * m * ‖d θ‖ + m ^ 2 := by
      funext θ; ring
    have i3 : Integrable (fun θ => ‖d θ‖ ^ 2 - 2 * m * ‖d θ‖) μ := i2.sub (i1.const_mul _)
    rw [e, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, integral_const, hμ1, one_smul, ← hm] at h0
    nlinarith
  have hb : ‖h x - h y‖ ≤ ∫ θ, ‖d θ‖ ∂μ := by
    rw [hftc]
    exact norm_integral_le_integral_norm _
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (hJ.trans ?_)
  rw [← integral_const_mul]
  refine integral_mono i2 ?_ fun θ => norm_clm_sq_le _ _
  have hc : Continuous fun θ : ℝ => ∑ a, ‖pdv a h (y + θ • (x - y))‖ ^ 2 := by
    refine continuous_finsetSum _ fun a _ => ?_
    have h1 : Continuous fun θ : ℝ => y + θ • (x - y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((contDiff_pdv hh a).continuous.comp h1).norm.pow 2
  have hc' : Continuous fun θ : ℝ => ‖x - y‖ ^ 2 * ∑ a, ‖pdv a h (y + θ • (x - y))‖ ^ 2 :=
    continuous_const.mul hc
  exact hc'.integrableOn_Icc

/-- Shrinking the variable towards a point of a ball costs at most a factor `θ⁻³`. -/
theorem setIntegral_shrink {G : E3 → ℝ} (hG : Continuous G) (hG0 : ∀ z, 0 ≤ G z) (p : E3)
    (b : ℝ) {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) {y : E3} (hy : y ∈ closedBall p b) :
    ∫ x in closedBall p b, G ((1 - θ) • y + θ • x) ≤ 8 * ∫ z in closedBall p b, G z := by
  have hθ0 : 0 < θ := by linarith
  set B := closedBall p b with hB
  set c : E3 := (1 - θ) • y with hc
  have hBm : MeasurableSet B := measurableSet_closedBall
  set F : E3 → ℝ := fun z => B.indicator G (c + z) with hF
  have hGi : Integrable (B.indicator G) :=
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator hBm
  have hFi : Integrable F := hGi.comp_add_left c
  have hFs : Integrable (fun x => F (θ • x)) := hFi.comp_smul hθ0.ne'
  have hmem : ∀ x ∈ B, c + θ • x ∈ B := fun x hx =>
    convex_closedBall p b hy hx (by linarith) hθ0.le (by ring)
  have h1 : ∫ x in B, G (c + θ • x) ≤ ∫ x, F (θ • x) := by
    rw [← integral_indicator hBm]
    refine integral_mono ?_ hFs fun x => ?_
    · have hc' : Continuous fun x => G (c + θ • x) :=
        hG.comp (continuous_const.add (continuous_const_smul θ))
      exact (hc'.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).integrable_indicator hBm
    · by_cases hx : x ∈ B
      · simp only [hF]
        rw [indicator_of_mem hx, indicator_of_mem (hmem x hx)]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun z _ => hG0 z) _
  have h2 : ∫ x, F (θ • x) = (θ ^ 3)⁻¹ * ∫ z in B, G z := by
    rw [Measure.integral_comp_smul volume F θ, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity), smul_eq_mul, ← integral_indicator hBm]
    congr 1
    exact integral_add_left_eq_self (B.indicator G) c
  have h3 : (θ ^ 3)⁻¹ ≤ 8 := by
    have h4 : (1 / 2 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) hθ 3
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [show (1 / 2 : ℝ) ^ 3 = 8⁻¹ by norm_num]
  refine h1.trans (h2.le.trans ?_)
  exact mul_le_mul_of_nonneg_right h3 (integral_nonneg fun z => hG0 z)

/-- The average of `G` over segments of a ball. -/
theorem segment_le {G : E3 → ℝ} (hG : Continuous G) (hG0 : ∀ z, 0 ≤ G z) (p : E3) (b : ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫ z, G (z.2 + θ • (z.1 - z.2))
        ∂((volume.restrict (closedBall p b)).prod (volume.restrict (closedBall p b)))
      ≤ 8 * volume.real (closedBall p b) * ∫ z in closedBall p b, G z := by
  set B := closedBall p b with hB
  set μ := volume.restrict B with hμ
  have hBm : MeasurableSet B := measurableSet_closedBall
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hμu : μ.real univ = volume.real B := measureReal_restrict_apply_univ _
  set I := ∫ z in B, G z with hI
  have hint : Integrable (fun z : E3 × E3 => G (z.2 + θ • (z.1 - z.2))) (μ.prod μ) := by
    rw [hμ, Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)) (Continuous.continuousOn ?_)
    exact hG.comp (continuous_snd.add ((continuous_fst.sub continuous_snd).const_smul θ))
  have key : ∀ θ' : ℝ, 1 / 2 ≤ θ' → θ' ≤ 1 → ∀ y ∈ B,
      ∫ x, G ((1 - θ') • y + θ' • x) ∂μ ≤ 8 * I :=
    fun θ' h h' y hy => setIntegral_shrink hG hG0 p b h h' hy
  have hae : ∀ᵐ y ∂μ, y ∈ B := ae_restrict_mem hBm
  rcases le_total (1 / 2 : ℝ) θ with h | h
  · rw [integral_prod_symm _ hint]
    refine (integral_mono_ae hint.integral_prod_right (integrable_const (8 * I)) ?_).trans
      (le_of_eq ?_)
    · filter_upwards [hae] with y hy
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) (key θ h hθ1 y hy)
      dsimp only
      exact congrArg G (by module)
    · rw [integral_const, hμu, smul_eq_mul]; ring
  · rw [integral_prod _ hint]
    refine (integral_mono_ae hint.integral_prod_left (integrable_const (8 * I)) ?_).trans
      (le_of_eq ?_)
    · filter_upwards [hae] with x hx
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_)))
        (key (1 - θ) (by linarith) (by linarith) x hx)
      dsimp only
      exact congrArg G (by module)
    · rw [integral_const, hμu, smul_eq_mul]; ring

/-- The Poincare inequality on a ball. -/
theorem poincare {h : E3 → H} (hh : ContDiff ℝ ∞ h) (p : E3) {b : ℝ} (hb : 0 ≤ b) :
    ∫ z, ‖h z.1 - h z.2‖ ^ 2
        ∂((volume.restrict (closedBall p b)).prod (volume.restrict (closedBall p b)))
      ≤ 32 * b ^ 2 * volume.real (closedBall p b)
        * ∫ z in closedBall p b, ∑ a, ‖pdv a h z‖ ^ 2 := by
  set B := closedBall p b with hB
  set μ := volume.restrict B with hμ
  set ν := volume.restrict (Icc (0 : ℝ) 1) with hν
  set G : E3 → ℝ := fun z => ∑ a, ‖pdv a h z‖ ^ 2 with hGdef
  have hG : Continuous G :=
    continuous_finsetSum _ fun a _ => (contDiff_pdv hh a).continuous.norm.pow 2
  have hG0 : ∀ z, 0 ≤ G z := fun z => Finset.sum_nonneg fun _ _ => by positivity
  have hBm : MeasurableSet B := measurableSet_closedBall
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hμμ : μ.prod μ = (volume.prod volume).restrict (B ×ˢ B) := Measure.prod_restrict _ _
  have hBc : IsCompact (B ×ˢ B) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  set F : (E3 × E3) → ℝ → ℝ := fun z θ => G (z.2 + θ • (z.1 - z.2)) with hF
  have hFc : Continuous (Function.uncurry F) :=
    hG.comp ((continuous_snd.comp continuous_fst).add (continuous_snd.smul
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))))
  have hFi : Integrable (Function.uncurry F) ((μ.prod μ).prod ν) := by
    rw [hμμ, hν, Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (hBc.prod isCompact_Icc) hFc.continuousOn
  have i1 : Integrable (fun z : E3 × E3 => ‖h z.1 - h z.2‖ ^ 2) (μ.prod μ) := by
    rw [hμμ]
    exact ContinuousOn.integrableOn_compact hBc (((hh.continuous.comp continuous_fst).sub
      (hh.continuous.comp continuous_snd)).norm.pow 2).continuousOn
  have i2 : Integrable (fun z => (2 * b) ^ 2 * ∫ θ, F z θ ∂ν) (μ.prod μ) :=
    hFi.integral_prod_left.const_mul _
  have h1 : ∫ z, ‖h z.1 - h z.2‖ ^ 2 ∂(μ.prod μ)
      ≤ ∫ z, (2 * b) ^ 2 * ∫ θ, F z θ ∂ν ∂(μ.prod μ) := by
    refine integral_mono_ae i1 i2 ?_
    have hae : ∀ᵐ z ∂(μ.prod μ), z ∈ B ×ˢ B := by
      rw [hμμ]; exact ae_restrict_mem (hBm.prod hBm)
    filter_upwards [hae] with z hz
    refine (norm_sub_sq_le hh z.1 z.2).trans ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (integral_nonneg fun θ => hG0 _)
    have h3 := mem_closedBall.1 hz.1
    have h4 := mem_closedBall'.1 hz.2
    rw [← dist_eq_norm]
    exact (dist_triangle _ p _).trans (by linarith)
  have h2 : ∫ z, ∫ θ, F z θ ∂ν ∂(μ.prod μ) ≤ 8 * volume.real B * ∫ z in B, G z := by
    rw [integral_integral_swap hFi]
    have hν1 : ν.real univ = 1 := by
      rw [hν, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
    have : IsFiniteMeasure ν := ⟨by
      rw [hν, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    refine (integral_mono_ae hFi.integral_prod_right
      (integrable_const (8 * volume.real B * ∫ z in B, G z)) ?_).trans (le_of_eq ?_)
    · have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [hae] with θ hθ
      exact segment_le hG hG0 p b hθ.1 hθ.2
    · rw [integral_const, hν1, one_smul]
  rw [integral_const_mul] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  ring

end Results.Wall.TwoCharge
