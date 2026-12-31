import Results.DiluteGas.Defs

/-! The Coulomb kernel as an average of overlaps of balls:
`∫₀^∞ r⁻⁵ |B(x,r) ∩ B(y,r)| dr = c₀ / |x - y|` for one constant `0 < c₀ < ∞`. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Pointwise
open D69N (E3)

noncomputable section

namespace Results.DiluteGas.Stab

/-- The weight `r⁻⁵`. -/
def wt (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r ^ 5)⁻¹

/-- `∫₀^∞ r⁻⁵ |B(x,r) ∩ B(y,r)| dr`. -/
def ker (x y : E3) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), wt r * volume (Metric.ball x r ∩ Metric.ball y r)

/-- A fixed unit vector. -/
def e₀ : E3 := EuclideanSpace.single 0 1

/-- The constant `c₀`. -/
def c₀ : ℝ≥0∞ := ker 0 e₀

/-- The fixed vector has length one. -/
theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

/-- The weight is measurable. -/
theorem measurable_wt : Measurable wt := by
  unfold wt; fun_prop

/-- The kernel is translation invariant. -/
theorem ker_translate (x y : E3) : ker x y = ker 0 (y - x) := by
  unfold ker
  refine lintegral_congr fun r => ?_
  congr 1
  rw [← measure_preimage_add volume x (Metric.ball x r ∩ Metric.ball y r)]
  congr 1
  ext z
  simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
    add_sub_cancel_left]
  rw [show x + z - y = z - (y - x) by abel]

/-- The kernel is rotation invariant. -/
theorem ker_rotate (O : E3 ≃ₗᵢ[ℝ] E3) (w : E3) : ker 0 (O w) = ker 0 w := by
  unfold ker
  refine lintegral_congr fun r => ?_
  congr 1
  rw [← O.measurePreserving.measure_preimage
    (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet.nullMeasurableSet]
  congr 1
  ext z
  simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero, ← map_sub,
    LinearIsometryEquiv.norm_map]

/-- The kernel from the origin depends only on the norm. -/
theorem ker_norm (w : E3) : ker 0 w = ker 0 (‖w‖ • e₀) := by
  have h : ‖w‖ = ‖‖w‖ • e₀‖ := by rw [norm_smul, norm_norm, norm_e₀, mul_one]
  have h2 := Submodule.reflection_sub h
  conv_rhs => rw [← h2]
  rw [ker_rotate]

/-- Overlap of balls under dilation. -/
theorem volume_lens_smul {d : ℝ} (hd : 0 < d) (r : ℝ) :
    volume (Metric.ball (0 : E3) (d * r) ∩ Metric.ball (d • e₀) (d * r))
      = ENNReal.ofReal (d ^ 3) * volume (Metric.ball (0 : E3) r ∩ Metric.ball e₀ r) := by
  have h : Metric.ball (0 : E3) (d * r) ∩ Metric.ball (d • e₀) (d * r)
      = d • (Metric.ball (0 : E3) r ∩ Metric.ball e₀ r) := by
    rw [smul_set_inter₀ hd.ne', _root_.smul_ball hd.ne', _root_.smul_ball hd.ne',
      smul_zero, Real.norm_of_nonneg hd.le]
  rw [h, Measure.addHaar_smul_of_nonneg volume hd.le, finrank_euclideanSpace_fin]

/-- Substitution `r = d s` in an integral over the half-line. -/
theorem lintegral_Ioi_mul {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), f r = ENNReal.ofReal d * ∫⁻ s in Ioi (0 : ℝ), f (d * s) := by
  have h := lintegral_map_equiv (μ := volume) ((Ioi (0 : ℝ)).indicator f)
    (Homeomorph.mulLeft₀ d hd.ne').toMeasurableEquiv
  have hm : Measure.map (Homeomorph.mulLeft₀ d hd.ne').toMeasurableEquiv volume
      = ENNReal.ofReal |d⁻¹| • volume := Real.map_volume_mul_left hd.ne'
  rw [hm, lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_Ioi,
    abs_of_pos (inv_pos.2 hd)] at h
  have e : (fun a => (Ioi (0 : ℝ)).indicator f
      ((Homeomorph.mulLeft₀ d hd.ne').toMeasurableEquiv a))
      = (Ioi (0 : ℝ)).indicator fun s => f (d * s) := by
    funext a
    have hiff : d * a ∈ Ioi (0 : ℝ) ↔ a ∈ Ioi (0 : ℝ) := mul_pos_iff_of_pos_left hd
    change (Ioi (0 : ℝ)).indicator f (d * a) = _
    by_cases ha : a ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem (hiff.2 ha), indicator_of_mem ha]
    · rw [indicator_of_notMem (mt hiff.1 ha), indicator_of_notMem ha]
  rw [e, lintegral_indicator measurableSet_Ioi] at h
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one,
    one_mul]

/-- The kernel is homogeneous of degree `-1`. -/
theorem ker_smul {d : ℝ} (hd : 0 < d) : ker 0 (d • e₀) = (ENNReal.ofReal d)⁻¹ * c₀ := by
  unfold c₀ ker
  have hw : ∀ s ∈ Ioi (0 : ℝ),
      wt (d * s) * volume (Metric.ball (0 : E3) (d * s) ∩ Metric.ball (d • e₀) (d * s))
      = ENNReal.ofReal (d ^ 2)⁻¹ *
        (wt s * volume (Metric.ball (0 : E3) s ∩ Metric.ball e₀ s)) := by
    intro s hs
    have hs' : 0 < s := hs
    rw [volume_lens_smul hd, ← mul_assoc, ← mul_assoc]
    congr 1
    unfold wt
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [lintegral_Ioi_mul hd, setLIntegral_congr_fun measurableSet_Ioi hw,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul hd.le, show d * (d ^ 2)⁻¹ = d⁻¹ by field_simp,
    ENNReal.ofReal_inv_of_pos hd]

/-- The kernel is `c₀` times the Coulomb kernel. -/
theorem ker_eq {x y : E3} (h : x ≠ y) : ker x y = c₀ * (‖x - y‖ₑ)⁻¹ := by
  have hd : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  rw [ker_translate, ker_norm, ker_smul hd, mul_comm, ofReal_norm, ← eNorm_neg,
    neg_sub]

/-- Volume of a ball of `ℝ³`. -/
theorem volume_ball_eq (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `∫_c^∞ A r⁻² dr = A / c`. -/
theorem lintegral_inv_sq {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∫⁻ r in Ioi c, ENNReal.ofReal (A * r ^ (-2 : ℝ)) = ENNReal.ofReal (A / c) := by
  have h2 : (-2 : ℝ) < -1 := by norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt h2 hc).const_mul A), integral_const_mul,
    integral_Ioi_rpow_of_lt h2 hc]
  · congr 1
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have : 0 < r := hc.trans hr
    exact mul_nonneg hA (Real.rpow_nonneg this.le _)

/-- `r⁻⁵ · (A r³) = A r⁻²`. -/
theorem wt_mul_ofReal {A r : ℝ} (hr : 0 < r) :
    wt r * ENNReal.ofReal (A * r ^ 3) = ENNReal.ofReal (A * r ^ (-2 : ℝ)) := by
  unfold wt
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hr.le, Real.rpow_two]
  congr 1
  field_simp

/-- The constant `c₀` is finite. -/
theorem c₀_ne_top : c₀ ≠ ⊤ := by
  have hle : c₀ ≤ ∫⁻ r in Ioi (0 : ℝ),
      (Ioi (1 / 2 : ℝ)).indicator
        (fun r => ENNReal.ofReal (4 * Real.pi / 3 * r ^ (-2 : ℝ))) r := by
    unfold c₀ ker
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    by_cases h : r ∈ Ioi (1 / 2 : ℝ)
    · rw [indicator_of_mem h, ← wt_mul_ofReal hr', ← volume_ball_eq 0 hr'.le]
      gcongr
      exact inter_subset_left
    · have h' : r ≤ 1 / 2 := not_lt.1 h
      have : Metric.ball (0 : E3) r ∩ Metric.ball e₀ r = ∅ := by
        refine Disjoint.inter_eq (Metric.ball_disjoint_ball ?_)
        rw [dist_eq_norm, zero_sub, norm_neg, norm_e₀]
        linarith
      rw [this, measure_empty, mul_zero]
      exact zero_le
  refine ne_top_of_le_ne_top ?_ (hle.trans (setLIntegral_le_lintegral _ _))
  rw [lintegral_indicator measurableSet_Ioi,
    lintegral_inv_sq (by positivity) (by norm_num)]
  exact ENNReal.ofReal_ne_top

/-- The constant `c₀` is positive. -/
theorem c₀_ne_zero : c₀ ≠ 0 := by
  have hle : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (Real.pi / 6 * r ^ (-2 : ℝ)) ≤ c₀ := by
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hr' : 1 < r := hr
    have hr0 : 0 < r := zero_lt_one.trans hr'
    have hsub : Metric.ball ((2 : ℝ)⁻¹ • e₀) (r / 2)
        ⊆ Metric.ball (0 : E3) r ∩ Metric.ball e₀ r := by
      have hn : ‖(2 : ℝ)⁻¹ • e₀‖ = 1 / 2 := by
        rw [norm_smul, norm_e₀]; norm_num
      refine subset_inter (Metric.ball_subset_ball' ?_) (Metric.ball_subset_ball' ?_)
      · rw [dist_zero_right, hn]; linarith
      · have : (2 : ℝ)⁻¹ • e₀ - e₀ = -((2 : ℝ)⁻¹ • e₀) := by module
        rw [dist_eq_norm, this, norm_neg, hn]; linarith
    calc ENNReal.ofReal (Real.pi / 6 * r ^ (-2 : ℝ))
        = wt r * ENNReal.ofReal (Real.pi / 6 * r ^ 3) := (wt_mul_ofReal hr0).symm
      _ = wt r * volume (Metric.ball ((2 : ℝ)⁻¹ • e₀) (r / 2)) := by
        rw [volume_ball_eq _ (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  intro h
  rw [h, lintegral_inv_sq (by positivity) one_pos, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hle
  have := Real.pi_pos
  linarith

end Results.DiluteGas.Stab
