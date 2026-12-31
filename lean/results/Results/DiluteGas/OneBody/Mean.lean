import Results.DiluteGas.Defs

/-! Ball means of the Coulomb kernel with values in `[0,∞]` (helpers of package C2). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3)

noncomputable section

namespace Results.DiluteGas.OneBody

/-- Potential of a measure, with values in `[0,∞]`. -/
def pot (ν : Measure E3) (y : E3) : ℝ≥0∞ := ∫⁻ z, ‖y - z‖ₑ⁻¹ ∂ν

/-- Volume of a ball of radius `r`. -/
def bvol (r : ℝ) : ℝ := 4 * Real.pi / 3 * r ^ 3

/-- Mean of `1/|u|` over the ball of radius `r` about `v`. -/
def kmean (r : ℝ) (v : E3) : ℝ :=
  if ‖v‖ < r then 3 / (2 * r) - ‖v‖ ^ 2 / (2 * r ^ 3) else 1 / ‖v‖

/-- The kernel minus its ball mean. -/
def defect (r : ℝ) (v : E3) : ℝ≥0∞ := ‖v‖ₑ⁻¹ - ENNReal.ofReal (kmean r v)

/-- The volume of a ball is positive. -/
theorem bvol_pos {r : ℝ} (hr : 0 < r) : 0 < bvol r := by
  have := Real.pi_pos
  unfold bvol; positivity

/-- Volume of a ball. -/
theorem volume_ball_eq (y : E3) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball y r) = ENNReal.ofReal (bvol r) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; unfold bvol; ring

/-- The kernel is measurable in both variables. -/
theorem measurable_ker : Measurable fun p : E3 × E3 => ‖p.1 - p.2‖ₑ⁻¹ :=
  (measurable_fst.sub measurable_snd).eNorm.inv

/-- `kmean` is nonnegative. -/
theorem kmean_nonneg {r : ℝ} (hr : 0 < r) (v : E3) : 0 ≤ kmean r v := by
  unfold kmean
  split_ifs with h
  · have h2 : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    have : ‖v‖ ^ 2 / (2 * r ^ 3) ≤ r ^ 2 / (2 * r ^ 3) := by gcongr
    have e : r ^ 2 / (2 * r ^ 3) = 1 / (2 * r) := by field_simp
    have : 1 / (2 * r) ≤ 3 / (2 * r) := by gcongr; norm_num
    linarith
  · positivity

/-- `kmean` is at most its value at the centre. -/
theorem kmean_le {r : ℝ} (hr : 0 < r) (v : E3) : kmean r v ≤ 3 / (2 * r) := by
  unfold kmean
  split_ifs with h
  · have : 0 ≤ ‖v‖ ^ 2 / (2 * r ^ 3) := by positivity
    linarith
  · calc 1 / ‖v‖ ≤ 1 / r := one_div_le_one_div_of_le hr (not_lt.1 h)
      _ ≤ 3 / (2 * r) := by
        rw [div_le_div_iff₀ hr (by positivity)]; linarith

/-- The ball mean of the kernel is `kmean`, also when the charge is at the centre. -/
theorem lintegral_ker_ball (y z : E3) {r : ℝ} (hr : 0 < r) :
    ∫⁻ u in Metric.ball y r, ‖u - z‖ₑ⁻¹ = ENNReal.ofReal (bvol r * kmean r (y - z)) := by
  set x := z - y with hx
  have h1 : ∫⁻ u in Metric.ball y r, ‖u - z‖ₑ⁻¹ = ∫⁻ v in Metric.ball (0 : E3) r, ‖x - v‖ₑ⁻¹ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self _ y]
    refine lintegral_congr fun v => ?_
    have e : ‖y + v - z‖ₑ = ‖x - v‖ₑ := by
      rw [← eNorm_neg (x - v)]; congr 1; rw [hx]; abel
    simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, e]
  have h2 : ∀ᵐ v ∂volume.restrict (Metric.ball (0 : E3) r),
      ‖x - v‖ₑ⁻¹ = ENNReal.ofReal (1 / ‖x - v‖) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [volume.ae_ne x] with v hv
    have : 0 < ‖x - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hv))
    rw [one_div, ENNReal.ofReal_inv_of_pos this, ofReal_norm]
  rw [h1, lintegral_congr_ae h2, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_inv_dist r x) (.of_forall fun v => by positivity)]
  congr 1
  have hn : ‖y - z‖ = ‖x‖ := by rw [hx, norm_sub_rev]
  unfold kmean bvol
  rw [hn]
  split_ifs with h
  · rw [integral_inv_dist hr h.le]
    field_simp
    ring
  · have hxr : r ≤ ‖x‖ := not_lt.1 h
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_le hxr)
    have e : ∫ v in Metric.ball (0 : E3) r, 1 / ‖x - v‖ = ∫ v, D69N.K8.ballFun r x v := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun v => ?_)
      simp [D69N.K8.ballFun, Set.indicator, Metric.mem_ball]
    rw [e, D69N.K8.integral_ballFun_of_le hx0 hr hxr]
    ring

/-- `kmean` does not exceed the kernel. -/
theorem ofReal_kmean_le {r : ℝ} (hr : 0 < r) (v : E3) : ENNReal.ofReal (kmean r v) ≤ ‖v‖ₑ⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have ht : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos ht]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold kmean
  split_ifs with h
  · have key : 0 ≤ (r - ‖v‖) ^ 2 * (2 * r + ‖v‖) := by positivity
    have e : 3 / (2 * r) - ‖v‖ ^ 2 / (2 * r ^ 3) = (3 * r ^ 2 - ‖v‖ ^ 2) / (2 * r ^ 3) := by
      field_simp
    rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) ht]
    nlinarith
  · rw [one_div]

/-- The mean and the defect add up to the kernel. -/
theorem kmean_add_defect {r : ℝ} (hr : 0 < r) (v : E3) :
    ENNReal.ofReal (kmean r v) + defect r v = ‖v‖ₑ⁻¹ :=
  add_tsub_cancel_of_le (ofReal_kmean_le hr v)

/-- The defect vanishes outside the ball. -/
theorem defect_eq_zero {r : ℝ} (hr : 0 < r) {v : E3} (h : r ≤ ‖v‖) : defect r v = 0 := by
  have ht : 0 < ‖v‖ := hr.trans_le h
  rw [defect, kmean, ite_eq_right (not_lt.2 h), one_div, ENNReal.ofReal_inv_of_pos ht,
    ofReal_norm, tsub_self]

/-- The defect is at least its value at any larger distance inside the ball. -/
theorem le_defect {r t : ℝ} {v : E3} (ht : 0 < t) (htr : t < r) (h : ‖v‖ ≤ t) :
    ENNReal.ofReal (1 / t - 3 / (2 * r) + t ^ 2 / (2 * r ^ 3)) ≤ defect r v := by
  have hr : 0 < r := ht.trans htr
  rcases eq_or_ne v 0 with rfl | hv
  · have e : defect r (0 : E3) = ⊤ := by simp [defect]
    rw [e]; exact le_top
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [defect, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hn,
    ← ENNReal.ofReal_sub _ (kmean_nonneg hr v)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [kmean, ite_eq_left (h.trans_lt htr)]
  have h1 : 1 / t ≤ ‖v‖⁻¹ - (t ^ 2 - ‖v‖ ^ 2) / (2 * r ^ 3) := by
    have e : ‖v‖⁻¹ - 1 / t = (t - ‖v‖) / (‖v‖ * t) := by field_simp
    have le : (t ^ 2 - ‖v‖ ^ 2) / (2 * r ^ 3) ≤ (t - ‖v‖) / (‖v‖ * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a : ‖v‖ * t ≤ r * r := mul_le_mul (h.trans htr.le) htr.le ht.le hr.le
      have b : t + ‖v‖ ≤ 2 * r := by linarith
      have c : (t + ‖v‖) * (‖v‖ * t) ≤ 2 * r * (r * r) :=
        mul_le_mul b a (by positivity) (by positivity)
      have d := mul_le_mul_of_nonneg_left c (sub_nonneg.2 h)
      nlinarith
    linarith
  have h2 : (t ^ 2 - ‖v‖ ^ 2) / (2 * r ^ 3)
      = t ^ 2 / (2 * r ^ 3) - ‖v‖ ^ 2 / (2 * r ^ 3) := sub_div _ _ _
  linarith

/-- The defect is measurable. -/
theorem measurable_defect (r : ℝ) (y : E3) : Measurable fun z : E3 => defect r (y - z) := by
  have h : Measurable fun z : E3 => kmean r (y - z) := by
    unfold kmean
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (by fun_prop) (by fun_prop)
  exact ((measurable_const.sub measurable_id).eNorm.inv).sub h.ennreal_ofReal

/-- Mean over a ball of the potential of a measure. -/
theorem lintegral_pot_ball (ν : Measure E3) [SFinite ν] (y : E3) {r : ℝ} (hr : 0 < r) :
    ∫⁻ u in Metric.ball y r, pot ν u = ∫⁻ z, ENNReal.ofReal (bvol r * kmean r (y - z)) ∂ν := by
  unfold pot
  rw [lintegral_lintegral_swap measurable_ker.aemeasurable]
  exact lintegral_congr fun z => lintegral_ker_ball y z hr

/-- Ball means of potentials of finite measures are finite. -/
theorem lintegral_pot_ball_le (ν : Measure E3) [SFinite ν] (y : E3) {r : ℝ} (hr : 0 < r) :
    ∫⁻ u in Metric.ball y r, pot ν u ≤ ENNReal.ofReal (bvol r * (3 / (2 * r))) * ν Set.univ := by
  rw [lintegral_pot_ball ν y hr, ← lintegral_const]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (kmean_le hr _) (bvol_pos hr).le)

/-- Ball mean plus defect is the potential at the centre. -/
theorem pot_identity (ν : Measure E3) [SFinite ν] (y : E3) {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Metric.ball y r, pot ν u)
      + ENNReal.ofReal (bvol r) * ∫⁻ z, defect r (y - z) ∂ν
      = ENNReal.ofReal (bvol r) * pot ν y := by
  rw [lintegral_pot_ball ν y hr, pot, ← lintegral_const_mul _ (measurable_defect r y),
    ← lintegral_const_mul _ (show Measurable fun z => ‖y - z‖ₑ⁻¹ by fun_prop),
    ← lintegral_add_right _ ((measurable_defect r y).const_mul _)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (bvol_pos hr).le, ← mul_add, kmean_add_defect hr]

/-- The integral of the defect of a unit charge is at most `2πr²/5`. -/
theorem lintegral_defect_le (y : E3) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, defect r (y - z) ≤ ENNReal.ofReal (2 * Real.pi / 5 * r ^ 2) := by
  set g : ℝ → ℝ := (Set.Iio r).indicator fun t => 1 / t - 3 / (2 * r) + t ^ 2 / (2 * r ^ 3)
    with hg
  have h1 : ∫⁻ z, defect r (y - z) = ∫⁻ v, defect r v := lintegral_sub_left_eq_self _ y
  have h2 : ∀ᵐ v : E3, defect r v = ENNReal.ofReal (g ‖v‖) := by
    filter_upwards [volume.ae_ne (0 : E3)] with v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    by_cases h : ‖v‖ < r
    · rw [defect, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hn,
        ← ENNReal.ofReal_sub _ (kmean_nonneg hr v), kmean, ite_eq_left h, hg,
        Set.indicator_of_mem (Set.mem_Iio.2 h)]
      congr 1; rw [inv_eq_one_div]; ring
    · rw [defect_eq_zero hr (not_lt.1 h), hg,
        Set.indicator_of_notMem (by simpa using not_lt.1 h), ENNReal.ofReal_zero]
  have h0 : ∀ᵐ v : E3, 0 ≤ g ‖v‖ ∧ g ‖v‖ ≤ (Metric.ball (0 : E3) r).indicator
      (fun u => 1 / ‖0 - u‖) v := by
    filter_upwards [volume.ae_ne (0 : E3)] with v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    by_cases h : ‖v‖ < r
    · rw [hg, Set.indicator_of_mem (Set.mem_Iio.2 h),
        Set.indicator_of_mem (by simpa using h), zero_sub, norm_neg]
      have key : 0 ≤ (r - ‖v‖) ^ 2 * (2 * r + ‖v‖) := by positivity
      have e : 1 / ‖v‖ - 3 / (2 * r) + ‖v‖ ^ 2 / (2 * r ^ 3)
          = (r - ‖v‖) ^ 2 * (2 * r + ‖v‖) / (2 * r ^ 3 * ‖v‖) := by
        field_simp
        ring
      refine ⟨by rw [e]; positivity, ?_⟩
      have : ‖v‖ ^ 2 / (2 * r ^ 3) ≤ 3 / (2 * r) := by
        have h2 : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hn.le h.le 2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hr 3]
      linarith
    · rw [hg, Set.indicator_of_notMem (by simpa using not_lt.1 h),
        Set.indicator_of_notMem (by simpa using not_lt.1 h)]
      exact ⟨le_rfl, le_rfl⟩
  have hint : Integrable fun v : E3 => g ‖v‖ := by
    refine Integrable.mono' ((integrableOn_inv_dist r 0).integrable_indicator measurableSet_ball)
      ?_ ?_
    · have hm : Measurable g := by
        rw [hg]; exact Measurable.indicator (by fun_prop) measurableSet_Iio
      exact (hm.comp measurable_norm).aestronglyMeasurable
    · filter_upwards [h0] with v hv
      rw [Real.norm_of_nonneg hv.1]; exact hv.2
  have val : ∫ v : E3, g ‖v‖ = 2 * Real.pi / 5 * r ^ 2 := by
    have e2 : ∫ t in Set.Ioi (0 : ℝ), t ^ (3 - 1) • g t
        = ∫ t in (0 : ℝ)..r, (t - 3 / (2 * r) * t ^ 2 + 1 / (2 * r ^ 3) * t ^ 4) := by
      rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [hg, Set.indicator, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo, smul_eq_mul]
      by_cases h1 : 0 < t <;> by_cases h2 : t < r <;> simp [h1, h2]
      field_simp
    rw [integral_fun_norm_addHaar (volume : Measure E3) g, finrank_euclideanSpace_fin, e2,
      intervalIntegral.integral_add, intervalIntegral.integral_sub, integral_id,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow, Measure.real, EuclideanSpace.volume_ball_fin_three]
    · simp [ENNReal.toReal_ofReal, show (0 : ℝ) ≤ Real.pi * 4 / 3 by positivity]
      field_simp
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h1, lintegral_congr_ae h2, ← ofReal_integral_eq_lintegral_ofReal hint
    (h0.mono fun v hv => hv.1), val]

end Results.DiluteGas.OneBody
