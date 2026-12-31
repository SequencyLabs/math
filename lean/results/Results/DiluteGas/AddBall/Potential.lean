import Results.DiluteGas.Defs
import Results.DiluteGas.Background
import Results.DiluteGas.AddBall.Geometry

/-! Package C15: potentials of charges that are away from a ball. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.AddBall

/-- `1/|w|`, cut off at distance `δ`. -/
def cut (δ : ℝ) (w : E3) : ℝ := (max ‖w‖ δ)⁻¹

/-- The cut-off potential of the charge `μ`. -/
def pot (δ : ℝ) (μ : Measure E3) (y : E3) : ℝ := ∫ z, cut δ (y - z) ∂μ

/-- Far from the origin the cut-off changes nothing. -/
theorem cut_eq {δ : ℝ} {w : E3} (h : δ ≤ ‖w‖) : cut δ w = 1 / ‖w‖ := by
  rw [cut, max_eq_left h, one_div]

/-- The cut-off kernel is continuous. -/
theorem continuous_cut {δ : ℝ} (hδ : 0 < δ) : Continuous (cut δ) :=
  (continuous_norm.max continuous_const).inv₀ fun _ => (lt_max_of_lt_right hδ).ne'

/-- The cut-off kernel is bounded. -/
theorem norm_cut_le {δ : ℝ} (hδ : 0 < δ) (w : E3) : ‖cut δ w‖ ≤ δ⁻¹ := by
  have h : δ ≤ max ‖w‖ δ := le_max_right _ _
  rw [cut, norm_inv, Real.norm_of_nonneg (hδ.le.trans h)]
  gcongr

/-- The cut-off potential of a finite charge is continuous. -/
theorem continuous_pot {δ : ℝ} (hδ : 0 < δ) (μ : Measure E3) [IsFiniteMeasure μ] :
    Continuous (pot δ μ) := by
  refine continuous_of_dominated (bound := fun _ => δ⁻¹) (fun y => ?_) (fun y => ?_)
    (integrable_const _) (.of_forall fun z => ?_)
  · exact ((continuous_cut hδ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact .of_forall fun z => norm_cut_le hδ _
  · exact (continuous_cut hδ).comp (continuous_id.sub continuous_const)

/-- A point outside the closed ball is farther than `r` from the centre. -/
theorem lt_norm_of_notMem {c z : E3} {r : ℝ} (hz : z ∉ Metric.closedBall c r) : r < ‖c - z‖ := by
  rwa [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hz

/-- `1/|u - z|` is continuous on a ball that does not reach `z`. -/
theorem continuousOn_inv_dist {c z : E3} {r t : ℝ} (hz : r < ‖c - z‖) (ht : t ≤ r) :
    ContinuousOn (fun u => 1 / ‖u - z‖) (Metric.closedBall c t) := by
  have h1 : ContinuousOn (fun u : E3 => ‖u - z‖) (Metric.closedBall c t) := by fun_prop
  have h2 : ∀ u ∈ Metric.closedBall c t, ‖u - z‖ ≠ 0 := by
    intro u hu
    refine norm_ne_zero_iff.2 (sub_ne_zero.2 ?_)
    rintro rfl
    rw [mem_closedBall_iff_norm, norm_sub_rev] at hu
    linarith
  exact continuousOn_const.div h1 h2

/-- The mean of `1/|u - z|` over a ball that does not contain `z`. -/
theorem setIntegral_ball_inv {c z : E3} {r t : ℝ} (ht : 0 < t) (htr : t ≤ r)
    (hz : r < ‖c - z‖) :
    ∫ u in Metric.ball c t, 1 / ‖u - z‖ = (4 * Real.pi / 3 * t ^ 3) * (1 / ‖c - z‖) := by
  have hne : c ≠ z := by
    rintro rfl
    rw [sub_self, norm_zero] at hz
    linarith
  have h := ball_mean_one ht c z hne
  rw [ite_eq_right (not_lt.2 (htr.trans hz.le)), sub_zero, div_eq_iff (by positivity)] at h
  rw [h, mul_comm]

/-- The volume of a ball. -/
theorem measureReal_ball (c : E3) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (Metric.ball c t) = 4 * Real.pi / 3 * t ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow ht,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Mean value of the potential of charges away from the ball. -/
theorem setIntegral_ball_pot {c : E3} {r t δ : ℝ} (hδ : 0 < δ) (ht : 0 < t) (htr : t ≤ r)
    (μ : Measure E3) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, r < ‖c - z‖ ∧ ∀ u ∈ Metric.closedBall c r, δ ≤ ‖u - z‖) :
    ∫ u in Metric.ball c t, pot δ μ u = pot δ μ c * (4 * Real.pi / 3 * t ^ 3) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball c t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable (fun p : E3 × E3 => cut δ (p.1 - p.2))
      ((volume.restrict (Metric.ball c t)).prod μ) :=
    Integrable.mono' (integrable_const δ⁻¹)
      ((continuous_cut hδ).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (.of_forall fun p => norm_cut_le hδ _)
  unfold pot
  rw [integral_integral_swap (f := fun u z => cut δ (u - z)) hi, ← integral_mul_const]
  refine integral_congr_ae (hμ.mono fun z hz => ?_)
  have h1 : ∫ u in Metric.ball c t, cut δ (u - z) = ∫ u in Metric.ball c t, 1 / ‖u - z‖ := by
    refine setIntegral_congr_fun measurableSet_ball fun u hu => cut_eq (hz.2 u ?_)
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball htr hu)
  change ∫ u in Metric.ball c t, cut δ (u - z) = _
  have h2 : cut δ (c - z) = 1 / ‖c - z‖ :=
    cut_eq (hz.2 c (Metric.mem_closedBall_self (ht.le.trans htr)))
  rw [h1, setIntegral_ball_inv ht htr hz.1]
  change _ = cut δ (c - z) * _
  rw [h2, mul_comm]

/-- `1/|u - z|` is integrable on (ball) × (charges away from the ball). -/
theorem integrable_inv_prod {c : E3} {r t : ℝ} (ht : 0 < t) (htr : t ≤ r) {S : Set E3}
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hd : Disjoint S (Metric.closedBall c r)) :
    Integrable (fun p : E3 × E3 => 1 / ‖p.1 - p.2‖)
      ((volume.restrict (Metric.ball c t)).prod (volume.restrict S)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball c t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hm : Measurable fun p : E3 × E3 => 1 / ‖p.1 - p.2‖ :=
    measurable_const.div (measurable_fst.sub measurable_snd).norm
  have hz : ∀ᵐ z ∂(volume.restrict S), r < ‖c - z‖ :=
    (ae_restrict_mem hS).mono fun z hz => lt_norm_of_notMem (Set.disjoint_left.1 hd hz)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨hz.mono fun z hz => ?_, ?_⟩
  · exact ((continuousOn_inv_dist hz htr).integrableOn_compact
      (isCompact_closedBall c t)).mono_set Metric.ball_subset_closedBall
  · have hr : 0 < r := ht.trans_le htr
    refine Integrable.mono' (integrable_const ((4 * Real.pi / 3 * t ^ 3) * (1 / r)))
      (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (hz.mono fun z hz => ?_)
    have h1 : ∫ u in Metric.ball c t, ‖1 / ‖u - z‖‖
        = (4 * Real.pi / 3 * t ^ 3) * (1 / ‖c - z‖) := by
      rw [← setIntegral_ball_inv ht htr hz]
      exact integral_congr_ae (.of_forall fun u => Real.norm_of_nonneg (by positivity))
    change ‖∫ u in Metric.ball c t, ‖1 / ‖u - z‖‖‖ ≤ _
    rw [h1, Real.norm_of_nonneg (by positivity)]
    gcongr

/-- Mean value of the potential of a background away from the ball. -/
theorem setIntegral_ball_bg {c : E3} {r t : ℝ} (ht : 0 < t) (htr : t ≤ r) {S : Set E3}
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hd : Disjoint S (Metric.closedBall c r)) :
    ∫ u in Metric.ball c t, bg S u = bg S c * (4 * Real.pi / 3 * t ^ 3) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball c t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  unfold bg
  rw [integral_integral_swap (f := fun u z => 1 / ‖u - z‖) (integrable_inv_prod ht htr hS hb hd),
    ← integral_mul_const]
  refine integral_congr_ae ((ae_restrict_mem hS).mono fun z hz => ?_)
  change ∫ u in Metric.ball c t, 1 / ‖u - z‖ = _
  rw [setIntegral_ball_inv ht htr (lt_norm_of_notMem (Set.disjoint_left.1 hd hz)), mul_comm]

/-- The sphere has volume zero. -/
theorem ball_ae_closedBall (c : E3) (r : ℝ) :
    Metric.ball c r =ᵐ[volume] Metric.closedBall c r :=
  ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume c r).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne

/-- The background `S` in the potential of the ball is the ball in the potential of `S`. -/
theorem setIntegral_bg_comm {c : E3} {r : ℝ} (hr : 0 < r) {S : Set E3} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (hd : Disjoint S (Metric.closedBall c r)) :
    ∫ z in S, bg (Metric.closedBall c r) z = ∫ u in Metric.closedBall c r, bg S u := by
  rw [← setIntegral_congr_set (ball_ae_closedBall c r)]
  have h := integral_integral_swap (f := fun u z => 1 / ‖u - z‖)
    (integrable_inv_prod hr le_rfl hS hb hd)
  unfold bg
  rw [h]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change ∫ u in Metric.closedBall c r, 1 / ‖z - u‖ = ∫ u in Metric.ball c r, 1 / ‖u - z‖
  rw [← setIntegral_congr_set (ball_ae_closedBall c r)]
  simp only [norm_sub_rev z]

/-- The potential of the ball at the charges `μ`. -/
theorem setIntegral_closedBall_pot {c : E3} {r δ : ℝ} (hδ : 0 < δ) (μ : Measure E3)
    [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, ∀ u ∈ Metric.closedBall c r, δ ≤ ‖u - z‖) :
    ∫ u in Metric.closedBall c r, pot δ μ u = ∫ z, bg (Metric.closedBall c r) z ∂μ := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hi : Integrable (fun p : E3 × E3 => cut δ (p.1 - p.2))
      ((volume.restrict (Metric.closedBall c r)).prod μ) :=
    Integrable.mono' (integrable_const δ⁻¹)
      ((continuous_cut hδ).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (.of_forall fun p => norm_cut_le hδ _)
  unfold pot
  rw [integral_integral_swap (f := fun u z => cut δ (u - z)) hi]
  refine integral_congr_ae (hμ.mono fun z hz => ?_)
  change ∫ u in Metric.closedBall c r, cut δ (u - z) = ∫ u in Metric.closedBall c r, 1 / ‖z - u‖
  refine setIntegral_congr_fun measurableSet_closedBall fun u hu => ?_
  rw [cut_eq (hz u hu), norm_sub_rev]

end Results.DiluteGas.AddBall
