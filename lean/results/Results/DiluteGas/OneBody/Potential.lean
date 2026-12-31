import Results.DiluteGas.OneBody.Mean
import Results.DiluteGas.Background

/-! The one-particle potential `rep μ - bg S` and its ball means (helpers of package C2). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3)

noncomputable section

namespace Results.DiluteGas.OneBody

/-- The potential of a measure is measurable. -/
theorem measurable_pot (ν : Measure E3) [SFinite ν] : Measurable (pot ν) :=
  Measurable.lintegral_prod_right' measurable_ker

/-- The potential of a measure is lower semicontinuous (Fatou). -/
theorem lowerSemicontinuous_pot (ν : Measure E3) : LowerSemicontinuous (pot ν) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a => IsSeqClosed.isClosed ?_
  intro u x hu hx
  have hc : ∀ z : E3, Continuous fun y : E3 => ‖y - z‖ₑ⁻¹ := fun z =>
    (continuous_eNorm.comp (continuous_sub_right z)).inv
  have e : ∀ z, liminf (fun n => ‖u n - z‖ₑ⁻¹) atTop = ‖x - z‖ₑ⁻¹ := fun z =>
    (((hc z).tendsto x).comp hx).liminf_eq
  calc pot ν x = ∫⁻ z, liminf (fun n => ‖u n - z‖ₑ⁻¹) atTop ∂ν := by simp only [pot, e]
    _ ≤ liminf (fun n => pot ν (u n)) atTop :=
        lintegral_liminf_le fun n => (measurable_const.sub measurable_id).eNorm.inv
    _ ≤ a := liminf_le_of_frequently_le' (Frequently.of_forall hu)

/-! ### The background -/

/-- The potential of a bounded background is finite and equals `bg`. -/
theorem pot_restrict {S : Set E3} (hb : Bornology.IsBounded S) (y : E3) :
    pot (volume.restrict S) y = ENNReal.ofReal (bg S y) := by
  have h2 : ∀ᵐ z ∂volume.restrict S, ‖y - z‖ₑ⁻¹ = ENNReal.ofReal (1 / ‖y - z‖) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [volume.ae_ne y] with v hv
    have : 0 < ‖y - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hv))
    rw [one_div, ENNReal.ofReal_inv_of_pos this, ofReal_norm]
  rw [pot, lintegral_congr_ae h2, bg, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_inv_norm_sub hb y) (.of_forall fun v => by positivity)]

/-- `bg` is nonnegative. -/
theorem bg_nonneg (S : Set E3) (y : E3) : 0 ≤ bg S y :=
  integral_nonneg fun _ => by positivity

/-- The defect integrated over the background. -/
def dS (S : Set E3) (r : ℝ) (y : E3) : ℝ≥0∞ := ∫⁻ z in S, defect r (y - z)

/-- The background part of the defect is at most `2πr²/5`. -/
theorem dS_le (S : Set E3) (y : E3) {r : ℝ} (hr : 0 < r) :
    dS S r y ≤ ENNReal.ofReal (2 * Real.pi / 5 * r ^ 2) :=
  (setLIntegral_le_lintegral _ _).trans (lintegral_defect_le y hr)

/-- The background part of the defect is finite. -/
theorem dS_ne_top (S : Set E3) (y : E3) {r : ℝ} (hr : 0 < r) : dS S r y ≠ ⊤ :=
  ((dS_le S y hr).trans_lt ENNReal.ofReal_lt_top).ne

/-- The real value of the background part of the defect. -/
theorem toReal_dS_le (S : Set E3) (y : E3) {r : ℝ} (hr : 0 < r) :
    (dS S r y).toReal ≤ 2 * Real.pi / 5 * r ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (dS_le S y hr)

/-- Integrability of `bg` on balls. -/
theorem integrableOn_bg {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    (y : E3) (r : ℝ) : IntegrableOn (bg S) (Metric.ball y r) :=
  ((continuous_bg hm hb).continuousOn.integrableOn_compact
    (isCompact_closedBall y r)).mono_set Metric.ball_subset_closedBall

/-- Ball mean of `bg`. -/
theorem integral_bg_ball {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    (y : E3) {r : ℝ} (hr : 0 < r) :
    ∫ u in Metric.ball y r, bg S u = bvol r * (bg S y - (dS S r y).toReal) := by
  have h := pot_identity (volume.restrict S) y hr
  have e : ∫⁻ u in Metric.ball y r, pot (volume.restrict S) u
      = ENNReal.ofReal (∫ u in Metric.ball y r, bg S u) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_bg hm hb y r)
      (.of_forall fun u => bg_nonneg S u)]
    exact lintegral_congr fun u => pot_restrict hb u
  change _ + _ * dS S r y = _ at h
  rw [e, pot_restrict hb] at h
  have h' := congrArg ENNReal.toReal h
  have h0 : 0 ≤ ∫ u in Metric.ball y r, bg S u := integral_nonneg fun u => bg_nonneg S u
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (dS_ne_top S y hr)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (bvol_pos hr).le, ENNReal.toReal_ofReal (bg_nonneg S y)] at h'
  linarith

/-! ### The repulsion -/

section
variable {ι : Type} [Fintype ι] {μ : ι → Measure E3} [∀ j, IsProbabilityMeasure (μ j)]

/-- The defect of the repulsion. -/
def drep (μ : ι → Measure E3) (r : ℝ) (y : E3) : ℝ≥0∞ := ∑ j, ∫⁻ z, defect r (y - z) ∂μ j

omit [∀ j, IsProbabilityMeasure (μ j)] in
/-- The defect of the repulsion does not exceed the repulsion. -/
theorem drep_le (y : E3) (r : ℝ) : drep μ r y ≤ rep μ y :=
  Finset.sum_le_sum fun _ _ => lintegral_mono fun _ => tsub_le_self

/-- The repulsion is measurable. -/
theorem measurable_rep : Measurable (rep μ) :=
  Finset.measurable_sum _ fun j _ => measurable_pot (μ j)

omit [∀ j, IsProbabilityMeasure (μ j)] in
/-- The repulsion is lower semicontinuous. -/
theorem lowerSemicontinuous_rep : LowerSemicontinuous (rep μ) :=
  lowerSemicontinuous_sum fun j _ => lowerSemicontinuous_pot (μ j)

/-- Ball integrals of the repulsion are bounded for any probability laws. -/
theorem lintegral_rep_ball_le (y : E3) {r : ℝ} (hr : 0 < r) :
    ∫⁻ u in Metric.ball y r, rep μ u
      ≤ ENNReal.ofReal (Fintype.card ι * (bvol r * (3 / (2 * r)))) := by
  change ∫⁻ u in Metric.ball y r, ∑ j, pot (μ j) u ≤ _
  rw [lintegral_finsetSum _ fun j _ => measurable_pot (μ j),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa using lintegral_pot_ball_le (μ j) y hr

/-- The repulsion is finite almost everywhere on balls. -/
theorem ae_rep_ne_top (y : E3) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ u ∂volume.restrict (Metric.ball y r), rep μ u ≠ ⊤ :=
  (ae_lt_top measurable_rep
    ((lintegral_rep_ball_le y hr).trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h => h.ne

/-- The repulsion is integrable on balls. -/
theorem integrableOn_rep (y : E3) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u => (rep μ u).toReal) (Metric.ball y r) :=
  integrable_toReal_of_lintegral_ne_top measurable_rep.aemeasurable
    ((lintegral_rep_ball_le y hr).trans_lt ENNReal.ofReal_lt_top).ne

/-- The integral of the repulsion over a ball. -/
theorem integral_rep_eq (y : E3) {r : ℝ} (hr : 0 < r) :
    ∫ u in Metric.ball y r, (rep μ u).toReal = (∫⁻ u in Metric.ball y r, rep μ u).toReal :=
  integral_toReal measurable_rep.aemeasurable
    ((ae_rep_ne_top y hr).mono fun _ h => h.lt_top)

/-- Ball mean plus defect is the repulsion at the centre. -/
theorem rep_identity (y : E3) {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Metric.ball y r, rep μ u) + ENNReal.ofReal (bvol r) * drep μ r y
      = ENNReal.ofReal (bvol r) * rep μ y := by
  change (∫⁻ u in Metric.ball y r, ∑ j, pot (μ j) u) + _ = _ * ∑ j, pot (μ j) y
  rw [lintegral_finsetSum _ fun j _ => measurable_pot (μ j), drep, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => pot_identity (μ j) y hr

/-- The one-particle potential `V`. -/
def vpot (S : Set E3) (μ : ι → Measure E3) (y : E3) : ℝ := (rep μ y).toReal - bg S y

/-- `V` is integrable on balls. -/
theorem integrableOn_vpot {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    (y : E3) {r : ℝ} (hr : 0 < r) : IntegrableOn (vpot S μ) (Metric.ball y r) :=
  (integrableOn_rep y hr).sub (integrableOn_bg hm hb y r)

/-- Ball mean of `V` at a point of finite repulsion. -/
theorem integral_vpot_ball {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    {y : E3} (hy : rep μ y ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ∫ u in Metric.ball y r, vpot S μ u
      = bvol r * (vpot S μ y - (drep μ r y).toReal + (dS S r y).toReal) := by
  have hd : drep μ r y ≠ ⊤ := ne_top_of_le_ne_top hy (drep_le y r)
  have h := congrArg ENNReal.toReal (rep_identity (μ := μ) y hr)
  rw [ENNReal.toReal_add
      ((lintegral_rep_ball_le y hr).trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (bvol_pos hr).le] at h
  unfold vpot
  rw [integral_sub (integrableOn_rep y hr) (integrableOn_bg hm hb y r), integral_rep_eq y hr,
    integral_bg_ball hm hb y hr]
  linear_combination h

/-- The integral of a constant over a ball. -/
theorem setIntegral_ball_const (y : E3) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∫ _ in Metric.ball y r, c = bvol r * c := by
  rw [setIntegral_const, Measure.real, volume_ball_eq y hr,
    ENNReal.toReal_ofReal (bvol_pos hr).le, smul_eq_mul]

/-- At a minimum point, `V` is at least its minimum almost everywhere. -/
theorem ae_le_vpot {S : Set E3} {y : E3} (h : IsMinPt S μ y) (x : E3) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ u ∂volume.restrict (Metric.ball x r), vpot S μ y ≤ vpot S μ u :=
  (ae_rep_ne_top x hr).mono fun u hu => h.2 u hu

/-- The mean of `V` over any ball is at least the minimum. -/
theorem le_integral_vpot {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    {y : E3} (h : IsMinPt S μ y) (x : E3) {r : ℝ} (hr : 0 < r) :
    bvol r * vpot S μ y ≤ ∫ u in Metric.ball x r, vpot S μ u := by
  rw [← setIntegral_ball_const x hr]
  have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact integral_mono_ae (integrable_const _) (integrableOn_vpot hm hb x hr) (ae_le_vpot h x hr)

/-- The minimum is at most `V x` minus the defect at `x` plus `2πr²/5`. -/
theorem vpot_min_le {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    {y : E3} (h : IsMinPt S μ y) {x : E3} (hx : rep μ x ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    vpot S μ y ≤ vpot S μ x - (drep μ r x).toReal + 2 * Real.pi / 5 * r ^ 2 := by
  have h1 := le_integral_vpot hm hb h x hr
  rw [integral_vpot_ball hm hb hx hr] at h1
  have h2 := le_of_mul_le_mul_left h1 (bvol_pos hr)
  have h3 := toReal_dS_le S x hr
  linarith

/-- At a minimum point the defect of the repulsion is small. -/
theorem drep_min_le {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    {y : E3} (h : IsMinPt S μ y) {r : ℝ} (hr : 0 < r) :
    (drep μ r y).toReal ≤ 2 * Real.pi / 5 * r ^ 2 := by
  have := vpot_min_le hm hb h h.1 hr
  linarith

/-- A law carried by a small ball around `x` gives a large defect at `x`. -/
theorem le_drep {x : E3} (hx : rep μ x ≠ ⊤) {j : ι} {r t : ℝ} (ht : 0 < t) (htr : t < r)
    (h1 : ∀ᵐ z ∂μ j, ‖x - z‖ ≤ t) :
    1 / t - 3 / (2 * r) + t ^ 2 / (2 * r ^ 3) ≤ (drep μ r x).toReal := by
  have hd : drep μ r x ≠ ⊤ := ne_top_of_le_ne_top hx (drep_le x r)
  refine (ENNReal.ofReal_le_iff_le_toReal hd).1 ?_
  calc ENNReal.ofReal (1 / t - 3 / (2 * r) + t ^ 2 / (2 * r ^ 3))
      = ∫⁻ _, ENNReal.ofReal (1 / t - 3 / (2 * r) + t ^ 2 / (2 * r ^ 3)) ∂μ j := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ z, defect r (x - z) ∂μ j := lintegral_mono_ae (h1.mono fun z hz => le_defect ht htr hz)
    _ ≤ drep μ r x :=
        Finset.single_le_sum (f := fun k => ∫⁻ z, defect r (x - z) ∂μ k)
          (fun _ _ => zero_le) (Finset.mem_univ j)

end

end Results.DiluteGas.OneBody
