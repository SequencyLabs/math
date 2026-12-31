import Results.Exchange.Residence.Basic
import Results.Exchange.Imports

/-! Package B8, part 2: `c_R`, `τ_R'` and the equation of `τ_R`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set D69N

namespace Results.Exchange

open Residence

/-- `0 < c_R ≤ 8 e^(-R)`. -/
theorem cR_bounds {R : ℝ} (hR : 5 ≤ R) : 0 < cR R ∧ cR R ≤ 8 * Real.exp (-R) :=
  ⟨(Real.exp_pos _).trans_le (le_cR (by linarith)), cR_le R⟩

namespace Residence

/-- `τ_R'` through `F`. -/
theorem tau1_def (R r : ℝ) : tau1 R r = 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * FF R r := rfl

/-- `τ_R' ≥ 0` for `r ≥ 0`. -/
theorem tau1_nonneg (R : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tau1 R r := by
  rw [tau1_def]
  exact mul_nonneg (by positivity) (FF_nonneg R hr)

end Residence

/-- `0 ≤ τ_R' ≤ 40 w_R`. -/
theorem tau1_bounds {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : 0 < r) :
    0 ≤ tau1 R r ∧ tau1 R r ≤ 40 * wR R r := by
  refine ⟨tau1_nonneg R hr.le, ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hk : 0 ≤ 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) := by positivity
  have he : Real.exp (2 * r) * Real.exp (-2 * r) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hw := w_pos R r
  rw [tau1_def]
  rcases le_total 1 r with h1 | h1
  · refine (mul_le_mul_of_nonneg_left (FF_le_far hR0 r) hk).trans ?_
    have e : 2 * (r ^ 2)⁻¹ * Real.exp (2 * r)
          * (wR R r * ((r ^ 2 + 2 * r + 2) * Real.exp (-2 * r)))
        = wR R r * (2 * (r ^ 2 + 2 * r + 2) / r ^ 2) := by
      rw [div_eq_mul_inv]
      linear_combination (2 * (r ^ 2)⁻¹ * wR R r * (r ^ 2 + 2 * r + 2)) * he
    rw [e, mul_comm 40]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · refine (mul_le_mul_of_nonneg_left (FF_le_near hR0 hr.le) hk).trans ?_
    have e : 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * (cR R * r ^ 3 / 3)
        = 2 / 3 * (Real.exp (2 * r) * r) * cR R := by
      field_simp
    rw [e]
    have hc := cR_bounds hR
    have h2 : Real.exp (2 * r) ≤ 15 / 2 := by
      have h3 : Real.exp (2 * r) ≤ Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h4 := Real.exp_one_lt_d9
      have h5 := Real.exp_pos 1
      nlinarith
    have h6 : Real.exp (2 * r) * r ≤ 15 / 2 :=
      (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans h2
    have h7 : Real.exp (-R) ≤ wR R r :=
      le_min (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
    have h8 := mul_le_mul_of_nonneg_right h6 hc.1.le
    linarith [hc.2]

/-- `τ_R'` beyond `R`. -/
theorem tau1_eq {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : R ≤ r) :
    tau1 R r = (1 - cR R) * (1 + 1 / r + 1 / (2 * r ^ 2)) := by
  have hr0 : 0 < r := by linarith
  have hF : FF R r = (1 - cR R) * ((r ^ 2 / 2 + r / 2 + 1 / 4) * Real.exp (-2 * r)) := by
    rw [← val_m, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    have hq' : r < q := hq
    have hw : wR R q = 1 := min_eq_left (Real.one_le_exp (by linarith))
    simp only [ff, hw]
    ring
  have he : Real.exp (2 * r) * Real.exp (-2 * r) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have e : 1 + 1 / r + 1 / (2 * r ^ 2) = 2 * (r ^ 2)⁻¹ * (r ^ 2 / 2 + r / 2 + 1 / 4) := by
    field_simp
    ring
  rw [tau1_def, hF, e]
  linear_combination (2 * (r ^ 2)⁻¹ * (1 - cR R) * (r ^ 2 / 2 + r / 2 + 1 / 4)) * he

namespace Residence

/-- The equation of `τ_R'`. -/
theorem tau1_deriv (R : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (tau1 R) (2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R)) r := by
  have hr' : r ≠ 0 := hr.ne'
  have h1 : HasDerivAt (fun q : ℝ => 2 * (q ^ 2)⁻¹) (2 * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr')).const_mul 2
    refine this.congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun q : ℝ => Real.exp (2 * q)) (Real.exp (2 * r) * 2) r := by
    have := ((hasDerivAt_id r).const_mul (2 : ℝ)).exp
    simpa using this
  have h := (h1.mul h2).mul (FF_deriv R r)
  have e : tau1 R = fun q => 2 * (q ^ 2)⁻¹ * Real.exp (2 * q) * FF R q := rfl
  rw [e]
  refine h.congr_deriv ?_
  have he : Real.exp (2 * r) * Real.exp (-2 * r) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hff : Real.exp (2 * r) * ff R r = r ^ 2 * (wR R r - cR R) := by
    unfold ff
    linear_combination (r ^ 2 * (wR R r - cR R)) * he
  have h3 : 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * -ff R r = -(2 * (wR R r - cR R)) := by
    have : 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * -ff R r
        = -(2 * (r ^ 2)⁻¹ * (Real.exp (2 * r) * ff R r)) := by ring
    rw [this, hff]
    field_simp
  simp only [Pi.mul_apply]
  rw [h3]
  field_simp
  ring

/-- `τ_R'` is continuous away from the origin. -/
theorem cont_tau1 (R : ℝ) : ContinuousOn (tau1 R) (Ioi 0) := fun _ hr =>
  (tau1_deriv R hr).continuousAt.continuousWithinAt

/-- `τ_R'` is integrable on bounded intervals starting at `0`. -/
theorem int_tau1 {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (tau1 R) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 40 ?_
  · exact ((cont_tau1 R).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun q hq => ?_)
    have h := tau1_bounds hR hq.1
    rw [Real.norm_of_nonneg h.1]
    linarith [h.2, w_le_one R q]

/-- `τ_R` has derivative `τ_R'` at positive `r`. -/
theorem tau_hasDeriv {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (tau R) (tau1 R r) r := by
  have h : HasDerivAt (fun u => ∫ q in (0 : ℝ)..u, tau1 R q) (tau1 R r) r :=
    intervalIntegral.integral_hasDerivAt_right (int_tau1 hR hr.le)
      ((cont_tau1 R).stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (tau1_deriv R hr).continuousAt
  exact h

end Residence

/-- The equation `τ' - ½τ'' - τ'/r = w - c`, solved for `τ''`. -/
theorem tau_deriv {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (tau R) (tau1 R r) r ∧
    HasDerivAt (tau1 R) (2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R)) r :=
  ⟨tau_hasDeriv hR hr, tau1_deriv R hr⟩

end Results.Exchange
