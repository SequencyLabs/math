import Results.Exchange.Defs

/-! Package B8, part 1: the integrals behind `w_R`, `c_R` and `τ_R'`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set D69N

namespace Results.Exchange.Residence

/-- `q² e^(-2q) → 0` and the like: the antiderivative of `q² e^(-2q)` vanishes at infinity. -/
theorem tendsto_G2 :
    Tendsto (fun q : ℝ => -((q ^ 2 / 2 + q / 2 + 1 / 4) * Real.exp (-2 * q))) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h := (((h2.mul h0).div_const 2).add ((h1.mul h0).div_const 2)
    |>.add ((h0.mul h0).div_const 4)).neg
  simp only [mul_zero, zero_div, add_zero, neg_zero] at h
  refine h.congr fun q => ?_
  have e : Real.exp (-2 * q) = Real.exp (-q) * Real.exp (-q) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]; ring

/-- The antiderivative of `q² e^(-q)` vanishes at infinity. -/
theorem tendsto_G1 :
    Tendsto (fun q : ℝ => -((q ^ 2 + 2 * q + 2) * Real.exp (-q))) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h := ((h2.add (h1.const_mul 2)).add (h0.const_mul 2)).neg
  simp only [mul_zero, add_zero, neg_zero] at h
  refine h.congr fun q => ?_
  ring

/-- Derivative of the antiderivative of `q² e^(-2q)`. -/
theorem deriv_G2 (q : ℝ) :
    HasDerivAt (fun q : ℝ => -((q ^ 2 / 2 + q / 2 + 1 / 4) * Real.exp (-2 * q)))
      (q ^ 2 * Real.exp (-2 * q)) q := by
  have hp : HasDerivAt (fun q : ℝ => q ^ 2 / 2 + q / 2 + 1 / 4) (q + 1 / 2) q := by
    have := (((hasDerivAt_pow 2 q).div_const 2).add ((hasDerivAt_id q).div_const 2)).add_const
      (1 / 4 : ℝ)
    refine this.congr_deriv ?_
    push_cast; ring
  have he : HasDerivAt (fun q : ℝ => Real.exp (-2 * q)) (Real.exp (-2 * q) * -2) q := by
    have := ((hasDerivAt_id q).const_mul (-2 : ℝ)).exp
    simpa using this
  refine (hp.mul he).neg.congr_deriv ?_
  ring

/-- Derivative of the antiderivative of `q² e^(-q)`. -/
theorem deriv_G1 (q : ℝ) :
    HasDerivAt (fun q : ℝ => -((q ^ 2 + 2 * q + 2) * Real.exp (-q)))
      (q ^ 2 * Real.exp (-q)) q := by
  have hp : HasDerivAt (fun q : ℝ => q ^ 2 + 2 * q + 2) (2 * q + 2) q := by
    have := ((hasDerivAt_pow 2 q).add ((hasDerivAt_id q).const_mul 2)).add_const (2 : ℝ)
    refine this.congr_deriv ?_
    push_cast; ring
  have he : HasDerivAt (fun q : ℝ => Real.exp (-q)) (Real.exp (-q) * -1) q := by
    have := (hasDerivAt_id q).neg.exp
    simpa using this
  refine (hp.mul he).neg.congr_deriv ?_
  ring

/-- `q² e^(-2q)` is integrable on every half line. -/
theorem int_m (r : ℝ) : IntegrableOn (fun q : ℝ => q ^ 2 * Real.exp (-2 * q)) (Ioi r) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun q _ => deriv_G2 q)
    (fun q _ => by positivity) tendsto_G2

/-- `∫_r^∞ q² e^(-2q) = (r²/2 + r/2 + 1/4) e^(-2r)`. -/
theorem val_m (r : ℝ) : ∫ q in Ioi r, q ^ 2 * Real.exp (-2 * q)
    = (r ^ 2 / 2 + r / 2 + 1 / 4) * Real.exp (-2 * r) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun q _ => deriv_G2 q)
    (fun q _ => by positivity) tendsto_G2]
  ring

/-- `q² e^(-q)` is integrable on every half line. -/
theorem int_e (r : ℝ) : IntegrableOn (fun q : ℝ => q ^ 2 * Real.exp (-q)) (Ioi r) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun q _ => deriv_G1 q)
    (fun q _ => by positivity) tendsto_G1

/-- `∫_r^∞ q² e^(-q) = (r² + 2r + 2) e^(-r)`. -/
theorem val_e (r : ℝ) : ∫ q in Ioi r, q ^ 2 * Real.exp (-q)
    = (r ^ 2 + 2 * r + 2) * Real.exp (-r) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun q _ => deriv_G1 q)
    (fun q _ => by positivity) tendsto_G1]
  ring

/-- `w_R` is continuous. -/
theorem cont_w (R : ℝ) : Continuous (wR R) := by
  unfold wR; fun_prop

/-- `w_R > 0`. -/
theorem w_pos (R r : ℝ) : 0 < wR R r := lt_min one_pos (Real.exp_pos _)

/-- `w_R ≤ 1`. -/
theorem w_le_one (R r : ℝ) : wR R r ≤ 1 := min_le_left _ _

/-- `w_R(r) ≤ e^(r-R)`. -/
theorem w_le_exp (R r : ℝ) : wR R r ≤ Real.exp (r - R) := min_le_right _ _

/-- `w_R` is monotone. -/
theorem w_mono (R : ℝ) : Monotone (wR R) := fun _ _ h =>
  min_le_min le_rfl (Real.exp_le_exp.2 (by linarith))

/-- `w_R(q) ≤ w_R(r) e^(q-r)` for `r ≤ q`. -/
theorem w_grow (R : ℝ) {r q : ℝ} (h : r ≤ q) : wR R q ≤ wR R r * Real.exp (q - r) := by
  have h1 : 1 ≤ Real.exp (q - r) := Real.one_le_exp (by linarith)
  unfold wR
  rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le, one_mul, ← Real.exp_add]
  refine le_min ((min_le_left _ _).trans h1) ((min_le_right _ _).trans ?_)
  exact Real.exp_le_exp.2 (by linarith)

/-- `q² e^(-2q) w_R(q)` is integrable on every half line. -/
theorem int_mw (R r : ℝ) :
    IntegrableOn (fun q : ℝ => q ^ 2 * Real.exp (-2 * q) * wR R q) (Ioi r) := by
  refine Integrable.mono' (int_m r) ?_ (ae_of_all _ fun q => ?_)
  · exact (Continuous.mul (by fun_prop) (cont_w R)).aestronglyMeasurable
  · have h0 : 0 ≤ q ^ 2 * Real.exp (-2 * q) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg h0 (w_pos R q).le)]
    exact mul_le_of_le_one_right h0 (w_le_one R q)

/-- `c_R` written with the weight `q² e^(-2q)` first. -/
theorem cR_eq (R : ℝ) : cR R = 4 * ∫ q in Ioi (0 : ℝ), q ^ 2 * Real.exp (-2 * q) * wR R q := by
  unfold cR
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun q _ => ?_
  ring

/-- `c_R ≤ 8 e^(-R)`. -/
theorem cR_le (R : ℝ) : cR R ≤ 8 * Real.exp (-R) := by
  have h : ∫ q in Ioi (0 : ℝ), q ^ 2 * Real.exp (-2 * q) * wR R q
      ≤ ∫ q in Ioi (0 : ℝ), Real.exp (-R) * (q ^ 2 * Real.exp (-q)) := by
    refine setIntegral_mono_on (int_mw R 0) ((int_e 0).const_mul _) measurableSet_Ioi
      fun q _ => ?_
    have h0 : 0 ≤ q ^ 2 * Real.exp (-2 * q) := by positivity
    refine (mul_le_mul_of_nonneg_left (w_le_exp R q) h0).trans_eq ?_
    have e : Real.exp (-2 * q) * Real.exp (q - R) = Real.exp (-R) * Real.exp (-q) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination q ^ 2 * e
  rw [integral_const_mul, val_e] at h
  rw [cR_eq]
  norm_num at h ⊢
  linarith

/-- `e^(-R) ≤ c_R` for `R ≥ 0`. -/
theorem le_cR {R : ℝ} (hR : 0 ≤ R) : Real.exp (-R) ≤ cR R := by
  have h : ∫ q in Ioi (0 : ℝ), Real.exp (-R) * (q ^ 2 * Real.exp (-2 * q))
      ≤ ∫ q in Ioi (0 : ℝ), q ^ 2 * Real.exp (-2 * q) * wR R q := by
    refine setIntegral_mono_on ((int_m 0).const_mul _) (int_mw R 0) measurableSet_Ioi
      fun q hq => ?_
    have h0 : 0 ≤ q ^ 2 * Real.exp (-2 * q) := by positivity
    rw [mul_comm (Real.exp (-R))]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) h0
    · exact Real.exp_le_one_iff.2 (by linarith)
    · exact Real.exp_le_exp.2 (by linarith [show 0 < q from hq])
  rw [integral_const_mul, val_m] at h
  rw [cR_eq]
  norm_num at h ⊢
  linarith

/-- The integrand of `τ_R'`. -/
def ff (R q : ℝ) : ℝ := q ^ 2 * Real.exp (-2 * q) * (wR R q - cR R)

/-- The integrand is continuous. -/
theorem cont_ff (R : ℝ) : Continuous (ff R) := by
  have h1 : Continuous fun q : ℝ => q ^ 2 * Real.exp (-2 * q) := by fun_prop
  exact h1.mul ((cont_w R).sub continuous_const)

/-- The integrand split into two integrable terms. -/
theorem ff_eq (R : ℝ) : ff R = fun q =>
    q ^ 2 * Real.exp (-2 * q) * wR R q - cR R * (q ^ 2 * Real.exp (-2 * q)) := by
  funext q; unfold ff; ring

/-- The integrand is integrable on every half line. -/
theorem int_ff (R r : ℝ) : IntegrableOn (ff R) (Ioi r) := by
  rw [ff_eq]
  exact (int_mw R r).sub ((int_m r).const_mul _)

/-- `F(r) = ∫_r^∞ q² e^(-2q) (w - c)`. -/
def FF (R r : ℝ) : ℝ := ∫ q in Ioi r, ff R q

/-- The total integral is zero. -/
theorem FF_zero (R : ℝ) : FF R 0 = 0 := by
  unfold FF
  rw [ff_eq, integral_sub (int_mw R 0) ((int_m 0).const_mul _), integral_const_mul, val_m, cR_eq]
  norm_num
  ring

/-- `F(r) = -∫_0^r`. -/
theorem FF_eq_neg (R r : ℝ) : FF R r = -∫ q in (0 : ℝ)..r, ff R q := by
  have h := intervalIntegral.integral_interval_add_Ioi (int_ff R 0) (int_ff R r)
  have h0 := FF_zero R
  unfold FF at h0 ⊢
  rw [h0] at h
  linarith

/-- `F' = -q² e^(-2q) (w - c)`. -/
theorem FF_deriv (R r : ℝ) : HasDerivAt (FF R) (-ff R r) r := by
  have h : HasDerivAt (fun u => ∫ q in (0 : ℝ)..u, ff R q) (ff R r) r :=
    ((cont_ff R).integral_hasStrictDerivAt 0 r).hasDerivAt
  have e : FF R = fun u => -∫ q in (0 : ℝ)..u, ff R q := funext (FF_eq_neg R)
  rw [e]; exact h.neg

/-- `F ≥ 0`: the integrand changes sign once, from minus to plus. -/
theorem FF_nonneg (R : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ FF R r := by
  rcases le_total (cR R) (wR R r) with h | h
  · refine setIntegral_nonneg measurableSet_Ioi fun q hq => ?_
    exact mul_nonneg (by positivity) (sub_nonneg.2 (h.trans (w_mono R (le_of_lt hq))))
  · rw [FF_eq_neg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hr fun q hq => ?_
    have : wR R q - cR R ≤ 0 := sub_nonpos.2 ((w_mono R hq.2).trans h)
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) this)

/-- Bound for `F` away from the origin. -/
theorem FF_le_far {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    FF R r ≤ wR R r * ((r ^ 2 + 2 * r + 2) * Real.exp (-2 * r)) := by
  have hc : 0 ≤ cR R := (Real.exp_pos _).le.trans (le_cR hR)
  have h : FF R r ≤ ∫ q in Ioi r, wR R r * Real.exp (-r) * (q ^ 2 * Real.exp (-q)) := by
    refine setIntegral_mono_on (int_ff R r) ((int_e r).const_mul _) measurableSet_Ioi
      fun q hq => ?_
    have h0 : 0 ≤ q ^ 2 * Real.exp (-2 * q) := by positivity
    have h1 : wR R q - cR R ≤ wR R r * Real.exp (q - r) :=
      (sub_le_self _ hc).trans (w_grow R (le_of_lt hq))
    refine (mul_le_mul_of_nonneg_left h1 h0).trans_eq ?_
    have e : Real.exp (-2 * q) * Real.exp (q - r) = Real.exp (-r) * Real.exp (-q) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination q ^ 2 * wR R r * e
  rw [integral_const_mul, val_e] at h
  have e : Real.exp (-2 * r) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  refine h.trans_eq (by ring)

/-- Bound for `F` near the origin. -/
theorem FF_le_near {R : ℝ} (hR : 0 ≤ R) {r : ℝ} (hr : 0 ≤ r) : FF R r ≤ cR R * r ^ 3 / 3 := by
  have hc : 0 ≤ cR R := (Real.exp_pos _).le.trans (le_cR hR)
  have h : ∫ q in (0 : ℝ)..r, -ff R q ≤ ∫ q in (0 : ℝ)..r, cR R * q ^ 2 := by
    refine intervalIntegral.integral_mono_on hr ((cont_ff R).neg.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun q hq => ?_
    have h1 : Real.exp (-2 * q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hq.1])
    have h2 : 0 ≤ q ^ 2 * Real.exp (-2 * q) * wR R q :=
      mul_nonneg (by positivity) (w_pos R q).le
    have h3 : q ^ 2 * Real.exp (-2 * q) ≤ q ^ 2 := mul_le_of_le_one_right (sq_nonneg q) h1
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    unfold ff
    linarith
  rw [intervalIntegral.integral_neg, ← FF_eq_neg, intervalIntegral.integral_const_mul,
    integral_pow] at h
  refine h.trans_eq (by norm_num; ring)

end Results.Exchange.Residence
