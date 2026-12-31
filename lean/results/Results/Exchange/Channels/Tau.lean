import Results.Exchange.Channels.Basic
import Results.Exchange.Imports

/-! Crude bounds for the residence function `τ_R`, enough for the covering lemma (part of
package B14).  They do not use package B8. -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set

namespace Results.Exchange
namespace Chan

/-- The integrals of `q² e^(-bq)` over half lines. -/
theorem sq_exp {b : ℝ} (hb : 0 < b) (r : ℝ) :
    IntegrableOn (fun q => q ^ 2 * Real.exp (-(b * q))) (Ioi r) ∧
    ∫ q in Ioi r, q ^ 2 * Real.exp (-(b * q))
      = (r ^ 2 / b + 2 * r / b ^ 2 + 2 / b ^ 3) * Real.exp (-(b * r)) := by
  set F : ℝ → ℝ := fun q => -((q ^ 2 / b + 2 * q / b ^ 2 + 2 / b ^ 3) * Real.exp (-(b * q)))
    with hF
  have hd : ∀ q ∈ Ici r, HasDerivAt F (q ^ 2 * Real.exp (-(b * q))) q := by
    intro q _
    have h1 := ((((hasDerivAt_pow 2 q).div_const b).add
      (((hasDerivAt_id q).const_mul 2).div_const (b ^ 2))).add_const (2 / b ^ 3))
    have h2 := ((hasDerivAt_id q).const_mul b).neg.exp
    refine (h1.mul h2).neg.congr_deriv ?_
    simp only [id_eq, Pi.add_apply, Pi.neg_apply]
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have hl : Tendsto (fun q : ℝ => b * q) atTop atTop := tendsto_id.const_mul_atTop hb
    have h := fun k => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hl
    have hs := (((h 2).add ((h 1).const_mul 2)).add ((h 0).const_mul 2)).const_mul (-(1 / b ^ 3))
    simp only [mul_zero, add_zero] at hs
    refine hs.congr fun q => ?_
    simp only [hF, Function.comp]
    field_simp
  have hpos : ∀ q ∈ Ioi r, 0 ≤ q ^ 2 * Real.exp (-(b * q)) := fun q _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht]
  simp only [hF]
  ring

/-- The integrand of `τ_R'`. -/
def gt (R q : ℝ) : ℝ := q ^ 2 * Real.exp (-2 * q) * (wR R q - cR R)

/-- `0 ≤ w_R ≤ 1`. -/
theorem wR_mem (R r : ℝ) : 0 ≤ wR R r ∧ wR R r ≤ 1 :=
  ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩

/-- `w_R` increases. -/
theorem wR_mono (R : ℝ) {p q : ℝ} (h : p ≤ q) : wR R p ≤ wR R q :=
  min_le_min le_rfl (Real.exp_le_exp.2 (by linarith))

/-- `w_R` is continuous. -/
theorem wR_continuous (R : ℝ) : Continuous (wR R) :=
  continuous_const.min (Real.continuous_exp.comp (continuous_id.sub continuous_const))

/-- `∫ q² e^(-2q)` over a half line. -/
theorem sq_exp_two (r : ℝ) :
    IntegrableOn (fun q => q ^ 2 * Real.exp (-2 * q)) (Ioi r) ∧
    ∫ q in Ioi r, q ^ 2 * Real.exp (-2 * q)
      = (r ^ 2 / 2 + r / 2 + 1 / 4) * Real.exp (-2 * r) := by
  have h := sq_exp two_pos r
  simp only [← neg_mul] at h
  refine ⟨h.1, h.2.trans ?_⟩
  ring

/-- `w_R q² e^(-2q)` is integrable. -/
theorem wq_int (R : ℝ) : IntegrableOn (fun q => wR R q * q ^ 2 * Real.exp (-2 * q)) (Ioi 0) := by
  have hc := wR_continuous R
  refine (sq_exp_two 0).1.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun q => ?_)
  obtain ⟨w0, w1⟩ := wR_mem R q
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg w0 (sq_nonneg _)) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) w1) (Real.exp_pos _).le

/-- `0 ≤ c_R ≤ 8 e^(-R)`. -/
theorem cR_mem (R : ℝ) : 0 ≤ cR R ∧ cR R ≤ 8 * Real.exp (-R) := by
  unfold cR
  constructor
  · refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun q _ => ?_)
    exact mul_nonneg (mul_nonneg (wR_mem R q).1 (sq_nonneg _)) (Real.exp_pos _).le
  have h1 := sq_exp one_pos 0
  have h2 : ∫ q in Ioi (0 : ℝ), wR R q * q ^ 2 * Real.exp (-2 * q)
      ≤ ∫ q in Ioi (0 : ℝ), Real.exp (-R) * (q ^ 2 * Real.exp (-(1 * q))) := by
    refine setIntegral_mono_on (wq_int R) (h1.1.const_mul _) measurableSet_Ioi fun q _ => ?_
    have hw : wR R q ≤ Real.exp (q - R) := min_le_right _ _
    have e : Real.exp (q - R) * Real.exp (-2 * q) = Real.exp (-R) * Real.exp (-(1 * q)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc wR R q * q ^ 2 * Real.exp (-2 * q)
        ≤ Real.exp (q - R) * q ^ 2 * Real.exp (-2 * q) := by gcongr
      _ = q ^ 2 * (Real.exp (q - R) * Real.exp (-2 * q)) := by ring
      _ = Real.exp (-R) * (q ^ 2 * Real.exp (-(1 * q))) := by rw [e]; ring
  rw [integral_const_mul, h1.2] at h2
  norm_num at h2 ⊢
  linarith

/-- The integrand of `τ_R'` is integrable. -/
theorem gt_int (R : ℝ) : IntegrableOn (gt R) (Ioi 0) := by
  have h := (wq_int R).sub ((sq_exp_two 0).1.const_mul (cR R))
  refine h.congr_fun (fun q _ => ?_) measurableSet_Ioi
  simp only [gt, Pi.sub_apply]; ring

/-- `∫_r^∞ = -∫_0^r`, since the whole integral vanishes. -/
theorem gt_Ioi (R : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ q in Ioi r, gt R q = -∫ q in (0 : ℝ)..r, gt R q := by
  have h0 : ∫ q in Ioi (0 : ℝ), gt R q = 0 := by
    have h := sq_exp_two 0
    have e : ∫ q in Ioi (0 : ℝ), gt R q
        = (∫ q in Ioi (0 : ℝ), wR R q * q ^ 2 * Real.exp (-2 * q))
          - ∫ q in Ioi (0 : ℝ), cR R * (q ^ 2 * Real.exp (-2 * q)) := by
      rw [← integral_sub (wq_int R) (h.1.const_mul (cR R))]
      refine setIntegral_congr_fun measurableSet_Ioi fun q _ => ?_
      simp only [gt]; ring
    rw [e, integral_const_mul, h.2]
    unfold cR
    norm_num
    ring
  have h := intervalIntegral.integral_interval_add_Ioi (gt_int R)
    ((gt_int R).mono_set (Ioi_subset_Ioi hr))
  linarith

/-- The integrand is continuous. -/
theorem gt_continuous (R : ℝ) : Continuous (gt R) := by
  have hc := wR_continuous R
  unfold gt; fun_prop

/-- `∫_r^∞ ≥ 0`. -/
theorem G_nonneg (R : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ∫ q in Ioi r, gt R q := by
  rcases le_or_gt (cR R) (wR R r) with h | h
  · refine setIntegral_nonneg measurableSet_Ioi fun q hq => ?_
    have := wR_mono R (le_of_lt hq)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (by linarith)
  · rw [gt_Ioi R hr, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hr fun q hq => ?_
    have := wR_mono R hq.2
    rw [gt, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (by linarith)

/-- `τ_R' ≥ 0`. -/
theorem tau1_nonneg (R : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tau1 R r := by
  have h := G_nonneg R hr
  unfold gt at h
  unfold tau1
  exact mul_nonneg (by positivity) h

/-- `τ_R ≥ 0` everywhere. -/
theorem tau_nonneg (R : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tau R r :=
  intervalIntegral.integral_nonneg hr fun _ hq => tau1_nonneg R hq.1

/-- `τ_R' = 2 r^(-2) e^(2r) G(r)`. -/
theorem tau1_G (R r : ℝ) :
    tau1 R r = 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * ∫ q in Ioi r, gt R q := rfl

/-- The large-`r` bound. -/
theorem tau1_le_far (R : ℝ) {r : ℝ} (hr : 0 < r) : tau1 R r ≤ 1 + 1 / r + 1 / (2 * r ^ 2) := by
  have h := sq_exp_two r
  have hG : ∫ q in Ioi r, gt R q ≤ ∫ q in Ioi r, q ^ 2 * Real.exp (-2 * q) := by
    refine setIntegral_mono_on ((gt_int R).mono_set (Ioi_subset_Ioi hr.le)) h.1
      measurableSet_Ioi fun q _ => ?_
    have h1 := (wR_mem R q).2
    have h2 := (cR_mem R).1
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  rw [h.2] at hG
  have e : 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * ((r ^ 2 / 2 + r / 2 + 1 / 4) * Real.exp (-2 * r))
      = 1 + 1 / r + 1 / (2 * r ^ 2) := by
    rw [neg_mul, Real.exp_neg]
    field_simp
    ring
  rw [tau1_G, ← e]
  exact mul_le_mul_of_nonneg_left hG (by positivity)

/-- The small-`r` bound. -/
theorem tau1_le_near {R : ℝ} (hR : 10 ≤ R) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : tau1 R r ≤ 1 := by
  obtain ⟨c0', c1⟩ := cR_mem R
  have hc : cR R ≤ 1 / 100 := by
    have h1 : Real.exp (-R) ≤ Real.exp (-10) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1024 : ℝ) ≤ Real.exp 10 := by
      have : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
      rw [← Real.exp_natCast_mul] at this
      norm_num at this ⊢
      exact this
    have h3 : Real.exp (-10) ≤ 1 / 1024 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    linarith
  have hG : ∫ q in Ioi r, gt R q ≤ cR R * r ^ 3 / 3 := by
    rw [gt_Ioi R hr.le, ← intervalIntegral.integral_neg]
    have h : (∫ q in (0 : ℝ)..r, -gt R q) ≤ ∫ q in (0 : ℝ)..r, cR R * q ^ 2 := by
      refine intervalIntegral.integral_mono_on hr.le ((gt_continuous R).neg.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _) fun q hq => ?_
      have w0 := (wR_mem R q).1
      have he : Real.exp (-2 * q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hq.1])
      have h1 : q ^ 2 * Real.exp (-2 * q) ≤ q ^ 2 := mul_le_of_le_one_right (sq_nonneg _) he
      have h2 : 0 ≤ q ^ 2 * Real.exp (-2 * q) := by positivity
      calc -gt R q = q ^ 2 * Real.exp (-2 * q) * (cR R - wR R q) := by unfold gt; ring
        _ ≤ q ^ 2 * Real.exp (-2 * q) * cR R := mul_le_mul_of_nonneg_left (by linarith) h2
        _ ≤ q ^ 2 * cR R := mul_le_mul_of_nonneg_right h1 c0'
        _ = cR R * q ^ 2 := mul_comm _ _
    rw [intervalIntegral.integral_const_mul, integral_pow] at h
    norm_num at h ⊢
    linarith
  have he : Real.exp (2 * r) ≤ 9 := by
    have h1 : Real.exp (2 * r) ≤ Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have := mul_le_mul h2 h2 (Real.exp_pos 1).le (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have h := mul_le_mul_of_nonneg_left hG
    (show 0 ≤ 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) by positivity)
  have e : 2 * (r ^ 2)⁻¹ * Real.exp (2 * r) * (cR R * r ^ 3 / 3)
      = 2 / 3 * (Real.exp (2 * r) * cR R * r) := by field_simp
  have h4 : Real.exp (2 * r) * cR R * r ≤ 9 * (1 / 100) * 1 :=
    mul_le_mul (mul_le_mul he hc c0' (by norm_num)) hr1 hr.le (by norm_num)
  rw [tau1_G]
  linarith

/-- `τ_R'` is integrable near the origin. -/
theorem tau1_int {R : ℝ} (hR : 10 ≤ R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (tau1 R) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hc : ContinuousOn (tau1 R) (Ioc s t) := by
    have h : ContinuousOn (fun r => 2 * (r ^ 2)⁻¹ * Real.exp (2 * r)
        * -∫ q in (0 : ℝ)..r, gt R q) (Ioc s t) := by
      have hi : Continuous fun r => ∫ q in (0 : ℝ)..r, gt R q :=
        intervalIntegral.continuous_primitive
          (fun _ _ => (gt_continuous R).intervalIntegrable _ _) 0
      refine ((continuousOn_const.mul (ContinuousOn.inv₀ (continuous_pow 2).continuousOn
        fun r hr => ?_)).mul (by fun_prop)).mul hi.neg.continuousOn
      have : 0 < r := lt_of_le_of_lt hs hr.1
      positivity
    refine h.congr fun r hr => ?_
    rw [tau1_G, gt_Ioi R (lt_of_le_of_lt hs hr.1).le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hc.aestronglyMeasurable measurableSet_Ioc) 3 ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
  have r0 : 0 < r := lt_of_le_of_lt hs hr.1
  rw [Real.norm_of_nonneg (tau1_nonneg R r0.le)]
  rcases le_or_gt r 1 with h | h
  · linarith [tau1_le_near hR r0 h]
  · have h1 := tau1_le_far R r0
    have h2 : 1 / r ≤ 1 := by rw [div_le_one r0]; exact h.le
    have h3 : 1 / (2 * r ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith

/-- `τ_R(r) ≤ r + log (max 1 r) + 1`. -/
theorem tau_le {R : ℝ} (hR : 10 ≤ R) {r : ℝ} (hr : 0 ≤ r) :
    tau R r ≤ r + Real.log (max 1 r) + 1 := by
  have near : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → tau R s ≤ s := by
    intro s s0 s1
    have h : (∫ q in (0 : ℝ)..s, tau1 R q) ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo s0 (tau1_int hR le_rfl s0)
        intervalIntegrable_const fun q hq => ?_
      exact tau1_le_near hR hq.1 (hq.2.le.trans s1)
    simpa [tau] using h
  rcases le_or_gt r 1 with h1 | h1
  · rw [max_eq_left h1, Real.log_one]
    linarith [near r hr h1]
  rw [max_eq_right h1.le]
  set F : ℝ → ℝ := fun q => q + Real.log q - 1 / 2 * q⁻¹ with hF
  have pos : ∀ q ∈ uIcc 1 r, 0 < q := by
    intro q hq
    rw [uIcc_of_le h1.le] at hq
    linarith [hq.1]
  have hd : ∀ q ∈ uIcc 1 r, HasDerivAt F (1 + 1 / q + 1 / (2 * q ^ 2)) q := by
    intro q hq
    have q0 := (pos q hq).ne'
    refine (((hasDerivAt_id q).add (Real.hasDerivAt_log q0)).sub
      ((hasDerivAt_inv q0).const_mul (1 / 2))).congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun q : ℝ => 1 + 1 / q + 1 / (2 * q ^ 2)) volume 1 r := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.add (continuousOn_const.div continuousOn_id
      fun q hq => (pos q hq).ne')).add (continuousOn_const.div
      (continuous_const.mul (continuous_pow 2)).continuousOn fun q hq => ?_)
    exact (mul_pos two_pos (pow_pos (pos q hq) 2)).ne'
  have h2 : (∫ q in (1 : ℝ)..r, tau1 R q) ≤ F r - F 1 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    refine intervalIntegral.integral_mono_on h1.le (tau1_int hR zero_le_one h1.le) hint
      fun q hq => ?_
    exact tau1_le_far R (by linarith [hq.1])
  have h3 : tau R r = tau R 1 + ∫ q in (1 : ℝ)..r, tau1 R q :=
    (intervalIntegral.integral_add_adjacent_intervals (tau1_int hR le_rfl zero_le_one)
      (tau1_int hR zero_le_one h1.le)).symm
  have h4 := near 1 zero_le_one le_rfl
  have h5 : 0 ≤ r⁻¹ := inv_nonneg.2 hr
  simp only [hF, Real.log_one, inv_one] at h2
  linarith

/-- Beyond `R` the function `τ_R` grows with slope at least `1 - c_R`. -/
theorem tau_ge {R : ℝ} (hR : 10 ≤ R) {r : ℝ} (hr : R ≤ r) (hc1 : cR R ≤ 1) :
    (1 - cR R) * (r - R) ≤ tau R r := by
  have R0' : 0 ≤ R := by linarith
  have slope : ∀ q ∈ Icc R r, 1 - cR R ≤ tau1 R q := by
    intro q hq
    have q0 : 0 < q := by linarith [hq.1]
    have h := sq_exp_two q
    have hG : ∫ s in Ioi q, gt R s = (1 - cR R) * ∫ s in Ioi q, s ^ 2 * Real.exp (-2 * s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : q < s) => ?_
      have : wR R s = 1 := by
        unfold wR
        exact min_eq_left (Real.one_le_exp (by linarith [hq.1]))
      simp only [gt, this]; ring
    have e : tau1 R q = (1 - cR R) * (1 + 1 / q + 1 / (2 * q ^ 2)) := by
      rw [tau1_G, hG, h.2, neg_mul, Real.exp_neg]
      field_simp
      ring
    rw [e]
    have h1 : (0 : ℝ) ≤ 1 / q := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (2 * q ^ 2) := by positivity
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h3 : tau R r = tau R R + ∫ q in R..r, tau1 R q :=
    (intervalIntegral.integral_add_adjacent_intervals (tau1_int hR le_rfl R0')
      (tau1_int hR R0' hr)).symm
  have h4 : (∫ _ in R..r, (1 - cR R)) ≤ ∫ q in R..r, tau1 R q :=
    intervalIntegral.integral_mono_on hr intervalIntegrable_const (tau1_int hR R0' hr) slope
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h4
  linarith [tau_nonneg R R0']

/-- The facts on `τ_R` that the covering lemma uses. -/
theorem tau_facts (a R r : ℝ) (ha : 1000 ≤ a) (hR : 10 ≤ R) (hr : 0 ≤ r) (hra : r ≤ 2 * a) :
    0 ≤ tau R r ∧ tau R r ≤ r + Real.log a + 2 ∧ (R = 3 * Real.log a → r - R - 1 ≤ tau R r) := by
  have ha0 : 0 < a := by linarith
  refine ⟨tau_nonneg R hr, ?_, fun hR3 => ?_⟩
  · have h1 := tau_le hR hr
    have h2 : Real.log (max 1 r) ≤ Real.log (2 * a) :=
      Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
        (max_le (by linarith) hra)
    rw [Real.log_mul two_ne_zero ha0.ne'] at h2
    have := Real.log_le_sub_one_of_pos two_pos
    linarith
  · rcases le_or_gt R r with h | h
    swap
    · linarith [tau_nonneg R hr]
    have he : Real.exp (-R) = a⁻¹ ^ 3 := by
      rw [hR3, Real.exp_neg, inv_pow]
      congr 1
      rw [show (3 : ℝ) * Real.log a = (3 : ℕ) * Real.log a by norm_num, Real.exp_natCast_mul,
        Real.exp_log ha0]
    have c1 := (cR_mem R).2
    rw [he] at c1
    have h16 : 8 * a⁻¹ ^ 3 * (2 * a) ≤ 1 := by
      have h4 : 8 * a⁻¹ ^ 3 * (2 * a) = 16 / a ^ 2 := by field_simp; ring
      rw [h4, div_le_one (by positivity)]; nlinarith
    have hsmall : cR R * (r - R) ≤ 1 :=
      (mul_le_mul c1 (by linarith) (by linarith) (by positivity)).trans h16
    have hc1 : cR R ≤ 1 := by
      have : 8 * a⁻¹ ^ 3 ≤ 8 * a⁻¹ ^ 3 * (2 * a) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have := tau_ge hR h hc1
    nlinarith

end Chan
end Results.Exchange
