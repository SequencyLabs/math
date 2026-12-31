import Results.Exchange.Residence.Tau
import Results.Exchange.Calculus

/-! Package B8: the residence function `τ_R`, its size, and the gain lemma. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set D69N
open scoped ContDiff

namespace Results.Exchange

open Residence

/-- The corrected size of `τ_R` (READ-4, section 2). -/
theorem tau_size : ∃ A : ℝ, ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧
    -cR R * max (r - R) 0 - A ≤ tau R r - max (r - R) 0 ∧
    tau R r - max (r - R) 0 ≤ A + Real.log (max 1 (r / R)) ∧
    (r ≤ R → tau R r ≤ 40 * Real.exp (r - R)) := by
  refine ⟨41, fun R r hR hr => ?_⟩
  have nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ tau R s := fun s hs =>
    intervalIntegral.integral_nonneg hs fun q hq => tau1_nonneg R hq.1
  have near : ∀ s : ℝ, 0 ≤ s → tau R s ≤ 40 * Real.exp (s - R) := by
    intro s hs
    have h : tau R s ≤ ∫ q in (0 : ℝ)..s, 40 * Real.exp (q - R) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hs (int_tau1 hR hs)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun q hq => ?_
      have h1 := (tau1_bounds hR hq.1).2
      linarith [w_le_exp R q]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun q => Real.exp q), integral_exp] at h
    linarith [Real.exp_pos (0 - R)]
  refine ⟨nonneg r hr, ?_⟩
  have hR0 : 0 < R := by linarith
  have hc := cR_bounds hR
  have hc1 : cR R ≤ 1 := by
    have h1 : Real.exp (-R) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := Real.add_one_le_exp R
      have h2 := Real.quadratic_le_exp_of_nonneg hR0.le
      nlinarith
    linarith [hc.2]
  have h40 : ∀ s : ℝ, 0 ≤ s → s ≤ R → tau R s ≤ 40 := by
    intro s hs hsR
    have h1 : Real.exp (s - R) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [near s hs]
  rcases le_total r R with h | h
  · have hm : max (r - R) 0 = 0 := max_eq_right (by linarith)
    have hm1 : max 1 (r / R) = 1 := max_eq_left ((div_le_one hR0).2 h)
    rw [hm, hm1, Real.log_one]
    refine ⟨?_, ?_, fun _ => near r hr⟩
    · linarith [nonneg r hr]
    · linarith [h40 r hr h]
  · have hm : max (r - R) 0 = r - R := max_eq_left (by linarith)
    have hm1 : max 1 (r / R) = r / R := max_eq_right ((one_le_div hR0).2 h)
    have hr0 : 0 < r := by linarith
    have hint : ∫ q in R..r, tau1 R q
        = (1 - cR R) * ((r + Real.log r - 1 / (2 * r)) - (R + Real.log R - 1 / (2 * R))) := by
      have hd : ∀ q ∈ uIcc R r, HasDerivAt (fun q => q + Real.log q - 1 / 2 * q⁻¹)
          (1 + 1 / q + 1 / (2 * q ^ 2)) q := by
        intro q hq
        rw [uIcc_of_le h] at hq
        have hq0 : q ≠ 0 := (show 0 < q by linarith [hq.1]).ne'
        have := ((hasDerivAt_id q).add (Real.hasDerivAt_log hq0)).sub
          ((hasDerivAt_inv hq0).const_mul (1 / 2 : ℝ))
        refine this.congr_deriv ?_
        field_simp
        ring
      have hi : IntervalIntegrable (fun q : ℝ => 1 + 1 / q + 1 / (2 * q ^ 2)) volume R r := by
        refine ContinuousOn.intervalIntegrable fun q hq => ?_
        rw [uIcc_of_le h] at hq
        have hq0 : q ≠ 0 := (show 0 < q by linarith [hq.1]).ne'
        refine ContinuousAt.continuousWithinAt ?_
        have h2 : ContinuousAt (fun q : ℝ => 2 * q ^ 2) q :=
          continuousAt_const.mul (continuousAt_id.pow 2)
        exact (continuousAt_const.add (continuousAt_const.div continuousAt_id hq0)).add
          (continuousAt_const.div h2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq0)))
      have e : ∫ q in R..r, tau1 R q
          = ∫ q in R..r, (1 - cR R) * (1 + 1 / q + 1 / (2 * q ^ 2)) := by
        refine intervalIntegral.integral_congr fun q hq => ?_
        rw [uIcc_of_le h] at hq
        exact tau1_eq hR hq.1
      rw [e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      ring
    have hsplit : tau R r = tau R R + ∫ q in R..r, tau1 R q := by
      have h1 := int_tau1 hR hR0.le
      have h2 := int_tau1 hR hr
      exact (intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h2)).symm
    set L := Real.log (r / R) with hL
    set d := 1 / (2 * R) - 1 / (2 * r) with hd
    have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_div hR0).2 h)
    have hd0 : 0 ≤ d := by
      have : 1 / (2 * r) ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hd1 : d ≤ 1 := by
      have h1 : 1 / (2 * R) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : 0 ≤ 1 / (2 * r) := by positivity
      linarith
    have key : tau R r - (r - R) = tau R R - cR R * (r - R) + (1 - cR R) * (L + d) := by
      rw [hsplit, hint, hL, hd, Real.log_div hr0.ne' hR0.ne']
      ring
    have p1 : 0 ≤ (1 - cR R) * (L + d) := mul_nonneg (by linarith) (by linarith)
    have p2 : (1 - cR R) * (L + d) ≤ L + d :=
      mul_le_of_le_one_left (by linarith) (by linarith [hc.1])
    have p3 : 0 ≤ cR R * (r - R) := mul_nonneg hc.1.le (by linarith)
    have t0 := nonneg R hR0.le
    have t1 := h40 R hR0.le le_rfl
    rw [hm, hm1, ← hL, key]
    refine ⟨by linarith, by linarith, fun hrR => ?_⟩
    have : r = R := le_antisymm hrR h
    rw [this]
    exact near R hR0.le

/-- The gain lemma, as an inequality between numbers: `k₁ = k'(τ)`, `k₂ = k''(τ)`. -/
theorem gain {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : 0 < r) {k₁ k₂ : ℝ} (h0 : 0 ≤ k₁)
    (h1 : k₁ ≤ 1 / 6400) (h2 : |k₂| ≤ k₁ / 6400) :
    3 / 4 * k₁ * wR R r - k₁ * cR R
      ≤ k₁ * (wR R r - cR R) - 1 / 2 * (k₂ + k₁ ^ 2) * tau1 R r ^ 2 ∧
    -k₁ * (wR R r - cR R) - 1 / 2 * (-k₂ + k₁ ^ 2) * tau1 R r ^ 2
      ≤ -(3 / 4) * k₁ * wR R r + k₁ * cR R := by
  obtain ⟨t0, t1⟩ := tau1_bounds hR hr
  have w0 : 0 ≤ wR R r := le_min zero_le_one (Real.exp_pos _).le
  have w1 : wR R r ≤ 1 := min_le_left _ _
  have ht : tau1 R r ^ 2 ≤ 1600 * wR R r := by nlinarith
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have h5 : k₁ ^ 2 ≤ k₁ / 6400 := by nlinarith
  have h6 : (k₂ + k₁ ^ 2) * tau1 R r ^ 2 ≤ k₁ / 3200 * (1600 * wR R r) :=
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have h7 : 0 ≤ (-k₂ + k₁ ^ 2 + k₁ / 6400) * tau1 R r ^ 2 :=
    mul_nonneg (by nlinarith [sq_nonneg k₁]) (sq_nonneg _)
  have h8 : k₁ / 6400 * tau1 R r ^ 2 ≤ k₁ / 6400 * (1600 * wR R r) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  constructor <;> nlinarith [mul_nonneg h0 w0]

namespace Residence

/-- `τ_R` is `C²` away from the origin. -/
theorem tau_contDiffAt {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (tau R) r := by
  have h1 : ContDiffOn ℝ 1 (tau1 R) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun q hq => (tau1_deriv R hq).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.2 ?_⟩
    have hc : ContinuousOn
        (fun q => 2 * tau1 R q - 2 * tau1 R q / q - 2 * (wR R q - cR R)) (Ioi 0) :=
      ((continuousOn_const.mul (cont_tau1 R)).sub
        ((continuousOn_const.mul (cont_tau1 R)).div continuousOn_id
          fun q hq => (show (0 : ℝ) < q from hq).ne')).sub
        (continuousOn_const.mul ((cont_w R).continuousOn.sub continuousOn_const))
    exact hc.congr fun q hq => (tau1_deriv R hq).deriv
  have h2 : ContDiffOn ℝ 2 (tau R) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun q hq => (tau_hasDeriv hR hq).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact h1.congr fun q hq => (tau_hasDeriv hR hq).deriv
  exact h2.contDiffAt (Ioi_mem_nhds hr)

end Residence

/-- `L3` of a function of `τ`: the form in which the gain lemma is applied. -/
theorem L3_tau {R : ℝ} (hR : 5 ≤ R) {c y : E3} (hy : y ≠ c) {k : ℝ → ℝ}
    (hk : ContDiffAt ℝ 2 k (tau R ‖y - c‖)) :
    L3 c (fun z => k (tau R ‖z - c‖)) y
      = deriv k (tau R ‖y - c‖) * (wR R ‖y - c‖ - cR R)
        - 1 / 2 * (deriv (deriv k) (tau R ‖y - c‖) + deriv k (tau R ‖y - c‖) ^ 2)
          * tau1 R ‖y - c‖ ^ 2 := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  set r := ‖y - c‖ with hrdef
  have htau := tau_contDiffAt hR hr
  have hg : ContDiffAt ℝ 2 (fun q => k (tau R q)) r := hk.comp r htau
  obtain ⟨hgrad, hlap⟩ := radial (g := fun q => k (tau R q)) hy hg
  have hev : ∀ᶠ q in 𝓝 r, deriv (fun q => k (tau R q)) q = deriv k (tau R q) * tau1 R q := by
    have h1 : ∀ᶠ q in 𝓝 r, ContDiffAt ℝ 2 k (tau R q) :=
      htau.continuousAt.eventually (hk.eventually (by simp))
    filter_upwards [h1, Ioi_mem_nhds hr] with q hq hq0
    exact ((hq.differentiableAt (by simp)).hasDerivAt.comp q (tau_hasDeriv hR hq0)).deriv
  have hd1 : deriv (fun q => k (tau R q)) r = deriv k (tau R r) * tau1 R r := hev.self_of_nhds
  have hk' : DifferentiableAt ℝ (deriv k) (tau R r) := by
    have h : ContDiffAt ℝ 1 (fun t => fderiv ℝ k t 1) (tau R r) :=
      (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h.differentiableAt (by simp)
  have hd2 : deriv (deriv (fun q => k (tau R q))) r
      = deriv (deriv k) (tau R r) * tau1 R r * tau1 R r
        + deriv k (tau R r) * (2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R)) := by
    have hev' : deriv (fun q => k (tau R q)) =ᶠ[𝓝 r] fun q => deriv k (tau R q) * tau1 R q := hev
    rw [hev'.deriv_eq]
    exact ((hk'.hasDerivAt.comp r (tau_hasDeriv hR hr)).mul (tau1_deriv R hr)).deriv
  rw [hd1] at hgrad
  rw [hd1, hd2] at hlap
  unfold L3
  rw [hgrad, hlap, ← hrdef]
  have hr' : r ≠ 0 := hr.ne'
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← hrdef]
  field_simp
  ring

end Results.Exchange
