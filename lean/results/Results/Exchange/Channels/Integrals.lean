import Results.Exchange.Channels.Basic
import Results.Exchange.Imports

/-! The integrals `k_e` and `κ_l` of the channels (part of package B14). -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory

namespace Results.Exchange
namespace Chan

/-- The step `σ` is continuous. -/
theorem sig_continuous : Continuous sig := by
  have h : sig = fun t => (max 0 (min t 1)) ^ 3 *
      (10 - 15 * max 0 (min t 1) + 6 * (max 0 (min t 1)) ^ 2) := by
    funext t
    unfold sig
    split_ifs with h0 h1
    · rw [min_eq_left (by linarith), max_eq_left h0]; ring
    · rw [min_eq_right h1, max_eq_right zero_le_one]; ring
    · push Not at h0 h1
      rw [min_eq_left h1.le, max_eq_right h0.le]
  rw [h]
  fun_prop

/-- `k_e ≥ 0`. -/
theorem ke_nonneg {c : Ch} {a T : ℝ} (ha : 0 ≤ a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) (hT : 0 ≤ T) :
    0 ≤ ke c a T := by
  refine intervalIntegral.integral_nonneg hT fun t _ => ?_
  have := (sig_mem ((t + R0 a - a + 3 * mm a) / mm a)).1
  unfold ke1
  positivity

/-- (6.5): `k_e` is bounded up to `r = a + 2m`. -/
theorem ke_le {c : Ch} {a T : ℝ} (ha : 0 < a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) (hm : 4 ≤ mm a)
    (hT : 0 ≤ T) (hTa : T ≤ 2 * a) (hTm : T + R0 a ≤ a + 2 * mm a) :
    ke c a T ≤ 2 * c.C1 + 6 * c.C3 := by
  obtain ⟨m, hmm⟩ : ∃ m, m = mm a := ⟨_, rfl⟩
  obtain ⟨R, hRR⟩ : ∃ R, R = R0 a := ⟨_, rfl⟩
  rw [← hmm] at hm hTm
  rw [← hRR] at hTm
  rw [show ke c a T = ∫ t in (0 : ℝ)..T, (c.C1 / a + c.C3 / (m ^ 2 + (a - (t + R)) ^ 2)
      + c.C3 * sig ((t + R - a + 3 * m) / m) / √(m ^ 2 + max (t + R - a) 0 ^ 2)) by
    rw [hmm, hRR]; rfl]
  have hm0 : 0 < m := by linarith
  set f2 : ℝ → ℝ := fun t => c.C3 / (m ^ 2 + (a - (t + R)) ^ 2) with hf2
  set f3 : ℝ → ℝ := fun t => c.C3 * sig ((t + R - a + 3 * m) / m)
    / √(m ^ 2 + max (t + R - a) 0 ^ 2) with hf3
  have cd : Continuous fun t : ℝ => m ^ 2 + (a - (t + R)) ^ 2 :=
    continuous_const.add ((continuous_const.sub (continuous_id.add continuous_const)).pow 2)
  have c2 : Continuous f2 := continuous_const.div cd fun t =>
    (add_pos_of_pos_of_nonneg (pow_pos hm0 2) (sq_nonneg _)).ne'
  have c3 : Continuous f3 := by
    have cn : Continuous fun t : ℝ => (t + R - a + 3 * m) / m :=
      (((continuous_id.add continuous_const).sub continuous_const).add
        continuous_const).div_const _
    have cq : Continuous fun t : ℝ => √(m ^ 2 + max (t + R - a) 0 ^ 2) :=
      (continuous_const.add ((((continuous_id.add continuous_const).sub continuous_const).max
        continuous_const).pow 2)).sqrt
    exact (continuous_const.mul (sig_continuous.comp cn)).div cq fun t =>
      (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hm0 2) (sq_nonneg _))).ne'
  have hsum : (∫ t in (0 : ℝ)..T, (c.C1 / a + f2 t + f3 t))
      = (∫ _ in (0 : ℝ)..T, c.C1 / a) + (∫ t in (0 : ℝ)..T, f2 t)
        + ∫ t in (0 : ℝ)..T, f3 t := by
    rw [← intervalIntegral.integral_add intervalIntegrable_const (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add
        (intervalIntegrable_const.add (c2.intervalIntegrable _ _)) (c3.intervalIntegrable _ _)]
  have b1 : (∫ _ in (0 : ℝ)..T, c.C1 / a) ≤ 2 * c.C1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have : T * (c.C1 / a) ≤ 2 * a * (c.C1 / a) :=
      mul_le_mul_of_nonneg_right hTa (by positivity)
    have h4 : 2 * a * (c.C1 / a) = 2 * c.C1 := by field_simp
    linarith
  have b2 : (∫ t in (0 : ℝ)..T, f2 t) ≤ c.C3 := by
    set F : ℝ → ℝ := fun t => c.C3 / m * Real.arctan ((t + R - a) / m) with hF
    have hd : ∀ t : ℝ, HasDerivAt F (f2 t) t := by
      intro t
      have h := ((((hasDerivAt_id t).add_const (R)).sub_const a).div_const m).arctan
      have h' := h.const_mul (c.C3 / m)
      refine h'.congr_deriv ?_
      have hp : 0 < m ^ 2 + (a - (t + R)) ^ 2 := by positivity
      have hp' : 0 < 1 + ((t + R - a) / m) ^ 2 := by positivity
      have : 1 + ((t + R - a) / m) ^ 2 = (m ^ 2 + (a - (t + R)) ^ 2) / m ^ 2 := by
        field_simp; ring
      simp only [hf2, id_eq]
      rw [this]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (c2.intervalIntegrable _ _)]
    have u := Real.arctan_lt_pi_div_two ((T + R - a) / m)
    have l := Real.neg_pi_div_two_lt_arctan ((0 + R - a) / m)
    have hpi := Real.pi_le_four
    have h4 : c.C3 / m * (Real.arctan ((T + R - a) / m) - Real.arctan ((0 + R - a) / m))
        ≤ c.C3 / m * m := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : c.C3 / m * m = c.C3 := by field_simp
    simp only [hF]
    rw [← mul_sub]
    linarith
  have b3 : (∫ t in (0 : ℝ)..T, f3 t) ≤ 5 * c.C3 := by
    set T0 := a - 3 * m - R with hT0
    set d := max 0 (min T T0) with hd
    have d0 : 0 ≤ d := le_max_left _ _
    have dT : d ≤ T := max_le hT (min_le_left _ _)
    have z : (∫ t in (0 : ℝ)..d, f3 t) = 0 := by
      rcases d0.eq_or_lt with h | h
      · rw [← h, intervalIntegral.integral_same]
      have hdT0 : d ≤ T0 := by
        rcases le_max_iff.1 (le_refl d) with q | q
        · linarith
        · exact q.trans (min_le_right _ _)
      have : Set.EqOn f3 (fun _ => 0) (Set.uIcc 0 d) := by
        intro t ht
        rw [Set.uIcc_of_le d0] at ht
        have : (t + R - a + 3 * m) / m ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by have := ht.2.trans hdT0; rw [hT0] at this; linarith)
            hm0.le
        simp [hf3, sig_of_nonpos this]
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
    have w : (∫ t in d..T, f3 t) ≤ ∫ _ in d..T, c.C3 / m := by
      refine intervalIntegral.integral_mono_on dT (c3.intervalIntegrable _ _)
        intervalIntegrable_const fun t _ => ?_
      obtain ⟨s0, s1⟩ := sig_mem ((t + R - a + 3 * m) / m)
      have hsq : m ≤ √(m ^ 2 + max (t + R - a) 0 ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      exact div_le_div₀ h3 (mul_le_of_le_one_right h3 s1) hm0 hsq
    have len : T - d ≤ 5 * m := by
      have h1d : min T T0 ≤ d := le_max_right _ _
      rcases le_total T T0 with q | q
      · rw [min_eq_left q] at h1d; linarith
      · rw [min_eq_right q] at h1d; rw [hT0] at h1d; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (c3.intervalIntegrable 0 d)
      (c3.intervalIntegrable d T), z, zero_add]
    refine w.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h4 : (T - d) * (c.C3 / m) ≤ 5 * m * (c.C3 / m) :=
      mul_le_mul_of_nonneg_right len (by positivity)
    have h5 : 5 * m * (c.C3 / m) = 5 * c.C3 := by field_simp
    linarith
  rw [hsum]; linarith

/-- `arsinh x ≤ log a` if `2x + 1 ≤ a`. -/
theorem arsinh_le_log {x a : ℝ} (hx : 0 ≤ x) (h : 2 * x + 1 ≤ a) : Real.arsinh x ≤ Real.log a := by
  unfold Real.arsinh
  have h1 : √(1 + x ^ 2) ≤ 1 + x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have h2 : 0 ≤ √(1 + x ^ 2) := Real.sqrt_nonneg _
  have h3 : 1 ≤ √(1 + x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact Real.log_le_log (by linarith) (by linarith)

/-- `κ_l` is between `0` and a multiple of `log a`. -/
theorem kl_bounds {a T : ℝ} (ha : 16 ≤ a) (hm : 8 ≤ mm a) (hR : 3 ≤ R0 a) (hRa : R0 a ≤ a)
    (hT : 0 ≤ T) (hTa : T ≤ 2 * a) :
    0 ≤ (∫ t in (0 : ℝ)..T, kl1 a t) ∧
      (∫ t in (0 : ℝ)..T, kl1 a t) ≤ 1500 * c0 * Real.log a := by
  obtain ⟨m, hmm⟩ : ∃ m, m = mm a := ⟨_, rfl⟩
  obtain ⟨R, hRR⟩ : ∃ R, R = R0 a := ⟨_, rfl⟩
  rw [← hmm] at hm
  rw [← hRR] at hR hRa
  have hkl : kl1 a = fun t => 500 * c0 * (1 / (t + R) + 1 / √(m ^ 2 + (t + R - a) ^ 2)) := by
    funext t; rw [hmm, hRR]; rfl
  rw [hkl]
  have hm0 : 0 < m := by linarith
  have hc : (0 : ℝ) ≤ 500 * c0 := by unfold c0; norm_num
  have pos : ∀ t ∈ Set.uIcc 0 T, 0 < t + R := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    linarith [ht.1]
  constructor
  · refine intervalIntegral.integral_nonneg hT fun t ht => ?_
    have := pos t (Set.uIcc_of_le hT ▸ ht)
    refine mul_nonneg hc (add_nonneg (by positivity) (by positivity))
  set F : ℝ → ℝ := fun t => 500 * c0 * (Real.log (t + R) + Real.arsinh ((t + R - a) / m))
    with hF
  have hd : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt F (500 * c0 * (1 / (t + R) + 1 / √(m ^ 2 + (t + R - a) ^ 2))) t := by
    intro t ht
    have p := pos t ht
    have h1 := ((hasDerivAt_id t).add_const (R)).log p.ne'
    have h2 := (((hasDerivAt_id t).add_const (R)).sub_const a).div_const m |>.arsinh
    refine ((h1.add h2).const_mul (500 * c0)).congr_deriv ?_
    have e : √(m ^ 2 + (t + R - a) ^ 2) = m * √(1 + ((t + R - a) / m) ^ 2) := by
      have : m ^ 2 + (t + R - a) ^ 2 = m ^ 2 * (1 + ((t + R - a) / m) ^ 2) := by
        field_simp
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm0.le]
    have hs : 0 < √(1 + ((t + R - a) / m) ^ 2) := by positivity
    rw [e]
    simp only [id_eq, smul_eq_mul]
    field_simp
  have hint : IntervalIntegrable
      (fun t => 500 * c0 * (1 / (t + R) + 1 / √(m ^ 2 + (t + R - a) ^ 2))) volume 0 T := by
    have c1 : Continuous fun t : ℝ => t + R := continuous_id.add continuous_const
    have cq : Continuous fun t : ℝ => √(m ^ 2 + (t + R - a) ^ 2) :=
      (continuous_const.add ((c1.sub continuous_const).pow 2)).sqrt
    have cq' : Continuous fun t : ℝ => 1 / √(m ^ 2 + (t + R - a) ^ 2) :=
      continuous_const.div cq fun t =>
        (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hm0 2) (sq_nonneg _))).ne'
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.add ?_ cq'.continuousOn)
    exact continuousOn_const.div c1.continuousOn fun t ht => (pos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have l1 : Real.log (T + R) - Real.log (0 + R) ≤ Real.log a := by
    rw [zero_add, ← Real.log_div (by linarith) (by linarith)]
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hx : 0 ≤ 2 * a / m := div_nonneg (by linarith) hm0.le
  have hxa : 2 * (2 * a / m) + 1 ≤ a := by
    have : 2 * a / m ≤ a / 4 := by
      rw [div_le_iff₀ hm0]; nlinarith
    linarith
  have l2 : Real.arsinh ((T + R - a) / m) ≤ Real.log a := by
    refine le_trans (Real.arsinh_le_arsinh.2 ?_) (arsinh_le_log hx hxa)
    exact div_le_div_of_nonneg_right (by linarith) hm0.le
  have l3 : -Real.log a ≤ Real.arsinh ((0 + R - a) / m) := by
    have : -(2 * a / m) ≤ (0 + R - a) / m := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hm0.le
    have h := Real.arsinh_le_arsinh.2 this
    rw [Real.arsinh_neg] at h
    linarith [arsinh_le_log hx hxa]
  have h4 : 500 * c0 * (Real.log (T + R) + Real.arsinh ((T + R - a) / m)
      - (Real.log (0 + R) + Real.arsinh ((0 + R - a) / m)))
      ≤ 500 * c0 * (3 * Real.log a) := mul_le_mul_of_nonneg_left (by linarith) hc
  simp only [hF]
  rw [← mul_sub]
  linarith

end Chan
end Results.Exchange
