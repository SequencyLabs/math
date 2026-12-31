import Results.Exchange.Integral.Reduce

/-! Package B22: the drift of the main function and the explicit integral (section 10). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- `D Φ = (2 + O(a^(-1/2))) Φ` on `M_δ`. -/
theorem main_drift (hn : n = 2 ∨ n = 3) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) : ∃ A : ℝ,
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q → ∀ x ∈ Mdel C a p q d,
      x ∉ sing C → ContDiffAt ℝ 2 (Phi C a p q) x ∧
      |inner ℝ (ax C a p q) (gradi q (Phi C a p q) x - gradi p (Phi C a p q) x)
        - 2 * Phi C a p q x| ≤ A / √a * Phi C a p q x :=
  Integral.drift_main hd hd'

/-- The two forms of the constant. -/
theorem exchangeConst_eq : exchangeConst = 32 * √Real.pi *
    ∫ l in (0 : ℝ)..1 / 2, l ^ (3 / 2 : ℝ) * √(1 - l) * Real.exp (-2 * l) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2)
    (fun x : ℝ => Real.exp (-x) * x ^ (3 / 2 : ℝ) * √(2 - x)) (two_ne_zero)
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) * √2 = 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; norm_num
  have h3 : ∫ l in (0 : ℝ)..1 / 2, Real.exp (-(2 * l)) * (2 * l) ^ (3 / 2 : ℝ) * √(2 - 2 * l)
      = 4 * ∫ l in (0 : ℝ)..1 / 2, l ^ (3 / 2 : ℝ) * √(1 - l) * Real.exp (-2 * l) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun l hl => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hl
    have e1 : √(2 - 2 * l) = √2 * √(1 - l) := by
      rw [← Real.sqrt_mul (by norm_num)]; ring_nf
    simp only [Real.mul_rpow two_pos.le hl.1, e1, neg_mul]
    linear_combination (Real.exp (-(2 * l)) * l ^ (3 / 2 : ℝ) * √(1 - l)) * h2
  rw [h3] at h
  norm_num at h
  rw [exchangeConst]
  simp only [neg_mul]
  linear_combination (-(8 : ℝ) * √Real.pi) * h

/-- Section 10, the explicit integral. -/
theorem main_integral (hn : n = 2 ∨ n = 3) {ζ : ℝ → ℝ} (hζ : IsStep ζ) (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ p q, p ≠ q → |2 * (∫ x in Mdel C a p q d, deriv ζ (slab C a p q x) * Phi C a p q x
        * Phi C a p q (x ∘ Equiv.swap p q)) - exchangeConst / 2 * exchangeScale a|
      ≤ ε * exchangeScale a := by
  have hc : Continuous (deriv ζ) := hζ.1.continuous_deriv (by simp)
  -- the limit for fixed `d`
  set V : ℝ → ℝ := fun d => 2 * (Integral.kap d ^ (n - 2)
    * ((Real.pi ^ 2)⁻¹ * ∫ z, (Integral.boxK d).indicator Integral.gl z)) with hV
  -- its limit as `d → 0`
  have hlim : Tendsto V (𝓝[>] 0) (𝓝 (exchangeConst / 2)) := by
    have h := ((Integral.tendsto_kap.pow (n - 2)).mul
      (Integral.tendsto_box.const_mul (Real.pi ^ 2)⁻¹)).const_mul 2
    rw [one_pow, one_mul, Integral.limit_value] at h
    have e : 16 * √Real.pi * ∫ l in (0 : ℝ)..1 / 2,
        l ^ (3 / 2 : ℝ) * √(1 - l) * Real.exp (-2 * l) = exchangeConst / 2 := by
      rw [exchangeConst_eq]; ring
    rwa [e] at h
  have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), |V d - exchangeConst / 2| < ε / 2 ∧ d < 1 / 4 := by
    refine Filter.Eventually.and ?_
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))
    have := (Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε)
    simpa only [Real.dist_eq] using this
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  refine ⟨u, hu, fun d hd hdu => ?_⟩
  obtain ⟨hVd, hd'⟩ := hsub ⟨hd, hdu⟩
  have h2 : Tendsto (fun a => 2 * (Integral.kap d ^ (n - 2)
      * (√a * Real.exp (2 * a) * ∫ u, (Integral.box d).indicator
        (Integral.pairK (deriv ζ) a) u))) atTop (𝓝 (V d)) := by
    have h := ((Integral.tendsto_box_integral hc hd hd').const_mul
      (Integral.kap d ^ (n - 2))).const_mul 2
    rwa [Integral.integral_Llim hζ] at h
  filter_upwards [(Metric.tendsto_nhds.1 h2) (ε / 2) (half_pos hε),
    Integral.params d (2 / d) hd] with a ha hp C hC p q hpq
  obtain ⟨ha0, hR5, hR4, -, -, -, haA⟩ := hp
  have hda : 2 ≤ d * a := by
    have := mul_le_mul_of_nonneg_left haA hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at this
  rw [Integral.integral_Mdel hd ha0 (by linarith) (by linarith) hda hC hpq]
  rw [Real.dist_eq] at ha
  set I := ∫ u, (Integral.box d).indicator (Integral.pairK (deriv ζ) a) u with hI
  set K := Integral.kap d ^ (n - 2) with hK
  have hs : 0 < exchangeScale a := exchangeScale_pos ha0
  have e : 2 * (a ^ 3 * I * K) = exchangeScale a * (2 * (K * (√a * Real.exp (2 * a) * I))) := by
    have h3 : a ^ (5 / 2 : ℝ) * √a = a ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha0,
        show (5 / 2 : ℝ) + 1 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4 : Real.exp (-2 * a) * Real.exp (2 * a) = 1 := by
      rw [← Real.exp_add, show -2 * a + 2 * a = 0 by ring, Real.exp_zero]
    rw [exchangeScale, ← h3]
    linear_combination (-(2 * a ^ (5 / 2 : ℝ) * √a * I * K)) * h4
  have e2 : 2 * (a ^ 3 * I * K) - exchangeConst / 2 * exchangeScale a
      = exchangeScale a * (2 * (K * (√a * Real.exp (2 * a) * I)) - exchangeConst / 2) := by
    rw [e]; ring
  rw [e2, abs_mul, abs_of_pos hs, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  have t := abs_sub_le (2 * (K * (√a * Real.exp (2 * a) * I))) (V d) (exchangeConst / 2)
  linarith

end Results.Exchange
