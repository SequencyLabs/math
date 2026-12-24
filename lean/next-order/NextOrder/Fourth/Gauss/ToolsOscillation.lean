module

public import NextOrder.Fourth.DefsGauss

/-!
# Oscillatory integrals and sums for Theorem G

Finished proofs of the plan `notes/plan4/GAUSS-A.md`: the first derivative test, summation by parts
for a geometric sum, and the Fresnel integral of the resonance, which is not zero.
-/

set_option autoImplicit false

@[expose] public section

namespace NextOrder.Fourth.Gauss

section FirstDerivative

open Complex MeasureTheory Set Filter Topology

/-- First derivative test, in the form that is used for the averages over `s = 1/ħ`. -/
theorem first_derivative {α β m S V Q : ℝ} (hab : α ≤ β) {P P' P'' f f' : ℝ → ℝ}
    (hP : ∀ s ∈ Icc α β, HasDerivAt P (P' s) s) (hP' : ∀ s ∈ Icc α β, HasDerivAt P' (P'' s) s)
    (hf : ∀ s ∈ Icc α β, HasDerivAt f (f' s) s) (cP : ContinuousOn P'' (Icc α β))
    (cf : ContinuousOn f' (Icc α β)) (hm : 0 < m) (hPm : ∀ s ∈ Icc α β, m ≤ |P' s|)
    (hS : ∀ s ∈ Icc α β, |f s| ≤ S) (hV : ∀ s ∈ Icc α β, |f' s| ≤ V)
    (hQ : ∀ s ∈ Icc α β, |P'' s| ≤ Q) :
    ‖∫ s in α..β, (f s : ℂ) * cexp (I * P s)‖ ≤ 2 * S / m + (β - α) * (V / m + S * Q / m ^ 2) := by
  have cP0 : ContinuousOn P (Icc α β) := fun s hs => (hP s hs).continuousAt.continuousWithinAt
  have cP1 : ContinuousOn P' (Icc α β) := fun s hs => (hP' s hs).continuousAt.continuousWithinAt
  have cf0 : ContinuousOn f (Icc α β) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have hne (s : ℝ) (hs : s ∈ Icc α β) : P' s ≠ 0 := abs_pos.1 (hm.trans_le (hPm s hs))
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS α ⟨le_rfl, hab⟩)
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ α ⟨le_rfl, hab⟩)
  let u : ℝ → ℂ := fun s => ((f s / P' s : ℝ) : ℂ) / I
  let u' : ℝ → ℂ := fun s => (((f' s * P' s - f s * P'' s) / P' s ^ 2 : ℝ) : ℂ) / I
  let w : ℝ → ℂ := fun s => cexp (I * P s)
  have hu (s : ℝ) (hs : s ∈ Icc α β) : HasDerivAt u (u' s) s :=
    (((hf s hs).div (hP' s hs) (hne s hs)).ofReal_comp).div_const I
  have hw (s : ℝ) (hs : s ∈ Icc α β) : HasDerivAt w (w s * (I * P' s)) s :=
    (((hP s hs).ofReal_comp).const_mul I).cexp
  have cu' : ContinuousOn u' (Icc α β) := by
    refine ContinuousOn.div_const (continuous_ofReal.comp_continuousOn ?_) I
    exact ((cf.mul cP1).sub (cf0.mul cP)).div (cP1.pow 2) fun s hs => pow_ne_zero 2 (hne s hs)
  have cw : ContinuousOn w (Icc α β) := fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := α) (b := β) (u := u) (v := w)
    (u' := u') (v' := fun s => w s * (I * P' s)) (by rw [uIcc_of_le hab]; exact hu)
    (by rw [uIcc_of_le hab]; exact hw)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact cu'))
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]
      exact cw.mul (continuousOn_const.mul (continuous_ofReal.comp_continuousOn cP1))))
  have e2 : ∫ s in α..β, (f s : ℂ) * cexp (I * P s) = ∫ s in α..β, u s * (w s * (I * P' s)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    have : (P' s : ℂ) ≠ 0 := by exact_mod_cast hne s hs
    simp only [u, w]; push_cast; field_simp
  have nw (s : ℝ) : ‖w s‖ = 1 := by simp only [w]; rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  have nu (s : ℝ) (hs : s ∈ Icc α β) : ‖u s * w s‖ ≤ S / m := by
    rw [norm_mul, nw, mul_one]; simp only [u]
    rw [norm_div, norm_I, div_one, norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div₀ hS0 (hS s hs) hm (hPm s hs)
  have nu' (s : ℝ) (hs : s ∈ Icc α β) : ‖u' s * w s‖ ≤ V / m + S * Q / m ^ 2 := by
    have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV s hs)
    rw [norm_mul, nw, mul_one]; simp only [u']
    rw [norm_div, norm_I, div_one, norm_real, Real.norm_eq_abs]
    have : (f' s * P' s - f s * P'' s) / P' s ^ 2 = f' s / P' s - f s * P'' s / P' s ^ 2 := by
      have := hne s hs; field_simp
    rw [this]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div]; exact div_le_div₀ hV0 (hV s hs) hm (hPm s hs)
    · rw [abs_div, abs_mul, abs_pow]
      exact div_le_div₀ (by positivity) (mul_le_mul (hS s hs) (hQ s hs) (abs_nonneg _) hS0)
        (by positivity) (pow_le_pow_left₀ hm.le (hPm s hs) 2)
  rw [e2, e1]
  have n3 : ‖∫ s in α..β, u' s * w s‖ ≤ (V / m + S * Q / m ^ 2) * |β - α| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => nu' s (by
      rw [uIoc_of_le hab] at hs; exact ⟨hs.1.le, hs.2⟩)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at n3
  have := nu α ⟨le_rfl, hab⟩; have := nu β ⟨hab, le_rfl⟩
  calc _ ≤ ‖u β * w β‖ + ‖u α * w α‖ + ‖∫ s in α..β, u' s * w s‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by linarith [show 2 * S / m = S / m + S / m by ring]

/-- Summation by parts: a slowly varying weight against a geometric progression. -/
theorem geom_sbp {N : ℕ} (W : ℕ → ℝ) (hN : ∀ n, N ≤ n → W n = 0) (h0 : W 0 = 0) {V : ℝ}
    (hV : ∑ n ∈ Finset.range N, |W (n + 1) - W n| ≤ V) (θ : ℝ) :
    ‖∑ n ∈ Finset.range N, (W n : ℂ) * cexp (2 * Real.pi * I * n * θ)‖ *
      ‖1 - cexp (2 * Real.pi * I * θ)‖
      ≤ V := by
  set q := cexp (2 * Real.pi * I * θ) with hq
  have e (n : ℕ) : cexp (2 * Real.pi * I * n * θ) = q ^ n := by
    rw [hq, ← Complex.exp_natCast_mul]; ring_nf
  have nq (n : ℕ) : ‖q ^ n‖ = 1 := by
    rw [norm_pow, hq, show 2 * Real.pi * I * θ = ((2 * Real.pi * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_pow]
  simp_rw [e]
  have key (M : ℕ) : (∑ n ∈ Finset.range M, (W n : ℂ) * q ^ n) * (1 - q) =
      (W 0 : ℂ) - W M * q ^ M + ∑ n ∈ Finset.range M, ((W (n + 1) - W n : ℝ) : ℂ) *
        q ^ (n + 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Finset.sum_range_succ]; push_cast; ring
  rw [← norm_mul, key, h0, hN N le_rfl]
  simp only [ofReal_zero, zero_mul, sub_zero, zero_add]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hV)
  rw [norm_mul, nq, mul_one, norm_real, Real.norm_eq_abs]

end FirstDerivative

section Fresnel

open Complex MeasureTheory Set Filter Topology

noncomputable def F0 (W : ℝ → ℝ) (c : ℝ) (v : ℝ) : ℂ :=
  ∫ x, (W x : ℂ) * cexp (-(I * c * x) * v ^ 2)

theorem F0_mul (W : ℝ → ℝ) (c ε v : ℝ) :
    ∫ x, (W x : ℂ) * cexp (-(ε + I * c * x) * v ^ 2) = cexp ((-ε * v ^ 2 : ℝ)) * F0 W c v := by
  rw [F0, ← integral_const_mul]; congr 1; ext x
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

noncomputable def bb (c ε x : ℝ) : ℂ := (Real.pi : ℂ) / (ε + I * c * x)

theorem denom_ne {c ε x : ℝ} (hε : 0 < ε) : (ε : ℂ) + I * c * x ≠ 0 := fun h0 => by
  have := congrArg re h0; simp at this; exact hε.ne' this

theorem bb_re {c ε x : ℝ} (hε : 0 < ε) : 0 < (bb c ε x).re := by
  have h7 : 0 < normSq ((ε : ℂ) + I * c * x) := normSq_pos.2 (denom_ne hε)
  have h9 : ((ε : ℂ) + I * c * x).re = ε := by simp
  rw [bb, div_re, h9, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos Real.pi_pos hε) h7

theorem continuous_bb {c ε : ℝ} (hε : 0 < ε) : Continuous (bb c ε) := by
  have a : Continuous fun x : ℝ => (ε : ℂ) + I * c * x := by fun_prop
  have b : ∀ x : ℝ, (ε : ℂ) + I * c * x ≠ 0 := fun x => denom_ne hε
  have d := (continuous_const (y := (Real.pi : ℂ))).div a b
  exact d.congr fun x => rfl

theorem continuous_bb_cpow {c ε : ℝ} (hε : 0 < ε) : Continuous fun x => bb c ε x ^ (1 / 2 : ℂ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have e : bb c ε x ∈ slitPlane := by rw [mem_slitPlane_iff]; exact Or.inl (bb_re hε)
  exact (continuousAt_cpow_const e).comp (f := bb c ε) (continuous_bb hε).continuousAt

theorem bb_cpow_re {c ε x : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) :
    √(Real.pi / (2 * (1 + c * |x|))) ≤ (bb c ε x ^ (1 / 2 : ℂ)).re := by
  rw [show (1 / 2 : ℂ) = 2⁻¹ by norm_num, cpow_inv_two_re]
  refine Real.sqrt_le_sqrt ?_
  have n1 : ‖(ε : ℂ) + I * c * x‖ ≤ 1 + c * |x| := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_real, norm_mul, norm_I, one_mul, Real.norm_eq_abs]
    rw [abs_of_pos hε, abs_of_pos hc]; linarith
  have n2 := (bb_re (c := c) (x := x) hε).le
  have n3 : Real.pi / (1 + c * |x|) ≤ ‖bb c ε x‖ := by
    rw [bb, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (norm_pos_iff.2 (denom_ne hε)) n1
  calc _ = Real.pi / (1 + c * |x|) / 2 := by rw [div_div, mul_comm]
    _ ≤ _ := by gcongr; linarith

/-- **The constant of the resonance is not zero.**  `W ≥ 0` is continuous with support in `[α,β]`,
`α > 0`, and not zero.  If `v ↦ ∫ W(x) e^{-icxv²} dx` is integrable, its integral is not zero. -/
theorem fresnel_ne_zero {W : ℝ → ℝ} (cW : Continuous W) (hW : ∀ x, 0 ≤ W x) {α β : ℝ} (_hα : 0 < α)
    (hs : ∀ x, x ∉ Icc α β → W x = 0) (hne : ∃ x, W x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hi : Integrable (F0 W c)) : (∫ v : ℝ, F0 W c v) ≠ 0 := by
  have hcs : HasCompactSupport W := HasCompactSupport.intro isCompact_Icc hs
  have iW : Integrable W := cW.integrable_of_hasCompactSupport hcs
  have h1 (ε : ℝ) (hε : 0 < ε) : ∫ v : ℝ, cexp ((-ε * v ^ 2 : ℝ)) * F0 W c v =
      ∫ x, (W x : ℂ) * bb c ε x ^ (1 / 2 : ℂ) := by
    simp_rw [← F0_mul]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [integral_const_mul, integral_gaussian_complex (by simp; exact hε), bb]
    · refine (Integrable.mul_prod (f := fun v : ℝ => Real.exp (-ε * v ^ 2)) (g := W)
        (integrable_exp_neg_mul_sq hε) iW).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact Continuous.aestronglyMeasurable (by simp only [Function.uncurry_def]; fun_prop)
      · simp only [Function.uncurry]
        rw [norm_mul, norm_real, Real.norm_of_nonneg (hW _), mul_comm,
          show (-(↑ε + I * ↑c * ↑p.2) * (p.1 : ℂ) ^ 2) =
          ((-ε * p.1 ^ 2 : ℝ) : ℂ) + ((-c * p.2 * p.1 ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_add, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← ofReal_exp, norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : Tendsto (fun ε : ℝ => ∫ v : ℝ, cexp ((-ε * v ^ 2 : ℝ)) * F0 W c v) (𝓝[>] 0)
      (𝓝 (∫ v, F0 W c v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖F0 W c v‖) ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall fun ε =>
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hi.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := mem_Ioi.1 hε; nlinarith [sq_nonneg v]
    · refine Eventually.of_forall fun v => ?_
      have : ContinuousAt (fun ε : ℝ => cexp ((-ε * v ^ 2 : ℝ)) * F0 W c v) 0 := by fun_prop
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
  -- the real part is bounded from below
  let k : ℝ → ℝ := fun x => W x * √(Real.pi / (2 * (1 + c * |x|)))
  have ck : Continuous k := by
    have a : Continuous fun x : ℝ => 2 * (1 + c * |x|) := by fun_prop
    have b (x : ℝ) : 2 * (1 + c * |x|) ≠ 0 := by positivity
    have d : Continuous fun x : ℝ => Real.pi / (2 * (1 + c * |x|)) := continuous_const.div a b
    exact cW.mul (Real.continuous_sqrt.comp d)
  have k0 : 0 < ∫ x, k x := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ck.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs.mul_right
      (fun x => mul_nonneg (hW x) (Real.sqrt_nonneg _)) (x := x₀) ?_
    exact mul_ne_zero hx₀ (Real.sqrt_ne_zero'.2 (by positivity))
  have h3 (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ∫ x, k x ≤ (∫ v : ℝ, cexp ((-ε * v ^ 2 : ℝ)) * F0 W c v).re := by
    rw [h1 ε hε.1]
    have ci : Integrable fun x => (W x : ℂ) * bb c ε x ^ (1 / 2 : ℂ) :=
      Continuous.integrable_of_hasCompactSupport
        ((continuous_ofReal.comp cW).mul (continuous_bb_cpow hε.1))
        (HasCompactSupport.mul_right (hcs.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)))
    have e : (∫ x, (W x : ℂ) * bb c ε x ^ (1 / 2 : ℂ)).re = ∫ x,
        W x * (bb c ε x ^ (1 / 2 : ℂ)).re := by
      rw [← RCLike.re_eq_complex_re, ← integral_re ci]
      simp only [RCLike.re_eq_complex_re, re_ofReal_mul]
    refine le_of_le_of_eq ?_ e.symm
    refine integral_mono (ck.integrable_of_hasCompactSupport hcs.mul_right)
      ((ci.re).congr (Eventually.of_forall fun x => by simp))
      fun x => mul_le_mul_of_nonneg_left (bb_cpow_re hc hε.1 hε.2) (hW x)
  intro h0
  have h4 := (continuous_re.tendsto _).comp h2
  have h5 : ∫ x, k x ≤ (∫ v, F0 W c v).re := by
    refine ge_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε using h3 ε hε
  rw [h0] at h5; simp at h5; linarith

end Fresnel

end NextOrder.Fourth.Gauss
