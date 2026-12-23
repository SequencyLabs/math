module

public import NextOrder.Defs

/-!
# The smoothed step function in terms of `k = κ^`

Node P14 of `notes/plan/PACKETS.md`, and the comparison `IsKernel.smoother` of the two descriptions
of a kernel.  The datum is an even function `k ∈ C_c^∞(ℝ)` with `k(0) = 1` (`IsSmoother`).

* `kapOf k` is the kernel itself, `κ(e) = (2π)⁻¹ ∫ k(t) cos(te) dt`; `hatR (kapOf k) = k`.
* `gSm k = gOf (kapOf k)`, that is `g(e) = ∫_e^∞ κ`; `g' = -κ`.
* `gSm_decay`, `gSm_moments`: `g - 1_{e<0}` decreases rapidly, `∫ (g - 1_{e<0}) = 0`, and
  `∫ e (g - 1_{e<0}) de = v/2`, where `v = -k''(0) = ∫ e² κ(e) de`.
* `Qsm k n y = -(2πi)⁻¹ ∫ k(t) tⁿ e^{ity} dt` decreases rapidly.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open scoped ENNReal NNReal ContDiff SchwartzMap ComplexConjugate

namespace NextOrder

/-! ### Elementary facts about `k` -/

theorem IsSmoother.continuous {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) : Continuous k :=
  hk.smooth.continuous

theorem IsSmoother.hasCompactSupport {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) :
    HasCompactSupport k := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -t₀) (b := t₀)) fun x hx => hk.supp x ?_
  by_contra h
  exact hx (abs_le.1 (not_le.1 h).le)

theorem IsSmoother.pos {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) : 0 < t₀ := by
  by_contra h
  have := hk.supp 0 (by simpa using h)
  simp [hk.zero] at this

theorem IsSmoother.integrable {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) : Integrable k :=
  hk.continuous.integrable_of_hasCompactSupport hk.hasCompactSupport

theorem IsSmoother.exists_bound {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) :
    ∃ A, 0 ≤ A ∧ ∀ t, |k t| ≤ A := by
  obtain ⟨A, hA⟩ := hk.hasCompactSupport.exists_bound_of_continuous hk.continuous
  exact ⟨A, (norm_nonneg _).trans (hA 0), hA⟩

theorem IsSmoother.contDiff_ofReal {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) :
    ContDiff ℝ ∞ fun t => (k t : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hk.smooth

theorem IsSmoother.hasCompactSupport_ofReal
    {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) :
    HasCompactSupport fun t => (k t : ℂ) :=
  hk.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero

namespace Op

/-- The integral of an even function. -/
theorem integral_even_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ x, f (-x) = f x) : ∫ x, f x = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  by_cases h : IntegrableOn f (Ioi 0)
  · have h1 : IntegrableOn f (Iic 0) := by
      have := h.comp_neg
      simp only [hf] at this
      simpa [integrableOn_Iic_iff_integrableOn_Iio] using this
    have h2 : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
      have := integral_comp_neg_Iic (0 : ℝ) f
      simpa [hf] using this
    have h3 := setIntegral_univ (μ := volume) (f := f)
    rw [← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union (Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi h1 h, h2] at h3
    rw [← h3, two_smul]
  · have h1 : ¬ Integrable f := fun h' => h h'.integrableOn
    rw [integral_undef h1, integral_undef h, smul_zero]

/-- The integral of an odd function. -/
theorem integral_odd_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ x, f (-x) = -f x) : ∫ x, f x = 0 := by
  have h := integral_neg_eq_self f volume
  simp only [hf, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ x, f x = 0 := by
    rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
  simpa using h2

/-! ### Fourier integrals of smooth functions of compact support -/

/-- `y ↦ ∫ φ(t) e^{ity} dt` is a Schwartz function for `φ ∈ C_c^∞`. -/
theorem exists_schwartz_osc {φ : ℝ → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ y, g y = ∫ t, φ t * cexp (I * ((t * y : ℝ) : ℂ)) := by
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hpi) : ℝ ≃L[ℝ] ℝ)
      (𝓕⁻ (hc.toSchwartzMap h)), fun y => ?_⟩
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun t => ?_)
  change cexp _ * φ t = _
  rw [mul_comm]
  congr 2
  change ((2 * Real.pi * (((2 * Real.pi)⁻¹ * y) * t) : ℝ) : ℂ) * I = _
  rw [mul_comm]
  congr 2
  field_simp

/-- Fourier integrals of functions in `C_c^∞` decrease rapidly. -/
theorem osc_decay {φ : ℝ → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ y : ℝ, ‖∫ t, φ t * cexp (I * ((t * y : ℝ) : ℂ))‖ ≤ A * ((1 + |y|) ^ N)⁻¹ := by
  obtain ⟨g, hg⟩ := exists_schwartz_osc h hc
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g,
    by positivity, fun y => ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
    le_rfl le_rfl g y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  rw [← hg, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  exact h1

/-! ### The kernel -/

/-- The kernel `κ(e) = (2π)⁻¹ ∫ k(t) cos(te) dt` with `κ^ = k`. -/
def kapOf (k : ℝ → ℝ) (e : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ t, k t * Real.cos (t * e)

variable {t₀ : ℝ} {k : ℝ → ℝ}

theorem kapOf_neg (k : ℝ → ℝ) (e : ℝ) : kapOf k (-e) = kapOf k e := by simp [kapOf]

theorem osc_eq_ofReal (hk : IsSmoother t₀ k) (e : ℝ) :
    ∫ t, (k t : ℂ) * cexp (I * ((t * e : ℝ) : ℂ)) = ((∫ t, k t * Real.cos (t * e) : ℝ) : ℂ) := by
  have hi : ∀ g : ℝ → ℝ, Continuous g → Integrable fun t => k t * g t := fun g hg =>
    (hk.continuous.mul hg).integrable_of_hasCompactSupport hk.hasCompactSupport.mul_right
  have h1 : ∀ t : ℝ, (k t : ℂ) * cexp (I * ((t * e : ℝ) : ℂ)) =
      ((k t * Real.cos (t * e) : ℝ) : ℂ) + I * ((k t * Real.sin (t * e) : ℝ) : ℂ) := fun t => by
    rw [mul_comm I, Complex.exp_mul_I]; push_cast; ring
  have h2 : Integrable fun t => ((k t * Real.cos (t * e) : ℝ) : ℂ) :=
    (hi (fun t => Real.cos (t * e)) (by fun_prop)).ofReal
  have h3 : Integrable fun t => ((k t * Real.sin (t * e) : ℝ) : ℂ) :=
    (hi (fun t => Real.sin (t * e)) (by fun_prop)).ofReal
  simp_rw [h1]
  rw [integral_add h2 (h3.const_mul I), integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_odd_line (f := fun t => k t * Real.sin (t * e)) fun t => by simp [hk.even]]
  simp

theorem kapOf_eq_osc (hk : IsSmoother t₀ k) (e : ℝ) :
    (kapOf k e : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t, (k t : ℂ) * cexp (I * ((t * e : ℝ) : ℂ)) := by
  rw [osc_eq_ofReal hk, kapOf]; push_cast; ring

/-- `κ` is a Schwartz function. -/
theorem exists_schwartz_kapOf (hk : IsSmoother t₀ k) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ y, g y = (kapOf k y : ℂ) := by
  obtain ⟨g, hg⟩ := exists_schwartz_osc hk.contDiff_ofReal hk.hasCompactSupport_ofReal
  exact ⟨(2 * Real.pi : ℂ)⁻¹ • g, fun y => by
    rw [kapOf_eq_osc hk, ← hg]; rfl⟩

theorem kapOf_decay (hk : IsSmoother t₀ k) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ e, |kapOf k e| ≤ A * ((1 + |e|) ^ N)⁻¹ := by
  obtain ⟨A, hA, h⟩ := osc_decay hk.contDiff_ofReal hk.hasCompactSupport_ofReal N
  refine ⟨(2 * Real.pi)⁻¹ * A, by positivity, fun e => ?_⟩
  have := h e
  rw [osc_eq_ofReal hk, Complex.norm_real, Real.norm_eq_abs] at this
  rw [kapOf, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), mul_assoc]
  gcongr

theorem continuous_kapOf (hk : IsSmoother t₀ k) : Continuous (kapOf k) := by
  obtain ⟨g, hg⟩ := exists_schwartz_kapOf hk
  have : kapOf k = fun y => (g y).re := by funext y; rw [hg, Complex.ofReal_re]
  rw [this]
  exact Complex.continuous_re.comp g.continuous

theorem integrable_pow_mul_kapOf (hk : IsSmoother t₀ k) (n : ℕ) :
    Integrable fun e => |e| ^ n * |kapOf k e| := by
  obtain ⟨g, hg⟩ := exists_schwartz_kapOf hk
  refine (g.integrable_pow_mul volume n).congr (.of_forall fun e => ?_)
  simp [hg]

theorem integrable_kapOf (hk : IsSmoother t₀ k) : Integrable (kapOf k) :=
  (integrable_norm_iff (continuous_kapOf hk).aestronglyMeasurable).1
    (by simpa using integrable_pow_mul_kapOf hk 0)

/-! ### Fourier inversion -/

theorem hatR_eq_fourier_smoother (f : ℝ → ℝ) (t : ℝ) :
    hatR f t = 𝓕 (fun x => (f x : ℂ)) ((2 * Real.pi)⁻¹ * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, hatR]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change _ = cexp _ * (f x : ℂ)
  dsimp only
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- `κ^ = k`. -/
theorem hatR_kapOf (hk : IsSmoother t₀ k) (t : ℝ) : hatR (kapOf k) t = (k t : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let F : 𝓢(ℝ, ℂ) := hk.hasCompactSupport_ofReal.toSchwartzMap hk.contDiff_ofReal
  have h1 : ∀ e, (kapOf k e : ℂ) = (2 * Real.pi : ℂ)⁻¹ * 𝓕⁻ (F : ℝ → ℂ) ((2 * Real.pi)⁻¹ * e) := by
    intro e
    rw [kapOf_eq_osc hk, Real.fourierInv_eq']
    congr 1
    refine integral_congr_ae (.of_forall fun t => ?_)
    change _ = cexp _ * (k t : ℂ)
    dsimp only
    rw [mul_comm]
    congr 2
    change _ = ((2 * Real.pi * (((2 * Real.pi)⁻¹ * e) * t) : ℝ) : ℂ) * I
    rw [mul_comm]
    congr 2
    field_simp
  have h2 : 𝓕 (𝓕⁻ (F : ℝ → ℂ)) t = (k t : ℂ) := by
    rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
    rfl
  rw [← h2, Real.fourier_real_eq_integral_exp_smul, hatR]
  have h3 := Measure.integral_comp_mul_left
    (fun u : ℝ => cexp (((-2 * Real.pi * u * t : ℝ) : ℂ) * I) • 𝓕⁻ (F : ℝ → ℂ) u) (2 * Real.pi)⁻¹
  rw [inv_inv, abs_of_pos (by positivity)] at h3
  rw [← inv_smul_smul₀ (by positivity : (2 * Real.pi) ≠ 0)
    (∫ u : ℝ, cexp (((-2 * Real.pi * u * t : ℝ) : ℂ) * I) • 𝓕⁻ (F : ℝ → ℂ) u), ← h3,
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun e => ?_)
  dsimp only
  rw [h1, smul_eq_mul, Complex.real_smul]
  push_cast
  rw [show (-2 * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * e) * t) * I =
    -(I * t * e) by field_simp]
  ring

/-- The transform of an even function. -/
theorem hatR_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (hi : Integrable f) (t : ℝ) :
    hatR f t = ((∫ x, Real.cos (t * x) * f x : ℝ) : ℂ) := by
  have hi' : ∀ g : ℝ → ℝ, Continuous g → (∀ x, |g x| ≤ 1) → Integrable fun x => g x * f x :=
    fun g hg hb => hi.bdd_mul hg.aestronglyMeasurable (c := 1) (.of_forall hb)
  have h1 : ∀ x : ℝ, (f x : ℂ) * cexp (-(I * t * x)) =
      ((Real.cos (t * x) * f x : ℝ) : ℂ) + -I * ((Real.sin (t * x) * f x : ℝ) : ℂ) := fun x => by
    rw [show -(I * t * x) = ((-(t * x) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h2 : Integrable fun x => ((Real.cos (t * x) * f x : ℝ) : ℂ) :=
    (hi' (fun x => Real.cos (t * x)) (by fun_prop) fun x => Real.abs_cos_le_one _).ofReal
  have h3 : Integrable fun x => ((Real.sin (t * x) * f x : ℝ) : ℂ) :=
    (hi' (fun x => Real.sin (t * x)) (by fun_prop) fun x => Real.abs_sin_le_one _).ofReal
  rw [hatR]
  simp_rw [h1]
  rw [integral_add h2 (h3.const_mul (-I)), integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_odd_line (f := fun x => Real.sin (t * x) * f x) fun x => by simp [hf]]
  simp

/-- Differentiation of a cosine integral. -/
theorem hasDerivAt_integral_cos {f : ℝ → ℝ} (h0 : Integrable f)
    (h1 : Integrable fun x => x * f x) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, Real.cos (t * x) * f x) (-∫ x, Real.sin (t * x) * (x * f x)) t := by
  have hi : ∀ t : ℝ, Integrable fun x => Real.cos (t * x) * f x := fun t =>
    h0.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (c := 1)
      (.of_forall fun x => Real.abs_cos_le_one _)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (F := fun t x => Real.cos (t * x) * f x) (F' := fun t x => -(Real.sin (t * x) * (x * f x)))
    (bound := fun x => ‖x * f x‖) (s := univ) univ_mem
    (.of_forall fun t => (hi t).aestronglyMeasurable) (hi t)
    (AEStronglyMeasurable.neg ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      h1.aestronglyMeasurable))
    (.of_forall fun x t _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
    h1.norm (.of_forall fun x t _ => by
      have := (((hasDerivAt_id t).mul_const x).cos).mul_const (f x)
      refine this.congr_deriv ?_
      simp only [id]; ring)).2
  rwa [integral_neg] at this

/-- Differentiation of a sine integral. -/
theorem hasDerivAt_integral_sin {f : ℝ → ℝ} (h0 : Integrable f)
    (h1 : Integrable fun x => x * f x) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, Real.sin (t * x) * f x) (∫ x, Real.cos (t * x) * (x * f x)) t := by
  have hi : ∀ t : ℝ, Integrable fun x => Real.sin (t * x) * f x := fun t =>
    h0.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (c := 1)
      (.of_forall fun x => Real.abs_sin_le_one _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (F := fun t x => Real.sin (t * x) * f x) (F' := fun t x => Real.cos (t * x) * (x * f x))
    (bound := fun x => ‖x * f x‖) (s := univ) univ_mem
    (.of_forall fun t => (hi t).aestronglyMeasurable) (hi t)
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul h1.aestronglyMeasurable)
    (.of_forall fun x t _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    h1.norm (.of_forall fun x t _ => by
      have := (((hasDerivAt_id t).mul_const x).sin).mul_const (f x)
      refine this.congr_deriv ?_
      simp only [id]; ring)).2

/-- The second derivative at `0` of a cosine integral. -/
theorem iteratedDeriv_two_integral_cos {f : ℝ → ℝ} (h0 : Integrable f)
    (h1 : Integrable fun x => x * f x) (h2 : Integrable fun x => x * (x * f x)) :
    iteratedDeriv 2 (fun t => ∫ x, Real.cos (t * x) * f x) 0 = -∫ x, x ^ 2 * f x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun t => (hasDerivAt_integral_cos h0 h1 t).deriv, deriv.fun_neg,
    (hasDerivAt_integral_sin h1 h2 0).deriv]
  simp [sq, mul_assoc]

/-- `v = -k''(0) = ∫ e² κ(e) de`. -/
theorem vSm_eq_varK (hk : IsSmoother t₀ k) : vSm k = varK (kapOf k) := by
  have h0 := integrable_kapOf hk
  have hm : ∀ n : ℕ, Integrable fun x => x ^ n * kapOf k x := fun n =>
    (integrable_norm_iff ((by fun_prop : Continuous fun x : ℝ => x ^ n).mul
      (continuous_kapOf hk)).aestronglyMeasurable).1
        (by simpa [abs_mul, abs_pow] using integrable_pow_mul_kapOf hk n)
  have h1 : k = fun t => ∫ x, Real.cos (t * x) * kapOf k x := by
    funext t
    have := hatR_kapOf hk t
    rw [hatR_of_even (kapOf_neg k) h0] at this
    exact_mod_cast this.symm
  rw [vSm, varK]
  nth_rw 1 [h1]
  rw [iteratedDeriv_two_integral_cos h0 (by simpa using hm 1)
    (by simpa [sq, mul_assoc] using hm 2), neg_neg]

theorem band_kapOf (hk : IsSmoother t₀ k) : Band (kapOf k) where
  cont := continuous_kapOf hk
  moments := integrable_pow_mul_kapOf hk
  compact := by
    rw [funext (hatR_kapOf hk)]; exact hk.hasCompactSupport_ofReal

theorem integral_kapOf (hk : IsSmoother t₀ k) : ∫ e, kapOf k e = 1 := by
  have := hatR_kapOf hk 0
  rw [hatR_of_even (kapOf_neg k) (integrable_kapOf hk), hk.zero] at this
  simpa using (by exact_mod_cast this : ∫ x, Real.cos (0 * x) * kapOf k x = 1)

/-! ### The smoothed step function -/

theorem mul_sinc {t : ℝ} (ht : t ≠ 0) (e : ℝ) : e * Real.sinc (t * e) = Real.sin (t * e) / t := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ht he)]; field_simp

theorem gSm_zero (k : ℝ → ℝ) : gSm k 0 = 1 / 2 := by simp [gSm]

theorem gSm_neg (k : ℝ → ℝ) (e : ℝ) : gSm k (-e) = 1 - gSm k e := by
  simp only [gSm, mul_neg, Real.sinc_neg, neg_mul, integral_neg]; ring

theorem kapOf_eq_Ioi (hk : IsSmoother t₀ k) (e : ℝ) :
    kapOf k e = Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), k t * Real.cos (t * e) := by
  rw [kapOf, integral_even_line (fun t => by simp [hk.even]), smul_eq_mul, mul_inv]; ring

/-- `g' = -κ`. -/
theorem hasDerivAt_gSm (hk : IsSmoother t₀ k) (e : ℝ) : HasDerivAt (gSm k) (-kapOf k e) e := by
  have hs := Real.continuous_sinc
  have hc := hk.continuous
  have hi : ∀ e : ℝ, Continuous fun t => k t * (e * Real.sinc (t * e)) := fun e => by fun_prop
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (x₀ := e) (F := fun e t => k t * (e * Real.sinc (t * e)))
    (F' := fun e t => k t * Real.cos (t * e)) (bound := fun t => ‖k t‖) (s := univ) univ_mem
    (.of_forall fun e => (hi e).aestronglyMeasurable)
    (((hi e).integrable_of_hasCompactSupport hk.hasCompactSupport.mul_right).integrableOn)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t e _ => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
    hk.integrable.norm.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht e _ => by
      have ht' : t ≠ 0 := (mem_Ioi.1 ht).ne'
      have h1 : (fun e : ℝ => k t * (e * Real.sinc (t * e))) =
          fun e => k t * (Real.sin (t * e) / t) := by funext e; rw [mul_sinc ht']
      have h2 := ((((hasDerivAt_id e).const_mul t).sin).div_const t).const_mul (k t)
      rw [h1]
      refine h2.congr_deriv ?_
      simp only [id]; field_simp)).2
  rw [kapOf_eq_Ioi hk]
  exact (this.const_mul Real.pi⁻¹).const_sub (1 / 2)

theorem continuous_gSm (hk : IsSmoother t₀ k) : Continuous (gSm k) :=
  continuous_iff_continuousAt.2 fun e => (hasDerivAt_gSm hk e).continuousAt

theorem contDiff_gSm (hk : IsSmoother t₀ k) : ContDiff ℝ ∞ (gSm k) := by
  obtain ⟨g, hg⟩ := exists_schwartz_kapOf hk
  rw [contDiff_infty_iff_deriv, funext fun e => (hasDerivAt_gSm hk e).deriv]
  refine ⟨fun e => (hasDerivAt_gSm hk e).differentiableAt, ContDiff.neg ?_⟩
  have : kapOf k = fun y => (g y).re := by funext y; rw [hg, Complex.ofReal_re]
  rw [this]
  exact Complex.reCLM.contDiff.comp (g.smooth ⊤)

/-- `g(e) = ∫_e^∞ κ`. -/
theorem gSm_eq_integral (hk : IsSmoother t₀ k) (e : ℝ) : gSm k e = ∫ s in Ioi e, kapOf k s := by
  have hi := integrable_kapOf hk
  have h0 : ∫ s in Ioi (0 : ℝ), kapOf k s = 1 / 2 := by
    have := integral_even_line (kapOf_neg k)
    rw [integral_kapOf hk, smul_eq_mul] at this
    linarith
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := e)
    (fun x _ => hasDerivAt_gSm hk x) ((continuous_kapOf hk).neg.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := e) hi.integrableOn
    hi.integrableOn
  rw [intervalIntegral.integral_neg, gSm_zero] at h1
  linarith

/-- `g` is the function `gOf` of the kernel. -/
theorem gSm_eq_gOf (hk : IsSmoother t₀ k) : gSm k = gOf (kapOf k) :=
  funext fun e => gSm_eq_integral hk e

/-- The rapid decay of `g` at `+∞`. -/
theorem gSm_decay_pos (hk : IsSmoother t₀ k) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ e, 0 ≤ e → |gSm k e| ≤ A * ((1 + e) ^ N)⁻¹ := by
  obtain ⟨A, hA, h⟩ := kapOf_decay hk (N + 2)
  refine ⟨A * Real.pi, by positivity, fun e he => ?_⟩
  rw [gSm_eq_integral hk]
  have h1 : ∀ s ∈ Ioi e, ‖kapOf k s‖ ≤ A * ((1 + e) ^ N)⁻¹ * (1 + s ^ 2)⁻¹ := by
    intro s hs
    have hs' : e < s := hs
    have hs0 : 0 ≤ s := he.trans hs'.le
    refine (h s).trans ?_
    rw [mul_assoc, ← mul_inv, abs_of_nonneg hs0, pow_add]
    gcongr
    nlinarith
  calc |∫ s in Ioi e, kapOf k s| ≤ ∫ s in Ioi e, A * ((1 + e) ^ N)⁻¹ * (1 + s ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi h1)
    _ ≤ ∫ s : ℝ, A * ((1 + e) ^ N)⁻¹ * (1 + s ^ 2)⁻¹ :=
        setIntegral_le_integral (integrable_inv_one_add_sq.const_mul _)
          (.of_forall fun s => by positivity)
    _ = A * Real.pi * ((1 + e) ^ N)⁻¹ := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

/-- `|g(e) - 1_{e<0}| ≤ A (1+|e|)^{-N}`. -/
theorem gSm_decay (hk : IsSmoother t₀ k) (N : ℕ) : ∃ A, 0 ≤ A ∧ ∀ e,
    |gSm k e - (Iio (0 : ℝ)).indicator 1 e| ≤ A * ((1 + |e|) ^ N)⁻¹ := by
  obtain ⟨A, hA, h⟩ := gSm_decay_pos hk N
  refine ⟨A, hA, fun e => ?_⟩
  rcases le_or_gt 0 e with he | he
  · rw [indicator_of_notMem (by simpa using he), sub_zero, abs_of_nonneg he]
    exact h e he
  · rw [indicator_of_mem (by simpa using he), Pi.one_apply, abs_of_neg he]
    have := h (-e) (by linarith)
    rwa [gSm_neg, abs_sub_comm] at this

/-- `g` is bounded. -/
theorem gSm_bdd (hk : IsSmoother t₀ k) : ∃ A, 0 ≤ A ∧ ∀ e, |gSm k e| ≤ A := by
  obtain ⟨A, hA, h⟩ := gSm_decay hk 0
  refine ⟨A + 1, by positivity, fun e => ?_⟩
  have h1 := h e
  rw [pow_zero, inv_one, mul_one] at h1
  have h2 : |(Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) e| ≤ 1 := by
    by_cases he : e ∈ Iio (0 : ℝ) <;> simp [he]
  calc |gSm k e| = |(gSm k e - (Iio (0 : ℝ)).indicator 1 e) + (Iio (0 : ℝ)).indicator 1 e| := by
        rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `eⁿ (g(e) - 1_{e<0})` is integrable. -/
theorem integrable_pow_mul_gSm_sub (hk : IsSmoother t₀ k) (n : ℕ) :
    Integrable fun e => e ^ n * (gSm k e - (Iio (0 : ℝ)).indicator 1 e) := by
  obtain ⟨A, hA, h⟩ := gSm_decay hk (n + 2)
  have hm : Measurable fun e => e ^ n * (gSm k e - (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) e) :=
    (measurable_id.pow_const n).mul ((continuous_gSm hk).measurable.sub
      (measurable_one.indicator measurableSet_Iio))
  refine (integrable_inv_one_add_sq.const_mul A).mono' hm.aestronglyMeasurable
    (.of_forall fun e => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 := abs_nonneg e
  calc |e| ^ n * |gSm k e - (Iio (0 : ℝ)).indicator 1 e|
      ≤ |e| ^ n * (A * ((1 + |e|) ^ (n + 2))⁻¹) := by gcongr; exact h e
    _ = A * ((|e| ^ n * ((1 + |e|) ^ n)⁻¹) * ((1 + |e|) ^ 2)⁻¹) := by
        rw [pow_add, mul_inv]; ring
    _ ≤ A * (1 * (1 + e ^ 2)⁻¹) := by
        have h1 : |e| ^ n * ((1 + |e|) ^ n)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          gcongr; linarith
        have h2 : 1 + e ^ 2 ≤ (1 + |e|) ^ 2 := by rw [← sq_abs e]; nlinarith
        gcongr
    _ = A * (1 + e ^ 2)⁻¹ := by rw [one_mul]

/-- `∫ (g(e) - 1_{e<0}) de = 0`. -/
theorem integral_gSm_sub (k : ℝ → ℝ) : ∫ e, (gSm k e - (Iio (0 : ℝ)).indicator 1 e) = 0 := by
  have h1 : (fun e => gSm k e - (Iio (0 : ℝ)).indicator 1 e) =ᵐ[volume]
      fun e => if e = 0 then 0 else gSm k e - (Iio (0 : ℝ)).indicator 1 e := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with e he
    rw [ite_eq_right (by simpa using he)]
  rw [integral_congr_ae h1]
  refine integral_odd_line fun e => ?_
  rcases lt_trichotomy e 0 with he | rfl | he
  · have h2 : ¬ (-e < 0) := by linarith
    simp only [neg_eq_zero, he.ne, ite_false, gSm_neg, indicator, mem_Iio, h2, he, ite_true,
      Pi.one_apply]
    ring
  · simp
  · have h2 : ¬ (e < 0) := by linarith
    simp only [neg_eq_zero, he.ne', ite_false, gSm_neg, indicator, mem_Iio, h2, neg_lt_zero, he,
      ite_true, Pi.one_apply]
    ring

/-- `∫ e (g(e) - 1_{e<0}) de = v/2`. -/
theorem integral_mul_gSm_sub (hk : IsSmoother t₀ k) :
    ∫ e, e * (gSm k e - (Iio (0 : ℝ)).indicator 1 e) = vSm k / 2 := by
  have hev : ∀ e, -e * (gSm k (-e) - (Iio (0 : ℝ)).indicator 1 (-e)) =
      e * (gSm k e - (Iio (0 : ℝ)).indicator 1 e) := by
    intro e
    rcases lt_trichotomy e 0 with he | rfl | he
    · have h2 : ¬ (-e < 0) := by linarith
      simp only [gSm_neg, indicator, mem_Iio, h2, he, ite_true, ite_false, Pi.one_apply]
      ring
    · simp
    · have h2 : ¬ (e < 0) := by linarith
      simp only [gSm_neg, indicator, mem_Iio, h2, neg_lt_zero, he, ite_true, ite_false,
        Pi.one_apply]
      ring
  have hm : ∀ n : ℕ, Integrable fun x => x ^ n * kapOf k x := fun n =>
    (integrable_norm_iff ((by fun_prop : Continuous fun x : ℝ => x ^ n).mul
      (continuous_kapOf hk)).aestronglyMeasurable).1
        (by simpa [abs_mul, abs_pow] using integrable_pow_mul_kapOf hk n)
  have h1 : EqOn (fun e => e * (gSm k e - (Iio (0 : ℝ)).indicator 1 e)) (fun e => e * gSm k e)
      (Ioi 0) := by
    intro e he
    have h2 : ¬ (e < 0) := not_lt.2 (mem_Ioi.1 he).le
    simp [h2]
  have hi1 : IntegrableOn (fun e => e * gSm k e) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ h1 measurableSet_Ioi
    simpa using (integrable_pow_mul_gSm_sub hk 1).integrableOn (s := Ioi (0 : ℝ))
  have hlim : Tendsto (fun e => e ^ 2 / 2 * gSm k e) atTop (𝓝 0) := by
    obtain ⟨A, hA, h⟩ := gSm_decay_pos hk 3
    have h3 : Tendsto (fun e : ℝ => A * e⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul A
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with e he
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc e ^ 2 / 2 * |gSm k e| ≤ e ^ 2 / 2 * (A * ((1 + e) ^ 3)⁻¹) := by gcongr; exact h e he.le
      _ ≤ e ^ 2 * (A * (e ^ 3)⁻¹) := by gcongr <;> linarith [sq_nonneg e]
      _ = A * e⁻¹ := by field_simp
  have h4 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun e => e ^ 2 / 2 * gSm k e) (f' := fun e => e * gSm k e - e ^ 2 * kapOf k e / 2)
    (fun e _ => by
      refine (((hasDerivAt_pow 2 e).div_const 2).mul (hasDerivAt_gSm hk e)).congr_deriv ?_
      simp; ring)
    (hi1.sub ((hm 2).div_const 2).integrableOn) hlim
  rw [integral_sub hi1 ((hm 2).div_const 2).integrableOn, integral_div] at h4
  have h5 : varK (kapOf k) = (2 : ℝ) • ∫ e in Ioi (0 : ℝ), e ^ 2 * kapOf k e :=
    integral_even_line fun e => by rw [kapOf_neg, neg_sq]
  rw [integral_even_line hev, setIntegral_congr_fun measurableSet_Ioi h1, vSm_eq_varK hk, h5]
  simp only [smul_eq_mul] at h4 ⊢
  simp at h4
  linarith

/-- The moments of `g - 1_{e<0}`. -/
theorem gSm_moments (hk : IsSmoother t₀ k) :
    ∫ e, (gSm k e - (Iio (0 : ℝ)).indicator 1 e) = 0 ∧
    ∫ e, e * (gSm k e - (Iio (0 : ℝ)).indicator 1 e) = vSm k / 2 :=
  ⟨integral_gSm_sub k, integral_mul_gSm_sub hk⟩

/-! ### The functions `Q_l` -/

/-- `-(2πi)⁻¹ ∫ k(t) tⁿ e^{ity} dt`: `𝓛[s^{n+1} e^{isa}] = h^{-(n+1)} Qsm k n (a/h)`.
In the notation of the plan `Q_l = Qsm k (l-1)`. -/
def Qsm (k : ℝ → ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  -(2 * Real.pi * I)⁻¹ * ∫ t, ((k t * t ^ n : ℝ) : ℂ) * cexp (I * ((t * y : ℝ) : ℂ))

theorem contDiff_mul_pow (hk : IsSmoother t₀ k) (n : ℕ) :
    ContDiff ℝ ∞ fun t => ((k t * t ^ n : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (hk.smooth.mul (contDiff_id.pow n))

theorem hasCompactSupport_mul_pow (hk : IsSmoother t₀ k) (n : ℕ) :
    HasCompactSupport fun t => ((k t * t ^ n : ℝ) : ℂ) :=
  (hk.hasCompactSupport.mul_right (f' := fun t => t ^ n)).comp_left
    (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero

/-- `Q_l` is a Schwartz function. -/
theorem exists_schwartz_Qsm (hk : IsSmoother t₀ k) (n : ℕ) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ y, g y = Qsm k n y := by
  obtain ⟨g, hg⟩ := exists_schwartz_osc (contDiff_mul_pow hk n) (hasCompactSupport_mul_pow hk n)
  exact ⟨(-(2 * Real.pi * I)⁻¹ : ℂ) • g, fun y => by rw [Qsm, ← hg]; rfl⟩

theorem continuous_Qsm (hk : IsSmoother t₀ k) (n : ℕ) : Continuous (Qsm k n) := by
  obtain ⟨g, hg⟩ := exists_schwartz_Qsm hk n
  rw [← funext hg]
  exact g.continuous

theorem Qsm_decay (hk : IsSmoother t₀ k) (n N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ y, ‖Qsm k n y‖ ≤ A * ((1 + |y|) ^ N)⁻¹ := by
  obtain ⟨A, hA, h⟩ := osc_decay (contDiff_mul_pow hk n) (hasCompactSupport_mul_pow hk n) N
  refine ⟨‖(-(2 * Real.pi * I)⁻¹ : ℂ)‖ * A, by positivity, fun y => ?_⟩
  rw [Qsm, norm_mul]
  exact (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- `Q_1 = iκ`. -/
theorem Qsm_zero (hk : IsSmoother t₀ k) (y : ℝ) : Qsm k 0 y = I * kapOf k y := by
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Qsm, kapOf_eq_osc hk]
  simp only [pow_zero, mul_one]
  rw [← mul_assoc]
  congr 1
  field_simp
  simp

/-! ### Values far from the energy surface -/

/-- `(1+|a/h|)^{-N} ≤ c^{-N} h^N` for `|a| ≥ c`. -/
theorem inv_one_add_pow_le {c h a : ℝ} (hc : 0 < c) (hh : 0 < h) (ha : c ≤ |a|) (N : ℕ) :
    ((1 + |a / h|) ^ N)⁻¹ ≤ (c⁻¹) ^ N * h ^ N := by
  rw [← mul_pow, ← inv_pow]
  gcongr
  rw [show c⁻¹ * h = (c / h)⁻¹ by field_simp, abs_div, abs_of_pos hh]
  gcongr
  have : c / h ≤ |a| / h := by gcongr
  linarith

/-- `g(a/h) = O(h^N)` for `a ≥ c`. -/
theorem gSm_far_pos (hk : IsSmoother t₀ k) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → ∀ a, c ≤ a → |gSm k (a / h)| ≤ A * h ^ N := by
  obtain ⟨A, hA, h1⟩ := gSm_decay_pos hk N
  refine ⟨A * c⁻¹ ^ N, by positivity, fun h hh a ha => ?_⟩
  have ha0 : 0 < a := hc.trans_le ha
  have h2 := h1 (a / h) (by positivity)
  have h3 := inv_one_add_pow_le hc hh (ha.trans (le_abs_self a)) N
  rw [abs_of_pos (by positivity : 0 < a / h)] at h3
  rw [mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 hA)

/-- `g(a/h) = 1 + O(h^N)` for `a ≤ -c`. -/
theorem gSm_far_neg (hk : IsSmoother t₀ k) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → ∀ a, a ≤ -c → |gSm k (a / h) - 1| ≤ A * h ^ N := by
  obtain ⟨A, hA, h1⟩ := gSm_far_pos hk hc N
  refine ⟨A, hA, fun h hh a ha => ?_⟩
  have := h1 h hh (-a) (by linarith)
  rwa [neg_div, gSm_neg, abs_sub_comm] at this

/-- `Q_l(a/h) = O(h^N)` for `|a| ≥ c`. -/
theorem Qsm_far (hk : IsSmoother t₀ k) (n : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → ∀ a, c ≤ |a| → ‖Qsm k n (a / h)‖ ≤ A * h ^ N := by
  obtain ⟨A, hA, h1⟩ := Qsm_decay hk n N
  refine ⟨A * c⁻¹ ^ N, by positivity, fun h hh a ha => ?_⟩
  rw [mul_assoc]
  exact (h1 _).trans (mul_le_mul_of_nonneg_left (inv_one_add_pow_le hc hh ha N) hA)

/-! ### Kernels -/

/-- The kernel of a band limited probability density is determined by its transform. -/
theorem kapOf_eq_of_hatR {κ : ℝ → ℝ} (hc : Continuous κ) (hi : Integrable κ)
    (hk : IsSmoother t₀ k) (h : ∀ t, hatR κ t = (k t : ℂ)) : κ = kapOf k := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ∀ u, 𝓕 (fun x => (κ x : ℂ)) u = (k (2 * Real.pi * u) : ℂ) := fun u => by
    rw [← h, hatR_eq_fourier_smoother]
    field_simp
  have h2 : Integrable (𝓕 fun x => (κ x : ℂ)) := by
    have h2 : Integrable fun t => (k t : ℂ) := hk.integrable.ofReal
    rw [funext h1]
    exact h2.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)
  have h3 := (Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq hi.ofReal h2
  funext e
  have h4 : 𝓕⁻ (𝓕 fun x => (κ x : ℂ)) e = (κ e : ℂ) := congrFun h3 e
  have h5 := Measure.integral_comp_mul_left
    (fun t : ℝ => (k t : ℂ) * cexp (I * ((t * e : ℝ) : ℂ))) (2 * Real.pi)
  have h6 : (κ e : ℂ) = (kapOf k e : ℂ) := by
    rw [abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h5
    rw [kapOf_eq_osc hk, ← h4, Real.fourierInv_eq', ← h5]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [h1, smul_eq_mul, mul_comm]
    congr 2
    change ((2 * Real.pi * (e * t) : ℝ) : ℂ) * I = _
    push_cast; ring
  exact_mod_cast h6

/-- The transform of a kernel is a smoother: `k = κ^` is real, smooth, even, `k(0) = 1`, and
`g = ∫_·^∞ κ`, `v = ∫ s² κ` are the same functions of `κ` and of `k`. -/
theorem _root_.NextOrder.IsKernel.smoother {κ : ℝ → ℝ} {T : ℝ} (_hT : 0 < T) (h : IsKernel κ T) :
    ∃ k : ℝ → ℝ, IsSmoother T k ∧ (∀ t, hatR κ t = (k t : ℂ)) ∧ gOf κ = gSm k ∧
      varK κ = vSm k := by
  have hi : Integrable κ := by
    refine (integrable_norm_iff h.band.cont.aestronglyMeasurable).1 ?_
    simpa using h.band.moments 0
  have hre := hatR_of_even h.even hi
  have hsm : ContDiff ℝ ∞ (hatR κ) := by
    have h1 : ContDiff ℝ ∞ (𝓕 fun x => (κ x : ℂ)) :=
      Real.contDiff_fourier (N := ⊤) fun n _ => by simpa using h.band.moments n
    rw [funext (hatR_eq_fourier_smoother κ)]
    exact h1.comp (contDiff_const.mul contDiff_id)
  let k : ℝ → ℝ := fun t => ∫ x, Real.cos (t * x) * κ x
  have hk : IsSmoother T k := by
    refine ⟨?_, fun t => by simp [k], fun t ht => ?_, by simpa [k] using h.mass⟩
    · have : k = fun t => (hatR κ t).re := by funext t; rw [hre, Complex.ofReal_re]
      rw [this]
      exact Complex.reCLM.contDiff.comp hsm
    · have := h.support t ht
      rw [hre] at this
      exact_mod_cast this
  have hκ := kapOf_eq_of_hatR h.band.cont hi hk hre
  refine ⟨k, hk, hre, ?_, ?_⟩
  · rw [gSm_eq_gOf hk, ← hκ]
  · rw [vSm_eq_varK hk, ← hκ]

end Op

end NextOrder
