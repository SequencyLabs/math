module

public import NextOrder.Defs
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Band limited functions and smoothing kernels

* `hatR_eq_fourier`: the transform `hatR` of the paper and Mathlib's Fourier transform.
* `Band.exists_schwartz`: a band limited function with all moments is a Schwartz function.  So it is
  smooth, and its derivatives are integrable.
* `Op.exists_kernel` (node A05): there is a smoothing kernel `κ` with `κ^(t) = 0` for `|t| ≥ 1`.
  It is a multiple of `|ψ^|²` with a smooth even function `ψ` that vanishes outside `(-1/2, 1/2)`.
* `IsKernel.scale` (node A06): if `κ` is a kernel for `T`, then `κ^η` is one for `T/η`.
* `IsKernel.mollifier`: a kernel satisfies the hypotheses on the function that smooths the Bernoulli
  functions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Complex Set Filter Topology
open scoped ContDiff SchwartzMap ComplexConjugate Convolution

namespace NextOrder

/-! ## 1. The transform -/

/-- `f^(t)` is Mathlib's Fourier transform of `f` at `t/(2π)`. -/
theorem hatR_eq_fourier (f : ℝ → ℝ) (t : ℝ) :
    hatR f t = 𝓕 (fun x => (f x : ℂ)) (t / (2 * Real.pi)) := by
  rw [hatR, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

theorem fourier_eq_hatR (f : ℝ → ℝ) (w : ℝ) :
    𝓕 (fun x => (f x : ℂ)) w = hatR f (2 * Real.pi * w) := by
  rw [hatR_eq_fourier]
  field_simp

/-- `f^(0) = ∫ f`. -/
theorem hatR_zero (f : ℝ → ℝ) : hatR f 0 = ((∫ ε, f ε : ℝ) : ℂ) := by
  simp [hatR, integral_complex_ofReal]

/-- `|f^(t)| ≤ ∫ |f|`. -/
theorem norm_hatR_le (f : ℝ → ℝ) (t : ℝ) : ‖hatR f t‖ ≤ ∫ ε, |f ε| := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (.of_forall fun x => ?_)
  have : ‖cexp (-(I * t * x))‖ = 1 := by
    have h : -(I * t * x) = ((-(t * x) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, norm_exp_ofReal_mul_I]
  simp [this]

theorem hatR_const_mul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hatR (fun ε => c * f ε) t = c * hatR f t := by
  rw [hatR, hatR, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ofReal_mul, mul_assoc]

/-- The integrand of `hatR` is integrable. -/
theorem integrable_hatR {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable fun ε : ℝ => (f ε : ℂ) * cexp (-(I * t * ε)) := by
  refine hf.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => ?_)
  have h : -(I * t * x) = ((-(t * x) : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, norm_exp_ofReal_mul_I]

theorem hatR_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    hatR (fun ε => f ε - g ε) t = hatR f t - hatR g t := by
  rw [hatR, hatR, hatR, ← integral_sub (integrable_hatR hf t) (integrable_hatR hg t)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ofReal_sub, sub_mul]

/-! ## 2. Functions with all moments -/

/-- If all `|ε|^n |f|` are integrable, so are all `ε^n f`. -/
theorem integrable_pow_mul_of_moments {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ n : ℕ, Integrable fun ε => |ε| ^ n * |f ε|) (n : ℕ) :
    Integrable fun ε => ε ^ n * f ε := by
  refine (hm n).mono' (by fun_prop) (.of_forall fun x => ?_)
  simp

theorem integrable_of_moments {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ n : ℕ, Integrable fun ε => |ε| ^ n * |f ε|) : Integrable f := by
  simpa using integrable_pow_mul_of_moments hc hm 0

/-- The transform of a function with all moments is smooth. -/
theorem contDiff_hatR_of_moments {f : ℝ → ℝ} (hm : ∀ n : ℕ, Integrable fun ε => |ε| ^ n * |f ε|) :
    ContDiff ℝ ∞ (hatR f) := by
  have h : ContDiff ℝ ∞ (𝓕 fun x => (f x : ℂ)) :=
    Real.contDiff_fourier (N := ⊤) fun n _ => by simpa using hm n
  have h2 : hatR f = (𝓕 fun x => (f x : ℂ)) ∘ fun t => t / (2 * Real.pi) :=
    funext fun t => hatR_eq_fourier f t
  rw [h2]
  exact h.comp (contDiff_id.div_const _)

namespace Band

variable {f f₁ f₂ : ℝ → ℝ}

theorem integrable_pow_mul (h : Band f) (n : ℕ) : Integrable fun ε => ε ^ n * f ε :=
  integrable_pow_mul_of_moments h.cont h.moments n

theorem integrable (h : Band f) : Integrable f := integrable_of_moments h.cont h.moments

/-- The transform of a band limited function is smooth. -/
theorem contDiff_hatR (h : Band f) : ContDiff ℝ ∞ (hatR f) := contDiff_hatR_of_moments h.moments

theorem continuous_hatR (h : Band f) : Continuous (hatR f) := h.contDiff_hatR.continuous

/-- A band limited function with all moments is a Schwartz function. -/
theorem exists_schwartz (h : Band f) : ∃ S : 𝓢(ℝ, ℂ), ∀ x, S x = (f x : ℂ) := by
  set F : ℝ → ℂ := fun x => (f x : ℂ) with hF
  have hs : ContDiff ℝ ∞ (𝓕 F) :=
    Real.contDiff_fourier (N := ⊤) fun n _ => by simpa [hF] using h.moments n
  have hc : HasCompactSupport (𝓕 F) := by
    have h2 : 𝓕 F = hatR f ∘ Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity) :=
      funext fun w => fourier_eq_hatR f w
    rw [h2]
    exact h.compact.comp_homeomorph _
  refine ⟨𝓕⁻ (hc.toSchwartzMap hs), fun x => ?_⟩
  have hi : Integrable (𝓕 F) := hs.continuous.integrable_of_hasCompactSupport hc
  have h3 := Continuous.fourierInv_fourier_eq (f := F) (by have := h.cont; fun_prop)
    h.integrable.ofReal hi
  rw [SchwartzMap.fourierInv_coe]
  exact congrFun h3 x

/-- Band limited functions with all moments are smooth. -/
theorem contDiff (h : Band f) : ContDiff ℝ ∞ f := by
  obtain ⟨S, hS⟩ := h.exists_schwartz
  have h2 : f = fun x => (S x).re := by ext x; simp [hS]
  rw [h2]
  exact reCLM.contDiff.comp S.smooth'

theorem integrable_deriv (h : Band f) : Integrable (deriv f) := by
  obtain ⟨S, hS⟩ := h.exists_schwartz
  have h2 : f = fun x => (S x).re := by ext x; simp [hS]
  have h3 : deriv f = fun x => (SchwartzMap.derivCLM ℝ ℂ S x).re := by
    ext x
    have h4 : HasDerivAt (fun x => (S x).re) (deriv S x).re x :=
      reCLM.hasFDerivAt.comp_hasDerivAt x (S.differentiable x).hasDerivAt
    rw [h2, h4.deriv, SchwartzMap.derivCLM_apply]
  rw [h3]
  exact (SchwartzMap.derivCLM ℝ ℂ S).integrable.re

theorem sub (h₁ : Band f₁) (h₂ : Band f₂) : Band fun ε => f₁ ε - f₂ ε where
  cont := h₁.cont.sub h₂.cont
  moments n := by
    refine ((h₁.integrable_pow_mul n).sub (h₂.integrable_pow_mul n)).norm.congr
      (.of_forall fun x => ?_)
    simp [← mul_sub]
  compact := by
    have h : hatR (fun ε => f₁ ε - f₂ ε) = hatR f₁ - hatR f₂ :=
      funext fun t => hatR_sub h₁.integrable h₂.integrable t
    rw [h]
    exact h₁.compact.sub h₂.compact

theorem const_mul (h : Band f) (c : ℝ) : Band fun ε => c * f ε where
  cont := h.cont.const_smul c
  moments n := by
    refine ((h.moments n).const_mul |c|).congr (.of_forall fun x => ?_)
    simp only [abs_mul]
    ring
  compact := by
    have h2 : hatR (fun ε => c * f ε) = fun t => (c : ℂ) * hatR f t :=
      funext fun t => hatR_const_mul c f t
    rw [h2]
    exact h.compact.mul_left

end Band

/-! ## 3. Scaling -/

theorem hatR_kscale (κ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    hatR (kscale κ η) t = hatR κ (η * t) := by
  have h1 := Measure.integral_comp_div (fun ε : ℝ => (κ ε : ℂ) * cexp (-(I * (η * t : ℝ) * ε))) η
  rw [hatR, hatR]
  rw [abs_of_pos hη] at h1
  have h2 : ∀ ε : ℝ, (kscale κ η ε : ℂ) * cexp (-(I * t * ε)) = ((η⁻¹ : ℝ) : ℂ) *
      ((κ (ε / η) : ℂ) * cexp (-(I * (η * t : ℝ) * (ε / η : ℝ)))) := fun ε => by
    have h : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    have h3 : I * (η * t : ℝ) * (ε / η : ℝ) = I * t * ε := by push_cast; field_simp
    rw [h3, kscale]
    push_cast
    ring
  simp_rw [h2]
  rw [integral_const_mul, h1, real_smul, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hη.ne']
  simp

/-- The kernel `κ^η` has mass `1`. -/
theorem integral_kscale (κ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) : ∫ s, kscale κ η s = ∫ s, κ s := by
  have h1 := Measure.integral_comp_div κ η
  simp only [kscale]
  rw [integral_const_mul, h1, abs_of_pos hη, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hη.ne',
    one_mul]

/-- The variance of `κ^η` is `η²` times the variance of `κ`. -/
theorem varK_kscale (κ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) : varK (kscale κ η) = η ^ 2 * varK κ := by
  have h1 := Measure.integral_comp_div (fun s => s ^ 2 * κ s) η
  rw [abs_of_pos hη, smul_eq_mul] at h1
  have h2 : ∀ s, s ^ 2 * kscale κ η s = η * ((s / η) ^ 2 * κ (s / η)) := fun s => by
    rw [kscale]; field_simp
  rw [varK, varK]
  simp_rw [h2]
  rw [integral_const_mul, h1]
  ring

/-- A06.  If `κ` is a kernel for `T`, then `κ^η` is a kernel for `T/η`. -/
theorem IsKernel.scale {κ : ℝ → ℝ} {T η : ℝ} (h : IsKernel κ T) (hη : 0 < η) :
    IsKernel (kscale κ η) (T / η) where
  nonneg s := mul_nonneg (inv_nonneg.2 hη.le) (h.nonneg _)
  even s := by rw [kscale, kscale, neg_div, h.even]
  band :=
    { cont := by have := h.band.cont; unfold kscale; fun_prop
      moments := fun n => by
        have h1 : Integrable fun ε : ℝ => |ε / η| ^ n * |κ (ε / η)| :=
          (h.band.moments n).comp_div hη.ne'
        refine (h1.const_mul (η ^ n * η⁻¹)).congr (.of_forall fun x => ?_)
        simp only [kscale, abs_mul, abs_div, abs_inv, abs_of_pos hη, div_pow]
        field_simp
      compact := by
        have h2 : hatR (kscale κ η) = hatR κ ∘ Homeomorph.mulLeft₀ η hη.ne' :=
          funext fun t => hatR_kscale κ hη t
        rw [h2]
        exact h.band.compact.comp_homeomorph _ }
  mass := by rw [integral_kscale κ hη, h.mass]
  support t ht := by
    rw [hatR_kscale κ hη]
    refine h.support _ ?_
    rw [abs_mul, abs_of_pos hη]
    rwa [div_le_iff₀' hη] at ht

/-! ## 4. Kernels: first properties -/

/-- The kernel of the paper satisfies the hypotheses on the function that smooths the Bernoulli
functions. -/
theorem IsKernel.mollifier {κ : ℝ → ℝ} {T : ℝ} (h : IsKernel κ T) : Mollifier κ where
  smooth := h.band.contDiff.of_le (by exact_mod_cast le_top)
  nonneg := h.nonneg
  mass := h.mass
  moment := (h.band.moments 1).congr (.of_forall fun x => by simp [abs_of_nonneg (h.nonneg x)])
  deriv_int := h.band.integrable_deriv

/-- The number `T` of a kernel is positive, since `κ^(0) = 1`. -/
theorem IsKernel.pos {κ : ℝ → ℝ} {T : ℝ} (h : IsKernel κ T) : 0 < T := by
  by_contra hT
  have h1 := h.support 0 (by simpa using hT)
  rw [hatR_zero, h.mass] at h1
  simp at h1

/-! ## 5. Existence of a kernel -/

/-- A smooth even function `≥ 0` with support in `(-1/2, 1/2)`. -/
theorem exists_even_bump : ∃ P : 𝓢(ℝ, ℂ), (∀ x, conj (P x) = P x) ∧ (∀ x, P (-x) = P x) ∧
    (∀ x, 1 / 2 ≤ |x| → P x = 0) ∧ 0 < (∫ x, P x).re := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hc : HasCompactSupport fun x => (b x : ℂ) :=
    b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hs : ContDiff ℝ ∞ fun x => (b x : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hc.toSchwartzMap hs, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · simp
  · simp [b.neg]
  · have h : b x = 0 := b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)
    simp [h]
  · have h : ∫ x, (hc.toSchwartzMap hs) x = ((∫ x, b x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; rfl
    rw [h, ofReal_re]
    exact b.integral_pos

/-- The transform of a real even function is real and even. -/
theorem fourier_real_even {P : ℝ → ℂ} (h1 : ∀ x, conj (P x) = P x) (h2 : ∀ x, P (-x) = P x)
    (w : ℝ) : 𝓕 P (-w) = 𝓕 P w ∧ conj (𝓕 P w) = 𝓕 P w := by
  have h3 : 𝓕 P (-w) = 𝓕 P w := by
    rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
    simp_rw [h2]
  refine ⟨h3, ?_⟩
  conv_rhs => rw [← h3]
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [smul_eq_mul, map_mul, h1, ← exp_conj, conj_ofReal, conj_I]
  congr 2
  push_cast
  ring

namespace Op

/-- There is a kernel for `T = 2π`. -/
theorem exists_kernel_two_pi : ∃ κ, IsKernel κ (2 * Real.pi) := by
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := exists_even_bump
  set S : 𝓢(ℝ, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) P P with hS
  have hS0 : ∀ y : ℝ, 1 ≤ |y| → S y = 0 := fun y hy => by
    rw [hS, SchwartzMap.convolution_apply, convolution_def]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    rcases le_or_gt (1 / 2) |x| with hx | hx
    · simp [hP3 x hx]
    · have h : 1 / 2 ≤ |y - x| := by
        have := abs_sub_abs_le_abs_sub y x
        linarith
      simp [hP3 _ h]
  have hE := fun w => fourier_real_even hP1 hP2 w
  set k : ℝ → ℝ := fun x => (𝓕 (P : ℝ → ℂ) x).re ^ 2 with hk
  have hkS : ∀ x, (𝓕 S) x = (k x : ℂ) := fun x => by
    have h1 : ((𝓕 (P : ℝ → ℂ) x).re : ℂ) = 𝓕 (P : ℝ → ℂ) x := conj_eq_iff_re.1 (hE x).2
    rw [hS, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, hk]
    simp only [ofReal_pow, h1]
    rw [SchwartzMap.fourier_coe]
    simp [sq]
  have hkc : Continuous k := by
    have h : k = fun x => ((𝓕 S) x).re := by ext x; simp [hkS]
    rw [h]
    exact continuous_re.comp (𝓕 S).continuous
  have hkm : ∀ n : ℕ, Integrable fun ε => |ε| ^ n * |k ε| := fun n => by
    refine ((𝓕 S).integrable_pow_mul volume n).congr (.of_forall fun x => ?_)
    simp [hkS]
  have hh : ∀ t, hatR k t = S (-(t / (2 * Real.pi))) := fun t => by
    have h1 : (fun x => (k x : ℂ)) = 𝓕 S := funext fun x => (hkS x).symm
    have h2 := Real.fourierInv_eq_fourier_neg (𝓕 (S : ℝ → ℂ)) (-(t / (2 * Real.pi)))
    rw [neg_neg] at h2
    rw [hatR_eq_fourier, h1, SchwartzMap.fourier_coe, ← h2, ← SchwartzMap.fourier_coe,
      ← SchwartzMap.fourierInv_coe]
    simp
  have hs : ∀ t, 2 * Real.pi ≤ |t| → hatR k t = 0 := fun t ht => by
    rw [hh]
    refine hS0 _ ?_
    rw [abs_neg, abs_div, abs_of_pos Real.two_pi_pos]
    exact (one_le_div Real.two_pi_pos).2 ht
  have hB : Band k :=
    ⟨hkc, hkm, HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * Real.pi)) (b := 2 * Real.pi)) fun t ht => by
        rw [mem_Icc, ← abs_le]
        by_contra h
        exact ht (hs t (le_of_not_ge h))⟩
  have hk0 : ∀ x, 0 ≤ k x := fun x => sq_nonneg _
  have hpos : 0 < ∫ x, k x := by
    rw [integral_pos_iff_support_of_nonneg hk0 hB.integrable]
    refine (hkc.isOpen_support).measure_pos _ ⟨0, ?_⟩
    have h1 : 𝓕 (P : ℝ → ℂ) 0 = ∫ x, P x := by simp [Real.fourier_real_eq_integral_exp_smul]
    rw [Function.mem_support, hk]
    simp only [h1]
    exact pow_ne_zero _ hP4.ne'
  refine ⟨fun x => (∫ x, k x)⁻¹ * k x, fun s => mul_nonneg (inv_nonneg.2 hpos.le) (hk0 s),
    fun s => ?_, hB.const_mul _, ?_, fun t ht => ?_⟩
  · simp only [hk, (hE s).1]
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · rw [hatR_const_mul, hs t ht, mul_zero]

/-- A05.  There is a smoothing kernel: a continuous even probability density `κ` with all moments
and `κ^(t) = 0` for `|t| ≥ 1`. -/
theorem exists_kernel : ∃ κ, IsKernel κ 1 := by
  obtain ⟨κ, h⟩ := exists_kernel_two_pi
  have h2 := h.scale Real.two_pi_pos
  rw [div_self Real.two_pi_pos.ne'] at h2
  exact ⟨_, h2⟩

end Op

end NextOrder
