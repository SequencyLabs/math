/-
Kinetic energy at prescribed density: Fourier multipliers with a smooth symbol as convolutions.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.MultiplierAux

/-!
# Fourier multipliers with a Schwartz symbol

`E` is a finite-dimensional real inner product space and `m : 𝓢(E, ℂ)` a Schwartz function, with
kernel `𝓕⁻ m`, again a Schwartz function.  `checkLp m` is the kernel as an element of `L²`, and
`shift z (checkLp m)` is the function `y ↦ (𝓕⁻ m)(y - z)`.

For a smooth `S : E → ℝ` with compact support take `m = testC S h hc`.  Then
`fourierMul (testC S h hc)` and `fourierMul (fun ξ => (S ξ : ℂ))` are equal by `rfl`.

* `fourierMul_ae_eq_convolution`: `m(p) f` is almost everywhere the convolution of `𝓕⁻ m` with `f`.
* `fourierMul_ae_eq_inner`: for real `m` it is almost everywhere `z ↦ ⟨shift z (checkLp m), f⟩`,
  which is continuous and, at every `z`, equal to that convolution (`inner_shift_checkLp`).
* `inner_sandwich`: `⟨f, m(p) a m'(p) h⟩` as an integral over positions.
* `sandwich_ae_eq_integral`: `m(p) a m'(p)` as an integral operator.
* `inner_shift_checkLp_fourierMul`: matrix elements of `g(p)` between such functions.
* `patchOp θ S a` is the self-adjoint operator `θ(p) - S(p) a S(p)`, with its norm bound, its
  differences in `a`, constant `a`, translations, and its quadratic form.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ## Convolution -/

section Convolution

/-- Pointwise convergence of `κ ⋆ f_n` for `κ ∈ L²` and `f_n → f` in `L²`. -/
theorem tendsto_convolution {κ : E → ℂ} (hκ : MemLp κ 2) {fn : ℕ → E → K} {f : E → K}
    (hfn : ∀ n, MemLp (fn n) 2) (hf : MemLp f 2)
    (hD : Filter.Tendsto (fun n => eLpNorm (fun t => fn n t - f t) 2 volume) Filter.atTop (nhds 0))
    (x : E) : Filter.Tendsto (fun n => ∫ t, κ t • fn n (x - t)) Filter.atTop
      (nhds (∫ t, κ t • f (x - t))) := by
  have mp : MeasurePreserving (fun t : E => x - t) volume volume :=
    Measure.measurePreserving_sub_left _ x
  have mφ : ∀ n, MemLp (fun t => fn n (x - t)) 2 volume := fun n =>
    (hfn n).comp_measurePreserving mp
  have mf : MemLp (fun t => f (x - t)) 2 volume := hf.comp_measurePreserving mp
  refine tendsto_integral_of_L1' _ (Filter.Eventually.of_forall fun n =>
    memLp_one_iff_integrable.1 (hκ.smul (mφ n))) ?_
  have h3 := ENNReal.Tendsto.const_mul (a := eLpNorm κ 2 volume) hD (Or.inr hκ.eLpNorm_ne_top)
  rw [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) ?_
  intro n
  have e1 : eLpNorm (fun t => fn n t - f t) 2 volume =
      eLpNorm (fun t => fn n (x - t) - f (x - t)) 2 volume :=
    (eLpNorm_comp_measurePreserving ((hfn n).sub hf).aestronglyMeasurable mp).symm
  have e2 : ((fun t => κ t • fn n (x - t)) - fun t => κ t • f (x - t)) =
      κ • fun t => fn n (x - t) - f (x - t) := by
    ext t; simp [smul_sub]
  change eLpNorm ((fun t => κ t • fn n (x - t)) - fun t => κ t • f (x - t)) 1 volume ≤ _
  rw [e2]
  simp only [e1]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hκ.aestronglyMeasurable
    ((mφ n).sub mf).aestronglyMeasurable

/-- A bounded operator on `L²` that acts on Schwartz functions as convolution with `κ ∈ L²` does so
on all of `L²`. -/
theorem ae_eq_convolution_of_schwartz {κ : E → ℂ} (hκ : MemLp κ 2)
    (T : Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E))
    (hT : ∀ φ : 𝓢(E, K), T (φ.toLp 2) =ᵐ[volume] fun x => ∫ t, κ t • φ (x - t))
    (f : Lp K 2 (volume : Measure E)) : T f =ᵐ[volume] fun x => ∫ t, κ t • f (x - t) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) K 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨y, hy, hyl⟩ := mem_closure_iff_seq_limit.1 (hd f)
  choose φ hφ using hy
  have hφ' : ∀ n, (φ n).toLp 2 = y n := hφ
  have hl2 : Filter.Tendsto (fun n => T (y n)) Filter.atTop (nhds (T f)) :=
    (T.continuous.tendsto f).comp hyl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hl2).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure E), ∀ n, T (y n) x = ∫ t, κ t • φ n (x - t) := by
    rw [ae_all_iff]
    intro n
    rw [← hφ' n]
    exact hT (φ n)
  have hD : Filter.Tendsto (fun n => eLpNorm (fun t => φ n t - f t) 2 volume) Filter.atTop
      (nhds 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hyl).congr fun n => eLpNorm_congr_ae ?_
    rw [← hφ' n]
    filter_upwards [(φ n).coeFn_toLp two_ne_zero volume] with t ht
    exact congrArg (· - f t) ht
  have hpt := tendsto_convolution hκ (fun n => (φ n).memLp 2 two_ne_zero) (Lp.memLp f) hD
  filter_upwards [hae, hall] with x h1 h2
  exact tendsto_nhds_unique h1 (((hpt x).comp hns.tendsto_atTop).congr fun n => (h2 (ns n)).symm)

/-- A Schwartz function is in `L^∞`. -/
theorem memLp_top_schwartz (m : 𝓢(E, ℂ)) : MemLp m ∞ (volume : Measure E) :=
  m.memLp ∞ ENNReal.top_ne_zero

variable [CompleteSpace K]

/-- For a Schwartz symbol `m` and every `f ∈ L²`, `m(p) f` is the convolution of the kernel `𝓕⁻ m`
with `f`, almost everywhere. -/
theorem fourierMul_ae_eq_convolution (m : 𝓢(E, ℂ)) (f : Lp K 2 (volume : Measure E)) :
    fourierMul m f =ᵐ[volume] fun z => ∫ t, (𝓕⁻ m) t • f (z - t) := by
  refine ae_eq_convolution_of_schwartz ((𝓕⁻ m).memLp 2 two_ne_zero) _ (fun φ => ?_) f
  set c := SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] K →L[ℂ] K) (𝓕⁻ m) φ
    with hc
  have e : fourierMul m (φ.toLp 2) = c.toLp 2 := by
    refine fourier_injective ?_
    rw [SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [fourier_fourierMul_ae (memLp_top_schwartz m) (φ.toLp 2),
      (𝓕 φ).coeFn_toLp two_ne_zero volume, (𝓕 c).coeFn_toLp two_ne_zero volume] with ξ h1 h3 h4
    rw [h1, SchwartzMap.toLp_fourier_eq, h3, h4, hc, SchwartzMap.fourier_convolution,
      fourier_fourierInv_eq]
    rfl
  rw [e]
  filter_upwards [c.coeFn_toLp two_ne_zero volume] with x hx
  rw [hx, hc, SchwartzMap.convolution_apply]
  rfl

/-- The same with the kernel written as `(𝓕⁻ m)(z - y)`. -/
theorem fourierMul_ae_eq_integral (m : 𝓢(E, ℂ)) (f : Lp K 2 (volume : Measure E)) :
    fourierMul m f =ᵐ[volume] fun z => ∫ y, (𝓕⁻ m) (z - y) • f y := by
  filter_upwards [fourierMul_ae_eq_convolution m f] with z h
  rw [h, ← integral_sub_left_eq_self _ volume z]
  simp only [sub_sub_cancel]

end Convolution

/-! ## The kernel as an element of `L²` -/

section Kernel

/-- The inverse Fourier transform of the Schwartz function `m`, as an element of `L²`. -/
def checkLp (m : 𝓢(E, ℂ)) : Lp ℂ 2 (volume : Measure E) := (𝓕⁻ m).toLp 2

theorem checkLp_ae (m : 𝓢(E, ℂ)) : checkLp m =ᵐ[volume] fun y => (𝓕⁻ m) y :=
  (𝓕⁻ m).coeFn_toLp two_ne_zero volume

theorem shift_checkLp_ae (m : 𝓢(E, ℂ)) (z : E) :
    shift z (checkLp m) =ᵐ[volume] fun y => (𝓕⁻ m) (y - z) := by
  filter_upwards [shift_ae z (checkLp m),
    (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae_eq_comp (checkLp_ae m)]
    with y h1 h2
  exact h1.trans h2

/-- The Fourier transform of `checkLp m` is `m`. -/
theorem fourier_checkLp_ae (m : 𝓢(E, ℂ)) :
    (𝓕 (checkLp m) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] m := by
  rw [checkLp, SchwartzMap.toLp_fourier_eq, fourier_fourierInv_eq]
  exact m.coeFn_toLp two_ne_zero volume

/-- If `m = 0` outside `A`, then every translate of `checkLp m` has its Fourier transform
supported in `A`. -/
theorem fourier_shift_checkLp_eq_zero {A : Set E} {m : 𝓢(E, ℂ)} (h : ∀ ξ, ξ ∉ A → m ξ = 0)
    (z : E) : ∀ᵐ ξ, ξ ∉ A → (𝓕 (shift z (checkLp m)) : Lp ℂ 2 (volume : Measure E)) ξ = 0 := by
  refine fourier_shift_eq_zero ?_ z
  filter_upwards [fourier_checkLp_ae m] with ξ h1 hA
  rw [h1, h ξ hA]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conj_testC (φ : E → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ξ : E) :
    conj (testC φ h hc ξ) = testC φ h hc ξ := by
  rw [testC_apply, Complex.conj_ofReal]

/-- For real `m`: `(𝓕⁻ m)(-z)` is the conjugate of `(𝓕⁻ m)(z)`. -/
theorem fourierInv_neg_eq_conj {m : 𝓢(E, ℂ)} (hm : ∀ ξ, conj (m ξ) = m ξ) (z : E) :
    (𝓕⁻ m) (-z) = conj ((𝓕⁻ m) z) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, hm, inner_neg_right, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- A translation of the symbol by `c` multiplies the kernel by the phase `e(c·z)`. -/
theorem fourierInv_of_translate {m m₀ : 𝓢(E, ℂ)} {c : E} (h : ∀ ξ, m ξ = m₀ (ξ - c)) (z : E) :
    (𝓕⁻ m) z = (Real.fourierChar (inner ℝ c z) : ℂ) * (𝓕⁻ m₀) z := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    Real.fourierInv_eq,
    ← integral_sub_right_eq_self (fun ξ => Real.fourierChar (inner ℝ ξ z) • m₀ ξ) c,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [h, Circle.smul_def, smul_eq_mul]
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_left, add_sub_cancel]

theorem integrable_kernel_mul (m : 𝓢(E, ℂ)) (f : Lp ℂ 2 (volume : Measure E)) (z : E) :
    Integrable fun y => (𝓕⁻ m) (z - y) * f y :=
  memLp_one_iff_integrable.1 ((((𝓕⁻ m).memLp 2 two_ne_zero volume).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume z)).mul (p := 2) (q := 2) (r := 1) (Lp.memLp f))

/-- For real `m`, at **every** `z`, the inner product with the translate of the kernel is the
convolution. -/
theorem inner_shift_checkLp {m : 𝓢(E, ℂ)} (hm : ∀ ξ, conj (m ξ) = m ξ) (z : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ⟪shift z (checkLp m), f⟫_ℂ = ∫ y, (𝓕⁻ m) (z - y) * f y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [shift_checkLp_ae m z] with y h1
  rw [h1, RCLike.inner_apply, ← fourierInv_neg_eq_conj hm, neg_sub, mul_comm]

/-- For real `m`, `(m(p) f)(z) = ⟨shift z (checkLp m), f⟩` for almost every `z`. -/
theorem fourierMul_ae_eq_inner {m : 𝓢(E, ℂ)} (hm : ∀ ξ, conj (m ξ) = m ξ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    fourierMul m f =ᵐ[volume] fun z => ⟪shift z (checkLp m), f⟫_ℂ := by
  filter_upwards [fourierMul_ae_eq_integral m f] with z h
  rw [h, inner_shift_checkLp hm]
  rfl

theorem continuous_inner_shift (g f : Lp K 2 (volume : Measure E)) :
    Continuous fun z => ⟪shift z g, f⟫_ℂ :=
  (continuous_shift g).inner continuous_const

theorem norm_inner_shift_le (g f : Lp K 2 (volume : Measure E)) (z : E) :
    ‖⟪shift z g, f⟫_ℂ‖ ≤ ‖g‖ * ‖f‖ := by
  simpa using norm_inner_le_norm (𝕜 := ℂ) (shift z g) f

theorem memLp_inner_shift_checkLp {m : 𝓢(E, ℂ)} (hm : ∀ ξ, conj (m ξ) = m ξ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun z => ⟪shift z (checkLp m), f⟫_ℂ) 2 (volume : Measure E) :=
  (memLp_congr_ae (fourierMul_ae_eq_inner hm f)).1 (Lp.memLp _)

/-- `∫ |⟨shift z (checkLp m), f⟩|² dz = ‖m(p) f‖²` for real `m`. -/
theorem integral_norm_sq_inner_shift_checkLp {m : 𝓢(E, ℂ)} (hm : ∀ ξ, conj (m ξ) = m ξ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ z, ‖⟪shift z (checkLp m), f⟫_ℂ‖ ^ 2 = ‖fourierMul m f‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [fourierMul_ae_eq_inner hm f] with z h
  rw [h]

/-! ## The integral kernel of `m(p) a m'(p)` -/

/-- `(z, y) ↦ A(z) k(z - y) f(y)` is integrable on the product for `A ∈ L¹`, `k = 𝓕⁻ m` and
`f ∈ L²`. -/
theorem integrable_mul_kernel_mul {A : E → ℂ} (hA : Integrable A) (m : 𝓢(E, ℂ))
    (f : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun p : E × E => A p.1 * (𝓕⁻ m) (p.1 - p.2) * f p.2) (volume.prod volume) := by
  have hF : Integrable fun y => ‖f y‖ ^ 2 := (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hG : Integrable fun y => ‖(𝓕⁻ m) (-y)‖ ^ 2 :=
    (((𝓕⁻ m).memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero).comp_neg
  have h1 := (hA.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hG).swap
  have h2 := hA.norm.mul_prod hF
  refine ((h1.add h2).div_const 2).mono' ?_ (.of_forall fun p => ?_)
  · refine (hA.aestronglyMeasurable.comp_fst.mul ?_).mul (Lp.aestronglyMeasurable f).comp_snd
    exact ((𝓕⁻ m).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · simp only [Pi.add_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, neg_sub,
      ContinuousLinearMap.mul_apply', norm_mul]
    nlinarith [mul_nonneg (norm_nonneg (A p.1))
      (sq_nonneg (‖(𝓕⁻ m) (p.1 - p.2)‖ - ‖f p.2‖))]

/-- **The operator `m(p) a m'(p)` as an integral operator**, for Schwartz symbols `m`, `m'` with
kernels `k`, `k'` and `a ∈ L^∞`: its kernel is `∫ k(x-z) a(z) k'(z-y) dz`.  For *every* `x` the
double integral converges absolutely (`integrable_mul_kernel_mul`). -/
theorem sandwich_ae_eq_integral (m m' : 𝓢(E, ℂ)) {a : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) :
    (fourierMul m * mulFn a * fourierMul m' : Lp ℂ 2 (volume : Measure E) →L[ℂ]
      Lp ℂ 2 (volume : Measure E)) f =ᵐ[volume] fun x =>
        ∫ y, (∫ z, (𝓕⁻ m) (x - z) * a z * (𝓕⁻ m') (z - y)) * f y := by
  obtain ⟨C, -, hC⟩ := exists_bound_of_memLp_top ha
  have h1 := fourierMul_ae_eq_integral m (mulFn a (fourierMul m' f))
  filter_upwards [h1] with x hx
  have hA : Integrable fun z => (𝓕⁻ m) (x - z) * a z :=
    ((𝓕⁻ m).integrable.comp_sub_left x).mul_bdd (c := C) ha.aestronglyMeasurable hC
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hx]
  calc ∫ z, (𝓕⁻ m) (x - z) • mulFn a (fourierMul m' f) z
      = ∫ z, ∫ y, (𝓕⁻ m) (x - z) * a z * (𝓕⁻ m') (z - y) * f y := by
        refine integral_congr_ae ?_
        filter_upwards [mulFn_ae ha (fourierMul m' f), fourierMul_ae_eq_integral m' f] with z h2 h3
        rw [h2, h3, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
        simp only [smul_eq_mul, mul_assoc]
    _ = ∫ y, ∫ z, (𝓕⁻ m) (x - z) * a z * (𝓕⁻ m') (z - y) * f y :=
        integral_integral_swap (integrable_mul_kernel_mul hA m' f)
    _ = _ := by simp_rw [integral_mul_const]

/-! ## Matrix elements -/

/-- **Sandwich formula.**  For real Schwartz symbols `m`, `m'` and a bounded measurable `a`
`⟨f, m(p) a m'(p) h⟩ = ∫ a(z) conj⟨k^z, f⟩ ⟨k'^z, h⟩ dz`, where `k`, `k'` are the kernels of `m(p)`,
`m'(p)` and `k^z` is the translate by `z`.  The integrand is integrable. -/
theorem inner_sandwich {m m' : 𝓢(E, ℂ)} (hm : ∀ ξ, conj (m ξ) = m ξ)
    (hm' : ∀ ξ, conj (m' ξ) = m' ξ) {a : E → ℂ} (ha : MemLp a ∞ (volume : Measure E))
    (f h : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun z => a z * conj ⟪shift z (checkLp m), f⟫_ℂ * ⟪shift z (checkLp m'), h⟫_ℂ) ∧
      ⟪f, (fourierMul m * mulFn a * fourierMul m' :
        Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) h⟫_ℂ =
        ∫ z, a z * conj ⟪shift z (checkLp m), f⟫_ℂ * ⟪shift z (checkLp m'), h⟫_ℂ := by
  have h1 : (fun z => a z * ⟪fourierMul m f z, fourierMul m' h z⟫_ℂ) =ᵐ[volume] fun z =>
      a z * conj ⟪shift z (checkLp m), f⟫_ℂ * ⟪shift z (checkLp m'), h⟫_ℂ := by
    filter_upwards [fourierMul_ae_eq_inner hm f, fourierMul_ae_eq_inner hm' h] with z h1 h2
    rw [h1, h2, RCLike.inner_apply]
    ring
  refine ⟨(integrable_mul_inner ha _ _).congr h1, ?_⟩
  rw [← integral_congr_ae h1, ← inner_mulFn ha, inner_fourierMul_left]
  simp_rw [hm]
  rfl

/-- The sandwich formula for `S(p) a S(p)` with `S` real, smooth, of compact support, and `a` real,
bounded and measurable. -/
theorem inner_sandwich_real {S : E → ℝ} (hS : ContDiff ℝ ∞ S) (hc : HasCompactSupport S)
    {a : E → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ x, |a x| ≤ C)
    (f h : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun z => (a z : ℂ) * conj ⟪shift z (checkLp (testC S hS hc)), f⟫_ℂ *
        ⟪shift z (checkLp (testC S hS hc)), h⟫_ℂ) ∧
      ⟪f, (fourierMul (fun ξ => (S ξ : ℂ)) * mulFn (fun x => (a x : ℂ)) *
        fourierMul (fun ξ => (S ξ : ℂ)) :
          Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) h⟫_ℂ =
        ∫ z, (a z : ℂ) * conj ⟪shift z (checkLp (testC S hS hc)), f⟫_ℂ *
          ⟪shift z (checkLp (testC S hS hc)), h⟫_ℂ :=
  inner_sandwich (conj_testC S hS hc) (conj_testC S hS hc) (memLp_top_ofReal ha hC) f h

/-- Matrix elements of a multiplier `g(p)` between translates of `checkLp m` and `checkLp φ`:
`⟨m^z, g(p) φ^x⟩ = ∫ e((z - x)·ξ) conj(m(ξ)) g(ξ) φ(ξ) dξ`, with `e(t) = e^{2πit}`. -/
theorem inner_shift_checkLp_fourierMul (m φ : 𝓢(E, ℂ)) {g : E → ℂ}
    (hg : MemLp g ∞ (volume : Measure E)) (x z : E) :
    ⟪shift z (checkLp m), fourierMul g (shift x (checkLp φ))⟫_ℂ =
      ∫ ξ, (Real.fourierChar (inner ℝ (z - x) ξ) : ℂ) * (conj (m ξ) * g ξ * φ ξ) := by
  rw [← shift_fourierMul, inner_shift_shift_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [fourier_checkLp_ae m, fourier_checkLp_ae φ,
    fourier_fourierMul_ae hg (checkLp φ)] with ξ h1 h2 h3
  rw [h1, h3, h2, RCLike.inner_apply, smul_eq_mul]
  ring

/-- `m(p) φ^x = φ^x` if `m = 1` where `φ ≠ 0`; here `φ^x = shift x (checkLp φ)`. -/
theorem fourierMul_shift_checkLp_eq_self {m : E → ℂ} (hm : MemLp m ∞ (volume : Measure E))
    {φ : 𝓢(E, ℂ)} (h : ∀ ξ, φ ξ ≠ 0 → m ξ = 1) (x : E) :
    fourierMul m (shift x (checkLp φ)) = shift x (checkLp φ) :=
  fourierMul_eq_self (A := {ξ | φ ξ ≠ 0})
    (fourier_shift_checkLp_eq_zero (fun ξ hξ => by simpa using hξ) x) hm h

end Kernel

/-! ## The operator `θ(p) - S(p) a S(p)` -/

section PatchOp

/-- The bounded operator `θ(p) - S(p) a S(p)` on `L²(E; K)`, for real `θ`, `S`, `a`. -/
def patchOp [CompleteSpace K] (θ S a : E → ℝ) :
    Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E) :=
  fourierMul (fun ξ => (θ ξ : ℂ)) -
    fourierMul (fun ξ => (S ξ : ℂ)) * mulFn (fun x => (a x : ℂ)) * fourierMul fun ξ => (S ξ : ℂ)

/-- Algebra of `T - S A S` in a ring. -/
theorem sub_sandwich_sub {R : Type*} [Ring R] (T S A B : R) :
    (T - S * A * S) - (T - S * B * S) = S * (B - A) * S := by noncomm_ring

/-- `‖T - S A S‖ ≤ M + b` if `‖T‖ ≤ M`, `‖S‖ ≤ 1`, `‖A‖ ≤ b`. -/
theorem norm_sub_sandwich_le {R : Type*} [NormedRing R] {T S A : R} {M b : ℝ} (hT : ‖T‖ ≤ M)
    (hS : ‖S‖ ≤ 1) (hA : ‖A‖ ≤ b) : ‖T - S * A * S‖ ≤ M + b := by
  refine (norm_sub_le _ _).trans (add_le_add hT ?_)
  have h0 : 0 ≤ b := (norm_nonneg _).trans hA
  calc ‖S * A * S‖ ≤ ‖S‖ * ‖A‖ * ‖S‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * b * 1 := by gcongr
    _ = b := by ring

variable [CompleteSpace K]

theorem isSelfAdjoint_patchOp (θ S a : E → ℝ) :
    IsSelfAdjoint (patchOp θ S a : Lp K 2 (volume : Measure E) →L[ℂ] _) :=
  IsSelfAdjoint.sub (R := Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E))
    (isSelfAdjoint_fourierMul θ) (isSelfAdjoint_sandwich S a)

theorem norm_patchOp_le {θ S a : E → ℝ} {M b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hθ : ∀ ξ, |θ ξ| ≤ M) (hS : ∀ ξ, |S ξ| ≤ 1) (ha : ∀ x, |a x| ≤ b) :
    ‖(patchOp θ S a : Lp K 2 (volume : Measure E) →L[ℂ] _)‖ ≤ M + b :=
  norm_sub_sandwich_le (R := Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E))
    (norm_fourierMul_le hM (.of_forall fun ξ => by simpa using hθ ξ))
    (norm_fourierMul_le zero_le_one (.of_forall fun ξ => by simpa using hS ξ))
    (norm_mulFn_le hb (.of_forall fun x => by simpa using ha x))

/-- `D_a - D_{a'} = S(p) (a' - a) S(p)`. -/
theorem patchOp_sub_patchOp (θ S : E → ℝ) {a a' : E → ℝ}
    (ha : MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure E))
    (ha' : MemLp (fun x => (a' x : ℂ)) ∞ (volume : Measure E)) :
    (patchOp θ S a - patchOp θ S a' : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul (fun ξ => (S ξ : ℂ)) * mulFn (fun x => ((a' x - a x : ℝ) : ℂ)) *
        fourierMul fun ξ => (S ξ : ℂ) := by
  simp_rw [Complex.ofReal_sub]
  rw [mulFn_sub ha' ha]
  exact sub_sandwich_sub _ _ _ _

/-- For a constant `s`: `θ(p) - S(p) s S(p) = (θ - s S²)(p)`. -/
theorem patchOp_const {θ S : E → ℝ} (hθ : MemLp (fun ξ => (θ ξ : ℂ)) ∞ (volume : Measure E))
    (hS : MemLp (fun ξ => (S ξ : ℂ)) ∞ (volume : Measure E)) (s : ℝ) :
    (patchOp θ S fun _ => s : Lp K 2 (volume : Measure E) →L[ℂ] _) =
      fourierMul fun ξ => ((θ ξ - s * S ξ ^ 2 : ℝ) : ℂ) := by
  have h2 := memLp_top_mul hS hS
  have h : (fun ξ => ((θ ξ - s * S ξ ^ 2 : ℝ) : ℂ)) =
      fun ξ => (θ ξ : ℂ) - s * ((S ξ : ℂ) * (S ξ : ℂ)) := by
    ext ξ
    push_cast
    ring
  rw [h, fourierMul_sub hθ (h2.const_mul _), fourierMul_const_mul, fourierMul_mul hS hS, patchOp,
    mulFn_const]
  congr 1
  ext1 f
  exact (fourierMul fun ξ => (S ξ : ℂ)).map_smul (s : ℂ) (fourierMul (fun ξ => (S ξ : ℂ)) f)

/-- Covariance under translations. -/
theorem shift_patchOp (θ S : E → ℝ) {a : E → ℝ}
    (ha : MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure E)) (x : E)
    (f : Lp K 2 (volume : Measure E)) :
    shift x (patchOp θ S a f) = patchOp θ S (fun y => a (y - x)) (shift x f) := by
  rw [patchOp, patchOp, sub_apply, sub_apply, map_sub, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, shift_fourierMul, shift_fourierMul, shift_mulFn ha,
    shift_fourierMul]

/-- If `g θ = θ` and `g S = S`, then `g(p)` acts as `1` on the left and on the right of
`θ(p) - S(p) a S(p)`. -/
theorem fourierMul_mul_patchOp {g : E → ℂ} {θ S : E → ℝ} (a : E → ℝ)
    (hg : MemLp g ∞ (volume : Measure E)) (hθ : MemLp (fun ξ => (θ ξ : ℂ)) ∞ (volume : Measure E))
    (hS : MemLp (fun ξ => (S ξ : ℂ)) ∞ (volume : Measure E))
    (h1 : ∀ ξ, g ξ * θ ξ = θ ξ) (h2 : ∀ ξ, g ξ * S ξ = S ξ) :
    fourierMul g * patchOp θ S a = (patchOp θ S a : Lp K 2 (volume : Measure E) →L[ℂ] _) ∧
      patchOp θ S a * fourierMul g = (patchOp θ S a : Lp K 2 (volume : Measure E) →L[ℂ] _) := by
  have e1 : (fourierMul g * fourierMul (fun ξ => (θ ξ : ℂ)) :
      Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E)) =
        fourierMul fun ξ => (θ ξ : ℂ) := by
    rw [← fourierMul_mul hg hθ]
    simp_rw [h1]
  have e2 : (fourierMul g * fourierMul (fun ξ => (S ξ : ℂ)) :
      Lp K 2 (volume : Measure E) →L[ℂ] Lp K 2 (volume : Measure E)) =
        fourierMul fun ξ => (S ξ : ℂ) := by
    rw [← fourierMul_mul hg hS]
    simp_rw [h2]
  have e3 := (fourierMul_commute (K := K) g fun ξ => (θ ξ : ℂ)).eq.symm.trans e1
  have e4 := (fourierMul_commute (K := K) g fun ξ => (S ξ : ℂ)).eq.symm.trans e2
  constructor
  · rw [patchOp, mul_sub, e1, ← mul_assoc, ← mul_assoc, e2]
  · rw [patchOp, sub_mul, e3, mul_assoc _ _ (fourierMul g), e4]

/-- If `S = 1` on the Fourier support `A` of `f`, then
`⟨f, (θ(p) - S(p) a S(p)) f⟩ = ∫ θ |f̂|² - ∫ a |f|²`. -/
theorem inner_patchOp_self {A : Set E} {f : Lp K 2 (volume : Measure E)}
    (hf : ∀ᵐ ξ, ξ ∉ A → (𝓕 f : Lp K 2 (volume : Measure E)) ξ = 0) {θ S a : E → ℝ}
    (hθ : MemLp (fun ξ => (θ ξ : ℂ)) ∞ (volume : Measure E))
    (hS : MemLp (fun ξ => (S ξ : ℂ)) ∞ (volume : Measure E))
    (ha : MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure E)) (h1 : ∀ ξ ∈ A, S ξ = 1) :
    ⟪f, patchOp θ S a f⟫_ℂ = (((∫ ξ, θ ξ * ‖(𝓕 f : Lp K 2 (volume : Measure E)) ξ‖ ^ 2) -
      ∫ x, a x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have h2 : fourierMul (fun ξ => (S ξ : ℂ)) f = f :=
    fourierMul_eq_self hf hS fun ξ hξ => by rw [h1 ξ hξ, Complex.ofReal_one]
  have h3 : ∀ g : Lp K 2 (volume : Measure E),
      ⟪f, fourierMul (fun ξ => (S ξ : ℂ)) g⟫_ℂ = ⟪f, g⟫_ℂ := fun g => by
    have h4 := inner_fourierMul_left (fun ξ => (S ξ : ℂ)) f g
    simp_rw [Complex.conj_ofReal] at h4
    rw [← h4, h2]
  rw [patchOp, sub_apply, inner_sub_right, mul_apply_eq_comp, mul_apply_eq_comp, h2, h3,
    (inner_fourierMul_self hθ f).2, (inner_mulFn_self ha f).2, Complex.ofReal_sub]

/-- Matrix elements of `D_a - D_{a'}` for smooth `S` with compact support, where
`D_a = θ(p) - S(p) a S(p)`. -/
theorem inner_patchOp_sub_patchOp (θ : E → ℝ) {S : E → ℝ} (hS : ContDiff ℝ ∞ S)
    (hc : HasCompactSupport S) {a a' : E → ℝ}
    (ha : MemLp (fun x => (a x : ℂ)) ∞ (volume : Measure E))
    (ha' : MemLp (fun x => (a' x : ℂ)) ∞ (volume : Measure E))
    (f h : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun z => ((a' z - a z : ℝ) : ℂ) *
        conj ⟪shift z (checkLp (testC S hS hc)), f⟫_ℂ *
          ⟪shift z (checkLp (testC S hS hc)), h⟫_ℂ) ∧
      ⟪f, (patchOp θ S a - patchOp θ S a' : Lp ℂ 2 (volume : Measure E) →L[ℂ]
        Lp ℂ 2 (volume : Measure E)) h⟫_ℂ = ∫ z, ((a' z - a z : ℝ) : ℂ) *
        conj ⟪shift z (checkLp (testC S hS hc)), f⟫_ℂ *
          ⟪shift z (checkLp (testC S hS hc)), h⟫_ℂ := by
  have hd : MemLp (fun x => ((a' x - a x : ℝ) : ℂ)) ∞ (volume : Measure E) := by
    simpa only [Complex.ofReal_sub] using memLp_top_sub ha' ha
  rw [patchOp_sub_patchOp θ S ha ha']
  exact inner_sandwich (conj_testC S hS hc) (conj_testC S hS hc) hd f h

end PatchOp

end Kinetic
