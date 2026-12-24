module

public import NextOrder.Assembly.Calculus
public import Kinetic.Core.Multiplier
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Point evaluation for Fourier multipliers with symbols in `L²`

`symL m` is the `L²` function with the Fourier transform `m`; `(m(D)u)(x) = ⟨shift x (symL m), u⟩`.
The free resolvent `(-h²∂²+c)⁻¹` in one dimension is an example.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform
open Kinetic (fourierMul mulFn testC)
open scoped InnerProductSpace ComplexConjugate Real ENNReal SchwartzMap Laplacian ContDiff

namespace NextOrder.Fourth.OV

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open Classical in
/-- The `L²` function with the Fourier transform `m`. -/
def symL (m : E → ℂ) : Lp ℂ 2 (volume : Measure E) :=
  if hm : MemLp m 2 (volume : Measure E) then 𝓕⁻ hm.toLp else 0

theorem fourier_symL_ae {m : E → ℂ} (hm : MemLp m 2 (volume : Measure E)) :
    (𝓕 (symL m) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] m := by
  rw [symL, dite_eq_left hm, fourier_fourierInv_eq]
  exact hm.coeFn_toLp

/-- **Point evaluation**, for Schwartz functions: `𝓕⁻(m 𝓕ψ)(x) = ⟨shift x (symL m̄), ψ⟩`. -/
theorem inner_shift_symL {m : E → ℝ} (hm : MemLp (fun ξ => (m ξ : ℂ)) 2 (volume : Measure E))
    (φ ψ : 𝓢(E, ℂ)) (h : ∀ ξ, 𝓕 φ ξ = m ξ * 𝓕 ψ ξ) (x : E) :
    ⟪Kinetic.shift x (symL fun ξ => (m ξ : ℂ)), ψ.toLp 2⟫_ℂ = φ x := by
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  have h1 : φ x = ∫ ξ, 𝐞 ⟪ξ, x⟫_ℝ • 𝓕 φ ξ := by
    have a1 : (𝓕⁻ (𝓕 φ) : 𝓢(E, ℂ)) = φ := FourierTransform.fourierInv_fourier_eq φ
    conv_lhs => rw [← a1, SchwartzMap.fourierInv_coe]
    exact Real.fourierInv_eq _ _
  rw [h1]
  refine integral_congr_ae ?_
  have h2 : (𝓕 (ψ.toLp 2) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] (𝓕 ψ : 𝓢(E, ℂ)) := by
    rw [SchwartzMap.toLp_fourier_eq]; exact SchwartzMap.coeFn_toLp _ two_ne_zero _
  filter_upwards [Kinetic.fourier_shift_ae x (symL fun ξ => (m ξ : ℂ)), fourier_symL_ae hm, h2]
    with ξ a1 a2 a3
  rw [a1, a2, a3, h]
  simp only [smul_eq_mul, RCLike.inner_apply, map_mul, conj_ofReal, Circle.smul_def]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, real_inner_comm]
  ring

/-- Multipliers on Schwartz functions. -/
theorem fourierMul_schwartz {m : E → ℝ} (hinf : MemLp (fun ξ => (m ξ : ℂ)) ∞ (volume : Measure E))
    {φ ψ : 𝓢(E, ℂ)} (hφ : ∀ ξ, 𝓕 φ ξ = m ξ * 𝓕 ψ ξ) :
    fourierMul (fun ξ => (m ξ : ℂ)) (ψ.toLp 2) = φ.toLp 2 := by
  refine Kinetic.fourier_injective (Lp.ext ?_)
  refine (Kinetic.fourier_fourierMul_ae hinf _).trans ?_
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ : 𝓢(E, ℂ)) (p := 2) two_ne_zero volume,
    SchwartzMap.coeFn_toLp (𝓕 φ : 𝓢(E, ℂ)) (p := 2) two_ne_zero volume] with ξ a1 a2
  rw [a1, a2, hφ, smul_eq_mul]

/-- On `L¹ ∩ L²` the inverse transform in `L²` is given by the integral. -/
theorem fourierInv_toLp_ae {f : E → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 (volume : Measure E)) :
    (𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f := by
  have hL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := by
    simpa using (continuous_inner (𝕜 := ℝ) (E := E)).neg
  have hc : Continuous (𝓕⁻ f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgc => ?_
  let G : 𝓢(E, ℂ) := testC g hg hgc
  have hG : ∀ x, G x = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, G x • (𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) x = ∫ x, 𝓕⁻ G x • f x := by
    have := congrArg (fun T : 𝓢'(E, ℂ) => T G)
      (Lp.fourierInv_toTemperedDistribution_eq (h2.toLp f))
    simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have e2 : ∫ x, 𝓕⁻ G x • f x = ∫ x, G x • 𝓕⁻ f x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := -innerₗ E) Real.continuous_fourierChar hL (SchwartzMap.integrable G) h1
    have h3 : (-innerₗ E).flip = -innerₗ E := by
      ext x y; simp [real_inner_comm]
    rw [h3] at h
    rw [SchwartzMap.fourierInv_coe]
    exact h
  have e3 := e1.trans e2
  simpa only [hG, Complex.coe_smul] using e3

/-- **Point evaluation**: `(m(D)u)(x) = ⟨shift x (symL m), u⟩` for real `m ∈ L² ∩ L^∞`. -/
theorem fourierMul_ae_eq_shift {m : E → ℝ}
    (h2 : MemLp (fun ξ => (m ξ : ℂ)) 2 (volume : Measure E))
    (hinf : MemLp (fun ξ => (m ξ : ℂ)) ∞ (volume : Measure E))
    (u : Lp ℂ 2 (volume : Measure E)) :
    fourierMul (fun ξ => (m ξ : ℂ)) u =ᵐ[volume]
      fun x => ⟪Kinetic.shift x (symL fun ξ => (m ξ : ℂ)), u⟫_ℂ := by
  set v : Lp ℂ 2 (volume : Measure E) := 𝓕 u with hv
  have i1 : Integrable fun ξ => (m ξ : ℂ) * v ξ := h2.integrable_mul (Lp.memLp v)
  have i2 : MemLp (fun ξ => (m ξ : ℂ) * v ξ) 2 (volume : Measure E) :=
    (MemLp.mul (r := 2) (Lp.memLp v) hinf).ae_eq (.of_forall fun _ => mul_comm _ _)
  have e1 : fourierMul (fun ξ => (m ξ : ℂ)) u = 𝓕⁻ (i2.toLp) := by
    refine Kinetic.fourier_injective ?_
    rw [fourier_fourierInv_eq]
    refine Lp.ext ((Kinetic.fourier_fourierMul_ae hinf u).trans ?_)
    exact i2.coeFn_toLp.symm
  rw [e1]
  refine (fourierInv_toLp_ae i1 i2).trans (.of_forall fun x => ?_)
  beta_reduce
  rw [← Lp.inner_fourier_eq, L2.inner_def, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [Kinetic.fourier_shift_ae x (symL fun ξ => (m ξ : ℂ)), fourier_symL_ae h2]
    with ξ a1 a2
  rw [a1, a2]
  simp only [smul_eq_mul, RCLike.inner_apply, map_mul, conj_ofReal, Circle.smul_def]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, real_inner_comm]
  ring

end General

/-! ## The free resolvent in one dimension -/

/-- The symbol of `(-h²∂² + c)⁻¹`. -/
def a0 (h c t : ℝ) : ℝ := ((2*π*h*t)^2 + c)⁻¹

theorem abs_a0_le {h c : ℝ} (hc : 0 < c) (t : ℝ) : |a0 h c t| ≤ c⁻¹ := by
  rw [a0, abs_of_nonneg (by positivity)]
  exact inv_anti₀ hc (by nlinarith [sq_nonneg (2*π*h*t)])

theorem continuous_a0 {h c : ℝ} (hc : 0 < c) : Continuous (a0 h c) := by
  unfold a0
  exact (by fun_prop : Continuous fun t : ℝ => (2*π*h*t)^2 + c).inv₀ fun t => by positivity

theorem memLp_top_a0 {h c : ℝ} (hc : 0 < c) :
    MemLp (fun t => (a0 h c t : ℂ)) ∞ (volume : Measure ℝ) :=
  Kinetic.memLp_top_ofReal (continuous_a0 hc).measurable (abs_a0_le hc)

theorem memLp_two_a0 {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    MemLp (fun t => (a0 h c t : ℂ)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun t => (a0 h c t : ℂ)) (volume : Measure ℝ) :=
    (continuous_ofReal.comp (continuous_a0 hc)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have h1 : Integrable (fun t : ℝ => c⁻¹ * c⁻¹ * (1 + ((2*π*h/√c) * t)^2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  refine h1.mono' ((hm.norm.pow 2)) (.of_forall fun t => ?_)
  have e1 : a0 h c t = c⁻¹ * (1 + ((2*π*h/√c) * t)^2)⁻¹ := by
    have h3 : ((2*π*h/√c) * t)^2 = (2*π*h)^2/c * t^2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
    rw [← mul_inv, a0, h3]; congr 1; field_simp; ring
  have e2 : ‖‖(a0 h c t : ℂ)‖^2‖ = |a0 h c t| * a0 h c t := by
    have : 0 ≤ a0 h c t := by unfold a0; positivity
    rw [norm_pow, norm_norm, norm_real, Real.norm_eq_abs, abs_of_nonneg this]; ring
  rw [e2, mul_assoc, ← e1]
  exact mul_le_mul_of_nonneg_right (abs_a0_le hc t) (by unfold a0; positivity)

theorem a0_temperate {h c : ℝ} (hc : 0 < c) : (a0 h c).HasTemperateGrowth := by
  have h1 := (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1))
  have h2 : a0 h c = fun t => c⁻¹ * (1 + ‖(2*π*h/√c) • t‖^2) ^ (-1:ℝ) := by
    funext t
    have h3 : ‖(2*π*h/√c) • t‖^2 = (2*π*h)^2/c * t^2 := by
      rw [Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt hc.le]
    rw [Real.rpow_neg_one, ← mul_inv, a0, h3]
    congr 1; field_simp; ring
  rw [h2]
  exact (Function.HasTemperateGrowth.const c⁻¹).mul
    (h1.comp ((2*π*h/√c) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)

/-- `(-h²∂² + c)⁻¹ψ`. -/
def phi (h c : ℝ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ (a0 h c) ψ

theorem fourier_phi {h c : ℝ} (hc : 0 < c) (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (phi h c ψ) ξ = a0 h c ξ * 𝓕 ψ ξ := by
  rw [phi, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (a0_temperate hc)]
  exact real_smul

/-- `-h²φ'' + cφ = ψ`. -/
theorem phi_eq {h c : ℝ} (hc : 0 < c) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    -(h:ℂ)^2 * iteratedDeriv 2 (phi h c ψ) x + c * phi h c ψ x = ψ x := by
  set φ := phi h c ψ with hφ
  have t1 : (fun ξ : ℝ => ‖ξ‖^2).HasTemperateGrowth := by fun_prop
  have t2 := a0_temperate (h := h) hc
  have key : (h^2*(2*π)^2) • SchwartzMap.smulLeftCLM ℂ ((fun ξ : ℝ => ‖ξ‖^2) * a0 h c)
        (𝓕 ψ : 𝓢(ℝ, ℂ)) + c • SchwartzMap.smulLeftCLM ℂ (a0 h c) (𝓕 ψ : 𝓢(ℝ, ℂ)) =
      (𝓕 ψ : 𝓢(ℝ, ℂ)) := by
    ext ξ
    rw [add_apply, smul_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (t1.mul t2), SchwartzMap.smulLeftCLM_apply_apply t2,
      smul_smul, smul_smul, ← add_smul]
    have : h^2*(2*π)^2 * ((fun ξ : ℝ => ‖ξ‖^2) * a0 h c) ξ + c * a0 h c ξ = 1 := by
      have h0 : (2*π*h*ξ)^2 + c ≠ 0 := by positivity
      simp only [Pi.mul_apply, a0, Real.norm_eq_abs, sq_abs]
      field_simp
    rw [this, one_smul]
  have h2 : (-h^2) • Δ φ + c • φ = ψ := by
    have k1 := congrArg (fourierInvCLM ℝ 𝓢(ℝ, ℂ)) key
    rw [map_add, map_smul, map_smul] at k1
    have e1 : Δ φ = -(2*π)^2 • (SchwartzMap.fourierMultiplierCLM ℂ
        ((fun ξ : ℝ => ‖ξ‖^2) * a0 h c) ψ) := by
      rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, hφ, phi,
        SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply t1 t2]
    rw [e1, smul_smul]
    have e2 : -h^2 * -(2*π)^2 = h^2*(2*π)^2 := by ring
    rw [e2]
    have e3 : fourierInvCLM ℝ 𝓢(ℝ, ℂ) (𝓕 ψ : 𝓢(ℝ, ℂ)) = ψ := by
      rw [FourierTransform.fourierInvCLM_apply]
      exact FourierTransform.fourierInv_fourier_eq ψ
    rw [e3] at k1
    exact k1
  have h3 := congrArg (fun f : 𝓢(ℝ, ℂ) => f x) h2
  simp only [add_apply, smul_apply,
    SchwartzMap.laplacian_apply, InnerProductSpace.laplacian_eq_iteratedDeriv_real, real_smul] at h3
  rw [← h3]; push_cast; ring

end NextOrder.Fourth.OV
