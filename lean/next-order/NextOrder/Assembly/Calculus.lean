module

public import NextOrder.Defs
public import NextOrder.Stub.K1
public import Kinetic.Core.Bessel
public import Kinetic.Core.Evolution
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Functions of a bounded self-adjoint operator (node A02 of ASSEMBLY)

All facts are stated for a general complex Hilbert space `E` and the wrapper `fcal f A = f(A)`,
because Lean does not find the instances of the functional calculus on `L2 d`.

* `Op.inner_fcal_band`: `⟨u, f(A)v⟩ = (2π)⁻¹ ∫ f^(t) ⟨u, e^{itA}v⟩ dt` for band limited `f`.
* `Asm.fcal_*`: the rules of the calculus.  The versions with the suffix `_on` ask for hypotheses on
  `f` on the spectrum of `A` only, and `Asm.le_of_mem_spectrum` says that the spectrum is in `[c,∞)`
  if `⟨f, Af⟩ ≥ c‖f‖²`.
* `Asm.norm_mul_le_of_gap`: low energy means low momentum, abstract form.
* `Asm.orbital_ineq`: the lower bound for one orbital, abstract form.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (evol opSqrt evol_eq_cfc continuous_evol norm_sqrt_sq form_nonneg)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

/-! ## The integral over the time -/

namespace Op

section Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Fourier inversion in the convention of the paper: `f(ε) = (2π)⁻¹ ∫ f^(t) e^{itε} dt`. -/
theorem band_inversion {f : ℝ → ℝ} (hf : Band f) (ε : ℝ) :
    (f ε : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t, hatR f t * cexp (I * t * ε) := by
  set F : ℝ → ℂ := fun x => (f x : ℂ) with hF
  have h2 : 𝓕 F = hatR f ∘ Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity) :=
    funext fun w => fourier_eq_hatR f w
  have hi : Integrable (𝓕 F) := by
    rw [h2]
    exact (hf.continuous_hatR.comp (Homeomorph.continuous _)).integrable_of_hasCompactSupport
      (hf.compact.comp_homeomorph _)
  have hc : Continuous F := continuous_ofReal.comp hf.cont
  have h3 := congrFun (hc.fourierInv_fourier_eq hf.integrable.ofReal hi) ε
  change F ε = _
  have h4 := Measure.integral_comp_mul_left (fun t : ℝ => hatR f t * cexp (I * t * ε))
    (2 * Real.pi)
  rw [abs_of_pos (by positivity), real_smul] at h4
  push_cast at h4
  rw [← h3, Real.fourierInv_eq', ← h4]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change _ • 𝓕 (fun x => (f x : ℂ)) w = _
  rw [fourier_eq_hatR, smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- **Functions of a bounded operator as integrals over the time.**  If `f` is band limited, then
`⟨u, f(A)v⟩ = (2π)⁻¹ ∫ f^(t) ⟨u, e^{itA}v⟩ dt`. -/
theorem inner_fcal_band {f : ℝ → ℝ} (hf : Band f) {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (u v : E) :
    ⟪u, fcal f A v⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ * ∫ t, hatR f t * ⟪u, prop A t v⟫_ℂ := by
  have : IsStarNormal A := hA.isStarNormal
  set φ := hatR f with hφ
  have hs : HasCompactSupport φ := hf.compact
  have hc : Continuous φ := hf.continuous_hatR
  have h1 : fcal f A =
      cfc (fun z : ℂ => (2 * Real.pi : ℂ)⁻¹ * ∫ t, φ t * cexp (I * t * z)) A := by
    rw [fcal, cfc_real_eq_complex f hA]
    refine cfc_congr fun z hz => ?_
    have hz' : z = (z.re : ℂ) := hA.mem_spectrum_eq_re hz
    change ((f z.re : ℝ) : ℂ) = _
    rw [band_inversion hf, ← hz']
  have hF : Continuous (Function.uncurry fun (t : ℝ) (z : ℂ) => φ t * cexp (I * t * z)) := by
    simp only [Function.uncurry_def]; fun_prop
  have hi : ∀ t : ℝ, cfc (fun z : ℂ => φ t * cexp (I * t * z)) A = φ t • prop A t := fun t => by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [cfc_const_mul _ _ _ (by fun_prop), prop, evol_eq_cfc]
    congr 2
    funext z
    congr 1
    push_cast
    field_simp
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ R :=
    (spectrum.isCompact (𝕜 := ℂ) (a := A)).isBounded.exists_norm_le
  have hB : HasFiniteIntegral (fun t => ‖φ t‖ * Real.exp (|t| * R)) volume :=
    ((by fun_prop : Continuous fun t => ‖φ t‖ * Real.exp (|t| * R)).integrable_of_hasCompactSupport
      hs.norm.mul_right).2
  have hb : ∀ t, ∀ z ∈ spectrum ℂ A, ‖φ t * cexp (I * t * z)‖ ≤ ‖φ t‖ * Real.exp (|t| * R) :=
    fun t z hz => by
      rw [norm_mul, norm_exp]
      gcongr
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      gcongr
      exact hR z hz
  have h2 : cfc (fun z : ℂ => ∫ t, φ t * cexp (I * t * z)) A = ∫ t, φ t • prop A t := by
    rw [cfc_integral (fun (t : ℝ) (z : ℂ) => φ t * cexp (I * t * z))
      (fun t => ‖φ t‖ * Real.exp (|t| * R)) A hF.continuousOn (.of_forall hb) hB]
    exact integral_congr_ae (.of_forall hi)
  have hp : Continuous (prop A) := by unfold prop; fun_prop
  have hint : Integrable (fun t => φ t • prop A t) volume :=
    (hc.smul hp).integrable_of_hasCompactSupport hs.smul_right
  have hcont : ContinuousOn (fun z : ℂ => ∫ t, φ t * cexp (I * t * z)) (spectrum ℂ A) :=
    continuousOn_integral_of_compact_support hs.isCompact
      (f := fun (z : ℂ) (t : ℝ) => φ t * cexp (I * t * z)) (by
        simp only [Function.uncurry_def]; fun_prop)
      fun z t _ ht => by simp [image_eq_zero_of_notMem_tsupport ht]
  rw [h1, cfc_const_mul _ _ _ hcont, h2]
  change ⟪u, (2 * Real.pi : ℂ)⁻¹ • ((∫ t, φ t • prop A t) v)⟫_ℂ = _
  rw [inner_smul_right]
  congr 1
  rw [ContinuousLinearMap.integral_apply hint, ← integral_inner (hint.apply_continuousLinearMap v)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  exact inner_smul_right _ _ _

end Band

end Op

namespace Asm

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## The rules of the functional calculus -/

theorem isSelfAdjoint_fcal (f : ℝ → ℝ) (A : E →L[ℂ] E) : IsSelfAdjoint (fcal f A) :=
  cfc_predicate f A

theorem adjoint_fcal (f : ℝ → ℝ) (A : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (fcal f A) = fcal f A := (isSelfAdjoint_fcal f A).adjoint_eq

theorem fcal_nonneg_on {f : ℝ → ℝ} {A : E →L[ℂ] E} (h : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) :
    0 ≤ fcal f A := cfc_nonneg h

theorem fcal_nonneg {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) (A : E →L[ℂ] E) : 0 ≤ fcal f A :=
  fcal_nonneg_on fun x _ => h x

theorem fcal_le_one {f : ℝ → ℝ} (h : ∀ x, f x ≤ 1) (A : E →L[ℂ] E) : fcal f A ≤ 1 :=
  cfc_le_one f A fun x _ => h x

theorem fcal_congr_on {f g : ℝ → ℝ} {A : E →L[ℂ] E} (h : ∀ x ∈ spectrum ℝ A, f x = g x) :
    fcal f A = fcal g A := cfc_congr h

/-- Monotonicity in `f`; only the values on the spectrum count. -/
theorem fcal_mono_on {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {A : E →L[ℂ] E}
    (h : ∀ x ∈ spectrum ℝ A, f x ≤ g x) : fcal f A ≤ fcal g A :=
  cfc_mono h hf.continuousOn hg.continuousOn

theorem fcal_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : E →L[ℂ] E) :
    fcal (fun x => f x * g x) A = fcal f A * fcal g A :=
  cfc_mul f g A hf.continuousOn hg.continuousOn

theorem fcal_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : E →L[ℂ] E) :
    fcal (fun x => f x + g x) A = fcal f A + fcal g A :=
  cfc_add (a := A) f g hf.continuousOn hg.continuousOn

theorem fcal_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : E →L[ℂ] E) :
    fcal (fun x => f x - g x) A = fcal f A - fcal g A :=
  cfc_sub (a := A) f g hf.continuousOn hg.continuousOn

theorem fcal_const (c : ℝ) {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    fcal (fun _ => c) A = (c : ℂ) • 1 := by
  rw [fcal, cfc_const c A hA, Algebra.algebraMap_eq_smul_one]
  exact (Complex.coe_smul c (1 : E →L[ℂ] E)).symm

theorem fcal_mul_apply {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : E →L[ℂ] E)
    (u : E) : fcal (fun x => f x * g x) A u = fcal f A (fcal g A u) := by
  rw [fcal_mul hf hg]; rfl

theorem fcal_add_apply {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : E →L[ℂ] E)
    (u : E) : fcal (fun x => f x + g x) A u = fcal f A u + fcal g A u := by
  rw [fcal_add hf hg]; rfl

theorem fcal_sub_apply {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : E →L[ℂ] E)
    (u : E) : fcal (fun x => f x - g x) A u = fcal f A u - fcal g A u := by
  rw [fcal_sub hf hg]; rfl

theorem fcal_const_mul_apply {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) {A : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (u : E) : fcal (fun x => c * f x) A u = (c : ℂ) • fcal f A u := by
  rw [fcal_mul_apply continuous_const hf, fcal_const c hA]; rfl

theorem norm_fcal_le_on {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) {A : E →L[ℂ] E}
    (h : ∀ x ∈ spectrum ℝ A, |f x| ≤ c) : ‖fcal f A‖ ≤ c := norm_cfc_le hc h

theorem norm_fcal_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |f x| ≤ c) (A : E →L[ℂ] E) :
    ‖fcal f A‖ ≤ c := norm_fcal_le_on hc fun x _ => h x

theorem fcal_id {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) : fcal (fun x => x) A = A := cfc_id ℝ A hA

/-- `f(A)` commutes with everything that commutes with `A`. -/
theorem fcal_commute {A T : E →L[ℂ] E} (h : Commute A T) (f : ℝ → ℝ) :
    Commute (fcal f A) T := h.cfc_real f

theorem opSqrt_commute {N T : E →L[ℂ] E} (h : Commute N T) : Commute (opSqrt N) T := by
  rw [opSqrt, CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

/-- `√f(A) = (√f)(A)` for `f ≥ 0`. -/
theorem opSqrt_fcal {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (A : E →L[ℂ] E) :
    opSqrt (fcal f A) = fcal (fun x => √(f x)) A := by
  refine Kinetic.opSqrt_unique ?_ (fcal_nonneg (fun x => Real.sqrt_nonneg _) A)
  rw [← fcal_mul hf.sqrt hf.sqrt]
  exact fcal_congr_on fun x _ => Real.mul_self_sqrt (h0 x)

/-- If `⟨f, Af⟩ ≥ c‖f‖²` for all `f`, then the spectrum of `A` is in `[c, ∞)`. -/
theorem le_of_mem_spectrum {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {c : ℝ}
    (h : ∀ f, c * ‖f‖ ^ 2 ≤ (⟪f, A f⟫_ℂ).re) : ∀ e ∈ spectrum ℝ A, c ≤ e := by
  refine (algebraMap_le_iff_le_spectrum (a := A) hA).1 ?_
  have h1 : (algebraMap ℝ (E →L[ℂ] E)) c = (c : ℂ) • 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Complex.coe_smul c (1 : E →L[ℂ] E)).symm
  rw [h1, ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hA.sub (.smul (conj_ofReal c) (.one _)), fun f => ?_⟩
  change 0 ≤ (⟪A f - (c : ℂ) • f, f⟫_ℂ).re
  rw [inner_sub_left, inner_smul_left, conj_ofReal, sub_re, re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, ← inner_conj_symm, conj_re]
  have h2 : ((‖f‖ : ℂ) ^ 2).re = ‖f‖ ^ 2 := by norm_cast
  have h3 := h f
  change 0 ≤ _ - c * ((‖f‖ : ℂ) ^ 2).re
  rw [h2]
  linarith

/-! ## Quadratic forms -/

/-- `A + F(A) ≥ 0` if `e + F(e) ≥ 0`. -/
theorem neg_form_le_fcal {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ e, -e ≤ F e) (f : E) : -(⟪f, A f⟫_ℂ).re ≤ (⟪f, fcal F A f⟫_ℂ).re := by
  have h1 : (0 : E →L[ℂ] E) ≤ fcal (fun x => x + F x) A :=
    fcal_nonneg (fun x => by linarith [h x]) A
  rw [fcal_add (f := fun x => x) continuous_id hF, fcal_id hA] at h1
  have h2 := form_nonneg h1 f
  change 0 ≤ (⟪f, A f + fcal F A f⟫_ℂ).re at h2
  rw [inner_add_right, add_re] at h2
  linarith

/-- Cauchy–Schwarz with weights for a non-negative form. -/
theorem form_add_le {N : E →L[ℂ] E} (hN : 0 ≤ N) (a b : E) {ε : ℝ} (hε : 0 < ε) :
    (⟪a + b, N (a + b)⟫_ℂ).re ≤ (1 + ε) * (⟪a, N a⟫_ℂ).re + (1 + ε⁻¹) * (⟪b, N b⟫_ℂ).re := by
  rw [← norm_sqrt_sq hN, ← norm_sqrt_sq hN, ← norm_sqrt_sq hN, map_add]
  have h := norm_add_le (opSqrt N a) (opSqrt N b)
  set p := ‖opSqrt N a‖
  set q := ‖opSqrt N b‖
  calc ‖opSqrt N a + opSqrt N b‖ ^ 2 ≤ (p + q) ^ 2 := by gcongr
    _ ≤ _ := by
      have : 0 ≤ (ε * p - q) ^ 2 / ε := by positivity
      have h2 : (ε * p - q) ^ 2 / ε = ε * p ^ 2 - 2 * p * q + ε⁻¹ * q ^ 2 := by
        field_simp; ring
      nlinarith

/-- **Localisation, abstract form.**  Used for A10: low energy means low momentum.  If `S ≥ s` on
the range of `ψ`, `C` is the commutator of `S` and `ψ`, and `S` is at most `t` on the range of `G`,
then `(s-t)‖ψG‖ ≤ ‖CG‖`. -/
theorem norm_mul_le_of_gap {S ψ G w C : E →L[ℂ] E} {s t : ℝ}
    (hS : ∀ y, s * ‖ψ y‖ ^ 2 ≤ (⟪ψ y, S (ψ y)⟫_ℂ).re) (hC : S * ψ = ψ * S + C)
    (hG : S * G = G * w) (hw : ‖w‖ ≤ t) : (s - t) * ‖ψ * G‖ ≤ ‖C * G‖ := by
  have h1 : S * (ψ * G) = ψ * G * w + C * G := by
    rw [← mul_assoc, hC, add_mul, mul_assoc ψ S G, hG, ← mul_assoc]
  have h2 : s * ‖ψ * G‖ ≤ ‖S * (ψ * G)‖ := by
    rcases le_or_gt s 0 with hs | hs
    · exact (mul_nonpos_of_nonpos_of_nonneg hs (norm_nonneg _)).trans (norm_nonneg _)
    rw [← le_div_iff₀' hs]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h3 := hS (G y)
    have h4 : (⟪ψ (G y), S (ψ (G y))⟫_ℂ).re ≤ ‖ψ (G y)‖ * ‖S (ψ (G y))‖ :=
      (re_le_norm _).trans (norm_inner_le_norm _ _)
    have h5 : ‖S (ψ (G y))‖ ≤ ‖S * (ψ * G)‖ * ‖y‖ := (S * (ψ * G)).le_opNorm y
    change ‖ψ (G y)‖ ≤ _
    rcases (norm_nonneg (ψ (G y))).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      nlinarith
  have h3 : ‖ψ * G * w‖ ≤ ‖ψ * G‖ * t := (norm_mul_le _ _).trans (by gcongr)
  have := norm_add_le (ψ * G * w) (C * G)
  rw [← h1] at this
  linarith

/-- **One orbital, abstract form.**  Used for A11.  `H = M - U`, `X + X' = 1`, and `kin` plays the
role of `h² ∫ |∇f|²`. -/
theorem orbital_ineq {M U X X' N : E →L[ℂ] E} (hN : 0 ≤ N)
    (hNH : ∀ f, -(⟪f, (M - U) f⟫_ℂ).re ≤ (⟪f, N f⟫_ℂ).re) (hX : X + X' = 1)
    {c₀ δ ε : ℝ} (hε : 0 < ε) (hδ : ∀ f, (⟪X' f, N (X' f)⟫_ℂ).re ≤ δ * ‖X' f‖ ^ 2)
    (hsmall : (1 + ε⁻¹) * δ ≤ c₀) {f : E} {kin : ℝ}
    (hkin : (⟪f, M f⟫_ℂ).re + c₀ * ‖X' f‖ ^ 2 ≤ kin) :
    (⟪f, U f⟫_ℂ).re ≤ kin + (1 + ε) * (⟪X f, N (X f)⟫_ℂ).re := by
  have h1 := hNH f
  have h2 : f = X f + X' f := by
    have := congrArg (fun T : E →L[ℂ] E => T f) hX
    simpa using this.symm
  have h3 := form_add_le hN (X f) (X' f) hε
  rw [← h2] at h3
  have h4 := hδ f
  have h5 : (⟪f, (M - U) f⟫_ℂ).re = (⟪f, M f⟫_ℂ).re - (⟪f, U f⟫_ℂ).re := by
    change (⟪f, M f - U f⟫_ℂ).re = _
    rw [inner_sub_right, sub_re]
  have h6 : (1 + ε⁻¹) * (⟪X' f, N (X' f)⟫_ℂ).re ≤ c₀ * ‖X' f‖ ^ 2 :=
    calc _ ≤ (1 + ε⁻¹) * (δ * ‖X' f‖ ^ 2) := by gcongr
      _ = ((1 + ε⁻¹) * δ) * ‖X' f‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  linarith

end Abstract

end Asm

end NextOrder
