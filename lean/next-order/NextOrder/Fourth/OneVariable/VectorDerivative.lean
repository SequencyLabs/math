module

public import NextOrder.Fourth.OneVariable.OneDim
public import NextOrder.Returns.DerivL2

/-!
# The point vectors depend smoothly on the point

* `hasDerivAt_shift_symL`: `x ↦ shift x (symL m)` is differentiable in `L²(ℝ)` if `m` and `ζm(ζ)`
  are in `L²`.
* `contDiff_eR`: the vectors `eR h c V x = (-h²∂² - V + c)⁻¹δ_x` are `C¹` in `x`.
* `exists_norm_eR`: they are bounded, with a bounded derivative.
* `quad k x = Re ⟨eR x, k(A)eR x⟩`: its regularity, and bounds for it by the supremum of `k` on the
  spectrum of `A`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform NextOrder.Asm
open Kinetic (fourierMul mulFn)
open scoped InnerProductSpace ComplexConjugate Real ENNReal ContDiff

namespace NextOrder.Fourth.OV

/-- A family of functions that is differentiable for every point, with a common `L²` bound of the
derivatives, is differentiable in `L²`. -/
theorem hasDerivAt_toLp {F F' : ℝ → ℝ → ℂ} {B : ℝ → ℝ} {s₀ : ℝ}
    (hB : MemLp B 2 volume) (hF : ∀ s, MemLp (F s) 2 volume) (hF' : MemLp (F' s₀) 2 volume)
    (hd : ∀ s x, HasDerivAt (fun s => F s x) (F' s x) s) (hb : ∀ s x, ‖F' s x‖ ≤ B x) :
    HasDerivAt (fun s => (hF s).toLp) hF'.toLp s₀ := by
  have hsl : ∀ s, MemLp (slope F s₀ s) 2 volume := fun s => by
    simp only [slope, vsub_eq_sub]
    exact ((hF s).sub (hF s₀)).const_smul _
  have e : slope (fun s => (hF s).toLp) s₀ = fun s => (hsl s).toLp (slope F s₀ s) := by
    funext s
    simp only [slope, vsub_eq_sub]
    rfl
  rw [hasDerivAt_iff_tendsto_slope, e, Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hsl _ hF']
  refine Ret.tendsto_eLpNorm_two_of_dominated (hB.const_mul 2)
    (fun s => ((hsl s).sub hF').aestronglyMeasurable) ?_ fun x => ?_
  · filter_upwards [self_mem_nhdsWithin] with s hne x
    have h2 : ‖F s x - F s₀ x‖ ≤ B x * ‖s - s₀‖ :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => F s x)
        (fun t _ => (hd t x).hasDerivWithinAt) (fun t _ => hb t x) (mem_univ _) (mem_univ _)
    have h3 : 0 < ‖s - s₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    calc ‖(slope F s₀ s - F' s₀) x‖ ≤ ‖slope F s₀ s x‖ + ‖F' s₀ x‖ := norm_sub_le _ _
      _ ≤ B x + B x := by
          refine add_le_add ?_ (hb s₀ x)
          simp only [slope, vsub_eq_sub, Pi.smul_apply, Pi.sub_apply, norm_smul, norm_inv]
          rw [inv_mul_le_iff₀ h3, mul_comm]
          exact h2
      _ = 2 * B x := by ring
  · have h1 := hasDerivAt_iff_tendsto_slope.1 (hd s₀ x)
    have h2 := h1.sub_const (F' s₀ x)
    rw [sub_self] at h2
    refine h2.congr fun s => ?_
    simp only [slope, vsub_eq_sub, Pi.smul_apply, Pi.sub_apply]

/-- `e^{-2πixζ}`. -/
def chr (x ζ : ℝ) : ℂ := cexp (-(2 * π * I * ζ) * x)

theorem norm_chr (x ζ : ℝ) : ‖chr x ζ‖ = 1 := by
  have : -(2 * π * I * ζ) * x = ((-(2 * π * ζ * x) : ℝ) : ℂ) * I := by push_cast; ring
  rw [chr, this, norm_exp_ofReal_mul_I]

theorem continuous_chr (x : ℝ) : Continuous (chr x) := by unfold chr; fun_prop

theorem memLp_chr {m : ℝ → ℂ} (hm : MemLp m 2 (volume : Measure ℝ)) (x : ℝ) :
    MemLp (fun ζ => chr x ζ * m ζ) 2 (volume : Measure ℝ) :=
  hm.of_le ((continuous_chr x).aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (.of_forall fun ζ => by rw [norm_mul, norm_chr, one_mul])

theorem shift_symL_eq {m : ℝ → ℂ} (hm : MemLp m 2 (volume : Measure ℝ)) (x : ℝ) :
    Kinetic.shift x (symL m) = 𝓕⁻ (memLp_chr hm x).toLp := by
  refine Kinetic.fourier_injective ?_
  rw [fourier_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [Kinetic.fourier_shift_ae x (symL m), fourier_symL_ae hm,
    (memLp_chr hm x).coeFn_toLp] with ζ h1 h2 h3
  rw [h1, h2, h3, Real.fourierChar_apply, chr, smul_eq_mul]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

theorem hasDerivAt_shift_symL {m : ℝ → ℂ} (hm : MemLp m 2 (volume : Measure ℝ))
    (hm' : MemLp (fun ζ : ℝ => -(2 * π * I * ζ) * m ζ) 2 (volume : Measure ℝ)) (x : ℝ) :
    HasDerivAt (fun x => Kinetic.shift x (symL m))
      (Kinetic.shift x (symL fun ζ : ℝ => -(2 * π * I * ζ) * m ζ)) x := by
  have h1 := hasDerivAt_toLp (F := fun x ζ => chr x ζ * m ζ)
    (F' := fun x ζ => chr x ζ * (-(2 * π * I * ζ) * m ζ)) (s₀ := x) hm'.norm (memLp_chr hm)
    (memLp_chr hm' x) (fun s ζ => by
      have h2 : HasDerivAt (fun s : ℝ => -(2 * π * I * ζ) * (s : ℂ)) (-(2 * π * I * ζ)) s := by
        simpa using (ofRealCLM.hasDerivAt (x := s)).const_mul (-(2 * π * I * ζ))
      refine (h2.cexp.mul_const (m ζ)).congr_deriv ?_
      rw [chr]; ring)
    (fun s ζ => by rw [norm_mul, norm_chr, one_mul])
  let L : LR →L[ℝ] LR :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv : LR →L[ℂ] LR).restrictScalars ℝ
  have h3 := L.hasFDerivAt.comp_hasDerivAt x h1
  rw [shift_symL_eq hm']
  refine HasDerivAt.congr_of_eventuallyEq h3 (.of_forall fun y => shift_symL_eq hm y)

/-- `ζ ↦ ζ a₀(ζ)` is in `L²`. -/
theorem memLp_mul_a0 {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    MemLp (fun ζ : ℝ => -(2 * π * I * ζ) * (a0 h c ζ : ℂ)) 2 (volume : Measure ℝ) := by
  have hm : Continuous fun ζ : ℝ => -(2 * π * I * ζ) * (a0 h c ζ : ℂ) :=
    (by fun_prop : Continuous fun ζ : ℝ => -(2 * π * I * ζ)).mul
      (continuous_ofReal.comp (continuous_a0 hc))
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  have h1 : Integrable (fun t : ℝ => (h^2 * c)⁻¹ * (1 + ((2*π*h/√c) * t)^2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  refine h1.mono' (hm.norm.pow 2).aestronglyMeasurable (.of_forall fun t => ?_)
  have h3 : ((2*π*h/√c) * t)^2 = (2*π*h*t)^2/c := by
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le]; ring
  have h0 : 0 ≤ a0 h c t := by unfold a0; positivity
  have h4 : 0 < (2*π*h*t)^2 + c := by positivity
  have e : ‖‖-(2 * π * I * t) * (a0 h c t : ℂ)‖^2‖ = (2*π*t)^2 * a0 h c t^2 := by
    rw [norm_pow, norm_norm, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg h0]
    simp only [norm_mul, norm_I, mul_one, Complex.norm_ofNat, norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  rw [e, h3, a0, inv_pow]
  have h5 : (h^2 * c)⁻¹ * (1 + (2*π*h*t)^2/c)⁻¹ = (h^2 * ((2*π*h*t)^2 + c))⁻¹ := by
    rw [← mul_inv]; congr 1; field_simp; ring
  rw [h5, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h6 : (2*π*t)^2 * h^2 ≤ (2*π*h*t)^2 + c := by nlinarith
  calc (2*π*t)^2 = (2*π*t)^2 * h^2 * (h^2)⁻¹ := by field_simp
    _ ≤ ((2*π*h*t)^2 + c) * (h^2)⁻¹ := by gcongr
    _ = _ := by field_simp

section Vectors
variable {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (V : ℝ → ℝ)
include hh hc

/-- The vectors `(-h²∂²-V+c)⁻¹δ_x` are bounded, with a bounded and continuous derivative. -/
theorem exists_deriv_eR : ∃ (K : ℝ) (e' : ℝ → LR), 0 ≤ K ∧ Continuous e' ∧
    (∀ x, HasDerivAt (eR h c V) (e' x) x) ∧ (∀ x, ‖eR h c V x‖ ≤ K) ∧ ∀ x, ‖e' x‖ ≤ K := by
  set L : LR →L[ℂ] LR := 1 + AR h c V * WR V with hL
  set s := symL (E := ℝ) fun t => (a0 h c t : ℂ) with hs
  set s' := symL (E := ℝ) fun ζ : ℝ => -(2 * π * I * ζ) * (a0 h c ζ : ℂ) with hs'
  refine ⟨‖L‖ * (‖s‖ + ‖s'‖), fun x => L (Kinetic.shift x s'), by positivity,
    L.continuous.comp (Kinetic.continuous_shift _), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_shift_symL (memLp_two_a0 hh hc) (memLp_mul_a0 hh hc) x)
  · refine (L.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  · refine (L.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem contDiff_eR : ContDiff ℝ 1 (eR h c V) := by
  obtain ⟨K, e', -, h1, h2, -⟩ := exists_deriv_eR hh hc V
  refine contDiff_one_iff_deriv.2 ⟨fun x => (h2 x).differentiableAt, ?_⟩
  rw [funext fun x => (h2 x).deriv]
  exact h1

theorem exists_norm_eR : ∃ K : ℝ, 0 ≤ K ∧ (∀ x, ‖eR h c V x‖ ≤ K) ∧
    ∀ x y, ‖eR h c V x - eR h c V y‖ ≤ K * |x - y| := by
  obtain ⟨K, e', hK, -, h2, h3, h4⟩ := exists_deriv_eR hh hc V
  refine ⟨K, hK, h3, fun x y => ?_⟩
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := eR h c V)
    (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => h4 x) (mem_univ y) (mem_univ x)

end Vectors

/-! ## Quadratic forms of functions of the resolvent -/

/-- `Re ⟨eR x, k(A) eR x⟩`: the diagonal of the kernel of `A² k(A)`. -/
def quad (h c : ℝ) (V : ℝ → ℝ) (k : ℝ → ℝ) (x : ℝ) : ℝ :=
  (⟪eR h c V x, fcal k (AR h c V) (eR h c V x)⟫_ℂ).re

theorem dens1_eq_quad (s h c : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    dens1 s h c V x = quad h c V (kf s c c⁻¹) x := rfl

section Quad
variable {h c : ℝ} {V : ℝ → ℝ}

theorem contDiff_quad (hh : 0 < h) (hc : 0 < c) (V : ℝ → ℝ) (k : ℝ → ℝ) :
    ContDiff ℝ 1 (quad h c V k) := by
  have h1 := contDiff_eR hh hc V
  have h2 : ContDiff ℝ 1 fun x => fcal k (AR h c V) (eR h c V x) :=
    ((fcal k (AR h c V)).restrictScalars ℝ).contDiff.comp h1
  exact reCLM.contDiff.comp (h1.inner ℂ h2)

theorem continuous_quad (h c : ℝ) (V : ℝ → ℝ) (k : ℝ → ℝ) : Continuous (quad h c V k) :=
  continuous_re.comp ((continuous_eR h c V).inner
    ((ContinuousLinearMap.continuous _).comp (continuous_eR h c V)))

theorem continuous_dens1 (s h c : ℝ) (V : ℝ → ℝ) : Continuous (dens1 s h c V) :=
  continuous_quad h c V _

/-- `quad (f²) = ‖f(A)eR‖²`. -/
theorem quad_sq {f : ℝ → ℝ} (hf : Continuous f) (h c : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    quad h c V (fun a => f a * f a) x = ‖fcal f (AR h c V) (eR h c V x)‖^2 := by
  rw [quad, fcal_mul_apply hf hf, ← ContinuousLinearMap.adjoint_inner_left, adjoint_fcal,
    inner_self_eq_norm_sq_to_K]
  norm_cast

theorem quad_add {k k' : ℝ → ℝ} (hk : Continuous k) (hk' : Continuous k') (x : ℝ) :
    quad h c V (fun a => k a + k' a) x = quad h c V k x + quad h c V k' x := by
  rw [quad, fcal_add_apply hk hk', inner_add_right, add_re]; rfl

theorem quad_sub {k k' : ℝ → ℝ} (hk : Continuous k) (hk' : Continuous k') (x : ℝ) :
    quad h c V (fun a => k a - k' a) x = quad h c V k x - quad h c V k' x := by
  rw [quad, fcal_sub_apply hk hk', inner_sub_right, sub_re]; rfl

theorem quad_const_mul {k : ℝ → ℝ} (hk : Continuous k) (b : ℝ) (x : ℝ) :
    quad h c V (fun a => b * k a) x = b * quad h c V k x := by
  rw [quad, fcal_const_mul_apply hk b (isSelfAdjoint_AR h c V), inner_smul_right, re_ofReal_mul]
  rfl

theorem quad_zero (x : ℝ) : quad h c V (fun _ => 0) x = 0 := by
  have := quad_const_mul (h := h) (c := c) (V := V) (k := fun _ => 0) continuous_const 0 x
  simpa using this

theorem quad_sum {ι : Type*} (s : Finset ι) {k : ι → ℝ → ℝ} (hk : ∀ j, Continuous (k j)) (x : ℝ) :
    quad h c V (fun a => ∑ j ∈ s, k j a) x = ∑ j ∈ s, quad h c V (k j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad_zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [quad_add (hk j) (continuous_finsetSum _ fun j _ => hk j), ih]

/-- Monotonicity; only the values on the spectrum count. -/
theorem quad_mono {k k' : ℝ → ℝ} (hk : Continuous k) (hk' : Continuous k')
    (hle : ∀ a ∈ spectrum ℝ (AR h c V), k a ≤ k' a) (x : ℝ) : quad h c V k x ≤ quad h c V k' x := by
  have h1 := Kinetic.form_nonneg (sub_nonneg.2 (fcal_mono_on hk hk' hle)) (eR h c V x)
  rw [sub_apply, inner_sub_right, sub_re] at h1
  exact sub_nonneg.1 h1

/-- `quad k` is bounded by the supremum of `k` on the spectrum, and so is its Lipschitz constant. -/
theorem abs_quad_le {K : ℝ} (h1 : ∀ x, ‖eR h c V x‖ ≤ K)
    (h2 : ∀ x y, ‖eR h c V x - eR h c V y‖ ≤ K * |x - y|) {k : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hk : ∀ a ∈ spectrum ℝ (AR h c V), |k a| ≤ ε) :
    (∀ x, |quad h c V k x| ≤ ε * K^2) ∧
      ∀ x y, |quad h c V k x - quad h c V k y| ≤ 2 * ε * K^2 * |x - y| := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h1 0)
  have hn := norm_fcal_le_on hε hk
  have key (u v : LR) (a b : ℝ) (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      |(⟪u, fcal k (AR h c V) v⟫_ℂ).re| ≤ ε * (a * b) := by
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ a * (ε * b) := by
          gcongr
          exact (ContinuousLinearMap.le_of_opNorm_le _ hn v).trans (by gcongr)
      _ = _ := by ring
  refine ⟨fun x => (key _ _ K K (h1 x) (h1 x) hK hK).trans_eq (by ring), fun x y => ?_⟩
  have e : quad h c V k x - quad h c V k y =
      (⟪eR h c V x - eR h c V y, fcal k (AR h c V) (eR h c V x)⟫_ℂ).re +
        (⟪eR h c V y, fcal k (AR h c V) (eR h c V x - eR h c V y)⟫_ℂ).re := by
    rw [map_sub, inner_sub_left, inner_sub_right, sub_re, sub_re, quad, quad]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have a1 := key _ _ _ K (h2 x y) (h1 x) (by positivity) hK
  have a2 := key _ _ K _ (h1 y) (h2 x y) hK (by positivity)
  calc _ ≤ _ := add_le_add a1 a2
    _ = _ := by ring

end Quad

end NextOrder.Fourth.OV
