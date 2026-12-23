module

public import NextOrder.Assembly.Cutoffs

/-!
# Two commutator bounds (node A09)

Let `φ` be smooth of compact support, `k = 𝓕⁻φ` and `μ_j = ∫ |y|^j |k(y)| dy` (`Asm.kerMom`).
Let `U` be `C²` and bounded with `|∇U| ≤ M₁`, `|D²U| ≤ M₂`.  Then

* `‖U φ(hD) - φ(hD) U‖ ≤ 2πh M₁ μ₁` (`Asm.norm_commutator_le`),
* `‖(U φ(hD) - φ(hD) U) b(hD)‖ ≤ (2πh)² (M₂/2) μ₂`, if `∇φ = 0` on `{b ≠ 0}`
  (`Asm.norm_commutator_mul_le`).

*Proof.*  The operator `U φ(hD) - φ(hD) U` has the kernel `k_h(x-y) (U(x) - U(y))` with
`k_h(y) = c^{-d} k(y/c)`, `c = 2πh`.  For the first bound use `|U(x)-U(y)| ≤ M₁|x-y|` and Young's
inequality.  For the second bound write `U(x) - U(y) = ∇U(x)·(x-y) + r`, `|r| ≤ (M₂/2)|x-y|²`.
The kernel `(x-y)_j k_h(x-y)` belongs to the Fourier multiplier with the symbol `∂_jφ`, up to a
constant, and this multiplier is `0` on the range of `b(hD)`.

The corollary `Asm.exists_commutator_psiCut` applies this to the cut-offs `ψ_j` of `Cutoffs.lean`
and to `U = W + hV`, `0 < h ≤ 1`: the commutators with `ψ_j(hD)` are `O(h)`, and
`ψ_j(hD) U (1-ψ_{j+1})(hD)` and its adjoint are `O(h²)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos fourierMul mulFn toTest)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder.Asm

variable {d : ℕ}

/-! ## Kernels and their moments -/

/-- `μ_j(f) = ∫ |y|^j |𝓕⁻f(y)| dy`. -/
def kerMom (j : ℕ) (f : 𝓢(Pos d, ℂ)) : ℝ := ∫ y, ‖y‖ ^ j * ‖(𝓕⁻ f) y‖

theorem kerMom_nonneg (j : ℕ) (f : 𝓢(Pos d, ℂ)) : 0 ≤ kerMom j f :=
  integral_nonneg fun _ => by positivity

theorem integrable_kerMom (j : ℕ) (f : 𝓢(Pos d, ℂ)) :
    Integrable fun y => ‖y‖ ^ j * ‖(𝓕⁻ f) y‖ := (𝓕⁻ f).integrable_pow_mul volume j

private theorem ptS_apply' {h : ℝ} (hh : 0 < h) (f : 𝓢(Pos d, ℂ)) (ζ : Pos d) :
    ptS h f ζ = f ((2 * Real.pi * h) • ζ) := by
  rw [ptS, dite_eq_left hh.ne']
  rfl

/-- The kernel of `f(hD)`: `k_h(y) = c^{-d} k(y/c)`, `c = 2πh`. -/
theorem fourierInv_ptS {h : ℝ} (hh : 0 < h) (f : 𝓢(Pos d, ℂ)) (y : Pos d) :
    (𝓕⁻ (ptS h f)) y =
      ((2 * Real.pi * h) ^ d)⁻¹ • (𝓕⁻ f) ((2 * Real.pi * h)⁻¹ • y) := by
  have hc : 0 < 2 * Real.pi * h := by positivity
  set c := 2 * Real.pi * h with hcdef
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    Real.fourierInv_eq]
  have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Pos d))
    (fun ζ => Real.fourierChar (inner ℝ ζ (c⁻¹ • y)) • f ζ) c (hR := hc.le)
  rw [finrank_euclideanSpace_fin] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  beta_reduce
  rw [ptS_apply' hh, real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hc.ne']

/-- The moments of the kernel of `f(hD)`. -/
theorem kerMom_ptS {h : ℝ} (hh : 0 < h) (j : ℕ) (f : 𝓢(Pos d, ℂ)) :
    kerMom j (ptS h f) = (2 * Real.pi * h) ^ j * kerMom j f := by
  have hc : 0 < 2 * Real.pi * h := by positivity
  have h2 := fun y => fourierInv_ptS hh f y
  generalize 2 * Real.pi * h = c at hc h2 ⊢
  have h1 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Pos d))
    (fun u => c ^ j * (‖u‖ ^ j * ((c ^ d)⁻¹ * ‖(𝓕⁻ f) u‖))) hc.le
  rw [finrank_euclideanSpace_fin] at h1
  rw [kerMom, kerMom]
  calc _ = ∫ y : Pos d, c ^ j * (‖c⁻¹ • y‖ ^ j * ((c ^ d)⁻¹ * ‖(𝓕⁻ f) (c⁻¹ • y)‖)) := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        beta_reduce
        rw [h2, norm_smul, norm_smul, norm_inv, norm_pow, norm_inv, Real.norm_of_nonneg hc.le,
          mul_pow, inv_pow, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero j hc.ne')]
    _ = _ := by
        rw [h1, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y => ?_)
        have : c ^ d ≠ 0 := pow_ne_zero d hc.ne'
        beta_reduce
        generalize c ^ d = a at this
        field_simp

/-- **Young's inequality** for operators that are bounded by a convolution. -/
theorem norm_le_of_ae_le_convolution {k : Pos d → ℝ} (hk : Integrable k) (hk0 : ∀ y, 0 ≤ k y)
    {g w : L2 d} (h : ∀ᵐ x, ‖g x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (k (x - y)) * ‖w y‖ₑ) :
    ‖g‖ ≤ (∫ y, k y) * ‖w‖ := by
  have h1 : ‖g‖ₑ ^ 2 ≤ (∫⁻ y, ENNReal.ofReal (k y)) ^ 2 * ‖w‖ₑ ^ 2 := by
    rw [Kinetic.lp_enorm_sq, Kinetic.lp_enorm_sq]
    refine le_trans (lintegral_mono_ae ?_) (Kinetic.lintegral_young_sq
      hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Lp.aestronglyMeasurable w).eNorm)
    filter_upwards [h] with x hx
    refine pow_le_pow_left₀ zero_le (hx.trans_eq ?_) 2
    rw [← lintegral_sub_left_eq_self _ x]
    simp only [sub_sub_cancel]
  rw [← ofReal_integral_eq_lintegral_ofReal hk (.of_forall hk0), ← mul_pow] at h1
  have h2 := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1
  have h3 : 0 ≤ ∫ y, k y := integral_nonneg hk0
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul h3,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  exact h2

/-! ## The commutator with a Schwartz symbol -/

private theorem memLp_top_of_bdd {U : Pos d → ℝ} (hU : Continuous U) {u : ℝ}
    (hu : ∀ x, |U x| ≤ u) : MemLp (fun x => (U x : ℂ)) ∞ (volume : Measure (Pos d)) :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp hU).aestronglyMeasurable u
    (.of_forall fun x => by rw [Complex.norm_real]; exact hu x)

/-- The commutator `U f(p) - f(p) U` has the kernel `(𝓕⁻f)(x-y) (U(x) - U(y))`. -/
theorem commutator_ae_eq (f : 𝓢(Pos d, ℂ)) {U : Pos d → ℝ} (hU : Continuous U) {u : ℝ}
    (hu : ∀ x, |U x| ≤ u) (w : L2 d) :
    ∀ᵐ x, Integrable (fun y => (𝓕⁻ f) (x - y) * (((U x - U y : ℝ) : ℂ) * w y)) ∧
      (opX U * fourierMul f - fourierMul f * opX U : L2 d →L[ℂ] L2 d) w x =
        ∫ y, (𝓕⁻ f) (x - y) * (((U x - U y : ℝ) : ℂ) * w y) := by
  have hUm := memLp_top_of_bdd hU hu
  filter_upwards [Lp.coeFn_sub (opX U (fourierMul f w)) (fourierMul f (opX U w)),
    Kinetic.mulFn_ae hUm (fourierMul f w), Kinetic.fourierMul_ae_eq_integral f w,
    Kinetic.fourierMul_ae_eq_integral f (opX U w)] with x h1 h2 h3 h4
  have h5 : (fun y => (𝓕⁻ f) (x - y) • (opX U w : L2 d) y) =ᵐ[volume]
      fun y => (𝓕⁻ f) (x - y) * ((U y : ℂ) * w y) := by
    filter_upwards [Kinetic.mulFn_ae hUm w] with y hy
    rw [opX, hy, smul_eq_mul, smul_eq_mul]
  have h6 := Kinetic.integrable_kernel_mul f w x
  have h7 : Integrable fun y => (𝓕⁻ f) (x - y) * ((U y : ℂ) * w y) :=
    (Kinetic.integrable_kernel_mul f (opX U w) x).congr h5
  have h8 : (fun y => (𝓕⁻ f) (x - y) * (((U x - U y : ℝ) : ℂ) * w y)) =
      fun y => (U x : ℂ) * ((𝓕⁻ f) (x - y) * w y) - (𝓕⁻ f) (x - y) * ((U y : ℂ) * w y) := by
    funext y
    push_cast
    ring
  refine ⟨h8 ▸ (h6.const_mul _).sub h7, ?_⟩
  change (opX U (fourierMul f w) - fourierMul f (opX U w) : L2 d) x = _
  rw [h1, Pi.sub_apply, h4, integral_congr_ae h5]
  change (mulFn (fun x => (U x : ℂ)) (fourierMul f w) : L2 d) x - _ = _
  rw [h2, h3, smul_eq_mul, h8, integral_sub (h6.const_mul _) h7, integral_const_mul]
  rfl

/-- First bound for a Schwartz symbol: `‖U f(p) - f(p) U‖ ≤ M₁ μ₁(f)`. -/
theorem norm_commutator_fourierMul_le (f : 𝓢(Pos d, ℂ)) {U : Pos d → ℝ} (hU : ContDiff ℝ 1 U)
    {u M₁ : ℝ} (hu : ∀ x, |U x| ≤ u) (hM₁ : ∀ x, ‖fderiv ℝ U x‖ ≤ M₁) :
    ‖(opX U * fourierMul f - fourierMul f * opX U : L2 d →L[ℂ] L2 d)‖ ≤ M₁ * kerMom 1 f := by
  have hM : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (kerMom_nonneg _ _)) fun w => ?_
  rw [kerMom, ← integral_const_mul]
  refine norm_le_of_ae_le_convolution ((integrable_kerMom 1 f).const_mul M₁)
    (fun y => by positivity) ?_
  filter_upwards [commutator_ae_eq f hU.continuous hu w] with x hx
  rw [hx.2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [← mul_assoc, eNorm_mul]
  gcongr
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Complex.norm_real, pow_one]
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := U) (s := univ)
    (x := y) (y := x) (fun z _ => (hU.differentiable one_ne_zero) z) (fun z _ => hM₁ z) convex_univ
    (mem_univ _) (mem_univ _)
  calc _ ≤ ‖(𝓕⁻ f) (x - y)‖ * (M₁ * ‖x - y‖) := by gcongr
    _ = _ := by ring

/-- Taylor's formula with `|D²U| ≤ M`: `|U(x) - U(y) - DU(x)(x-y)| ≤ (M/2)|x-y|²`. -/
theorem abs_sub_sub_fderiv_le {U : Pos d → ℝ} (hU : ContDiff ℝ 2 U) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 U x‖ ≤ M) (x y : Pos d) :
    |U x - U y - fderiv ℝ U x (x - y)| ≤ M / 2 * ‖x - y‖ ^ 2 := by
  have hU1 : Differentiable ℝ U := hU.differentiable two_ne_zero
  have hU2 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hlip : ∀ a b, ‖fderiv ℝ U a - fderiv ℝ U b‖ ≤ M * ‖a - b‖ := fun a b =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun z _ => (hU2.differentiable one_ne_zero) z)
      (fun z _ => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hM z) convex_univ (mem_univ _) (mem_univ _)
  set v := y - x with hv
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => U (x + t • v) - U x - t * fderiv ℝ U x v)
      (fderiv ℝ U (x + t • v) v - fderiv ℝ U x v) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 := (hU1 (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (h2.sub_const (U x)).sub ((hasDerivAt_id t).mul_const (fderiv ℝ U x v))
    rw [one_mul] at h3
    exact h3
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => M * ‖v‖ ^ 2 / 2 * t ^ 2) (M * ‖v‖ ^ 2 * t) t :=
    fun t => by
      have := (hasDerivAt_pow 2 t).const_mul (M * ‖v‖ ^ 2 / 2)
      refine this.congr_deriv ?_
      norm_num
      ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    (by simp) hB (fun t ht => by
      have h1 : ‖(fderiv ℝ U (x + t • v) - fderiv ℝ U x) v‖ ≤ M * ‖x + t • v - x‖ * ‖v‖ :=
        ((fderiv ℝ U (x + t • v) - fderiv ℝ U x).le_opNorm v).trans (by gcongr; exact hlip _ _)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h1
      refine h1.trans_eq ?_
      ring) (right_mem_Icc.2 zero_le_one)
  rw [Real.norm_eq_abs, ← abs_neg] at h
  have h1 : x - y = -v := by rw [hv, neg_sub]
  rw [h1, map_neg, norm_neg]
  convert h using 1
  · congr 1
    rw [one_smul, hv, add_sub_cancel]
    ring
  · ring

/-- The first moments of the kernel vanish on functions `w` with `(∂_jf)(p) w = 0`. -/
theorem integral_mul_kernel_eq_zero (f : 𝓢(Pos d, ℂ)) (w : L2 d) (v : Pos d)
    (hw : fourierMul (∂_{v} f : 𝓢(Pos d, ℂ)) w = 0) :
    ∀ᵐ x, Integrable (fun y => (𝓕⁻ f) (x - y) * (((⟪x - y, v⟫_ℝ : ℝ) : ℂ) * w y)) ∧
      ∫ y, (𝓕⁻ f) (x - y) * (((⟪x - y, v⟫_ℝ : ℝ) : ℂ) * w y) = 0 := by
  have h1 := Kinetic.fourierMul_ae_eq_integral (∂_{v} f : 𝓢(Pos d, ℂ)) w
  rw [hw] at h1
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure (Pos d))] with x h2 h3
  rw [h3, Pi.zero_apply] at h2
  have hg : (fun y : Pos d => ⟪y, v⟫_ℝ).HasTemperateGrowth := by fun_prop
  have h4 : ∀ y, (𝓕⁻ (∂_{v} f : 𝓢(Pos d, ℂ))) y =
      -(2 * Real.pi * I) * ((⟪y, v⟫_ℝ : ℂ) * (𝓕⁻ f) y) := fun y => by
    rw [SchwartzMap.fourierInv_lineDerivOp_eq, _root_.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, Complex.real_smul]
  have hne : -(2 * Real.pi * I) ≠ 0 := neg_ne_zero.2
    (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
  have h5 : (fun y => (𝓕⁻ f) (x - y) * (((⟪x - y, v⟫_ℝ : ℝ) : ℂ) * w y)) = fun y =>
      (-(2 * Real.pi * I))⁻¹ * ((𝓕⁻ (∂_{v} f : 𝓢(Pos d, ℂ))) (x - y) * w y) := by
    funext y
    rw [h4, mul_assoc (-(2 * Real.pi * I)), inv_mul_cancel_left₀ hne]
    ring
  rw [h5]
  refine ⟨(Kinetic.integrable_kernel_mul _ w x).const_mul _, ?_⟩
  rw [integral_const_mul]
  simp only [smul_eq_mul] at h2
  rw [← h2, mul_zero]

/-- Second bound for a Schwartz symbol: `‖(U f(p) - f(p) U) w‖ ≤ (M₂/2) μ₂(f) ‖w‖`, if
`(∂_jf)(p) w = 0` for all `j`. -/
theorem norm_commutator_fourierMul_apply_le (f : 𝓢(Pos d, ℂ)) {U : Pos d → ℝ} (hU : ContDiff ℝ 2 U)
    {u M₂ : ℝ} (hu : ∀ x, |U x| ≤ u) (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 U x‖ ≤ M₂) {w : L2 d}
    (hw : ∀ j : Fin d, fourierMul (∂_{(eb j : Pos d)} f : 𝓢(Pos d, ℂ)) w = 0) :
    ‖(opX U * fourierMul f - fourierMul f * opX U : L2 d →L[ℂ] L2 d) w‖ ≤
      M₂ / 2 * kerMom 2 f * ‖w‖ := by
  have hM : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  rw [kerMom, ← integral_const_mul]
  refine norm_le_of_ae_le_convolution ((integrable_kerMom 2 f).const_mul (M₂ / 2))
    (fun y => by positivity) ?_
  filter_upwards [commutator_ae_eq f hU.continuous hu w,
    ae_all_iff.2 fun j => integral_mul_kernel_eq_zero f w (eb j) (hw j)] with x hx h0
  have h1 : ∀ y, (𝓕⁻ f) (x - y) * (((fderiv ℝ U x (x - y) : ℝ) : ℂ) * w y) =
      ∑ j, ((fderiv ℝ U x (eb j) : ℝ) : ℂ) *
        ((𝓕⁻ f) (x - y) * (((⟪x - y, eb j⟫_ℝ : ℝ) : ℂ) * w y)) := fun y => by
    have h2 : fderiv ℝ U x (x - y) = ∑ j, ⟪x - y, eb j⟫_ℝ * fderiv ℝ U x (eb j) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (x - y)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply, real_inner_comm,
        EuclideanSpace.basisFun_apply]
    rw [h2, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h2 : Integrable (fun y => (𝓕⁻ f) (x - y) * (((fderiv ℝ U x (x - y) : ℝ) : ℂ) * w y)) := by
    simp_rw [h1]
    exact integrable_finsetSum _ fun j _ => (h0 j).1.const_mul _
  have h3 : ∫ y, (𝓕⁻ f) (x - y) * (((fderiv ℝ U x (x - y) : ℝ) : ℂ) * w y) = 0 := by
    simp_rw [h1]
    rw [integral_finsetSum _ fun j _ => (h0 j).1.const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, (h0 j).2, mul_zero]
  rw [hx.2, ← sub_zero (∫ y, _), ← h3, ← integral_sub hx.1 h2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [← mul_sub, ← sub_mul, ← Complex.ofReal_sub, ← mul_assoc, eNorm_mul]
  gcongr
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h4 := abs_sub_sub_fderiv_le hU hM₂ x y
  calc _ ≤ ‖(𝓕⁻ f) (x - y)‖ * (M₂ / 2 * ‖x - y‖ ^ 2) := by gcongr
    _ = _ := by ring

/-! ## The commutator with `φ(hD)` -/

/-- For smooth `φ` of compact support, `φ(hD)` is the multiplier with the Schwartz symbol
`ptS h (toTest φ)`. -/
theorem opP_eq_fourierMul_ptS {φ : Pos d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) : opP h φ = fourierMul (ptS h (toTest φ)) := by
  rw [opP]
  congr 1
  funext ζ
  rw [ptS_apply' hh, Kinetic.toTest_apply hφ hc]

/-- **A09 (1).**  `‖U φ(hD) - φ(hD) U‖ ≤ 2πh M₁ μ₁`. -/
theorem norm_commutator_le {φ : Pos d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {U : Pos d → ℝ} (hU : ContDiff ℝ 1 U) {u M₁ : ℝ} (hu : ∀ x, |U x| ≤ u)
    (hM₁ : ∀ x, ‖fderiv ℝ U x‖ ≤ M₁) {h : ℝ} (hh : 0 < h) :
    ‖opX U * opP h φ - opP h φ * opX U‖ ≤ 2 * Real.pi * h * M₁ * kerMom 1 (toTest φ) := by
  rw [opP_eq_fourierMul_ptS hφ hc hh]
  refine (norm_commutator_fourierMul_le _ hU hu hM₁).trans_eq ?_
  rw [kerMom_ptS hh, pow_one]
  ring

/-- **A09 (2).**  `‖(U φ(hD) - φ(hD) U) b(hD)‖ ≤ (2πh)² (M₂/2) μ₂`, if `∇φ = 0` on `{b ≠ 0}` and
`|b| ≤ 1`.  (If `b` is not measurable, then `b(hD) = 0`.) -/
theorem norm_commutator_mul_le {φ : Pos d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {U : Pos d → ℝ} (hU : ContDiff ℝ 2 U) {u M₂ : ℝ} (hu : ∀ x, |U x| ≤ u)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 U x‖ ≤ M₂) {b : Pos d → ℝ} (hb1 : ∀ p, |b p| ≤ 1)
    (hb : ∀ p, b p ≠ 0 → fderiv ℝ φ p = 0) {h : ℝ} (hh : 0 < h) :
    ‖(opX U * opP h φ - opP h φ * opX U) * opP h b‖ ≤
      (2 * Real.pi * h) ^ 2 * (M₂ / 2) * kerMom 2 (toTest φ) := by
  have hM : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hC : 0 ≤ (2 * Real.pi * h) ^ 2 * (M₂ / 2) * kerMom 2 (toTest φ) :=
    mul_nonneg (by positivity) (kerMom_nonneg _ _)
  by_cases hbm : MemLp (fun ζ : Pos d => (b ((2 * Real.pi * h) • ζ) : ℂ)) ∞ volume
  swap
  · rwa [show opP h b = 0 from Kinetic.fourierMul_of_not hbm, mul_zero, norm_zero]
  rw [opP_eq_fourierMul_ptS hφ hc hh]
  -- the symbol `∂_j(φ(2πhζ)) b(2πhζ)` is `0`
  have h0 : ∀ j : Fin d, ∀ ζ : Pos d,
      (∂_{(eb j : Pos d)} (ptS h (toTest φ)) : 𝓢(Pos d, ℂ)) ζ *
        (b ((2 * Real.pi * h) • ζ) : ℂ) = 0 := fun j ζ => by
    by_cases hz : b ((2 * Real.pi * h) • ζ) = 0
    · rw [hz, Complex.ofReal_zero, mul_zero]
    have h1 : HasFDerivAt φ (0 : Pos d →L[ℝ] ℝ) ((2 * Real.pi * h) • ζ) := by
      rw [← hb _ hz]
      exact (hφ.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun ζ : Pos d => (2 * Real.pi * h) • ζ)
        ((2 * Real.pi * h) • ContinuousLinearMap.id ℝ (Pos d)) ζ :=
      ((2 * Real.pi * h) • ContinuousLinearMap.id ℝ (Pos d)).hasFDerivAt
    have h3 : HasFDerivAt (ptS h (toTest φ) : Pos d → ℂ) (0 : Pos d →L[ℝ] ℂ) ζ := by
      have h4 := Complex.ofRealCLM.hasFDerivAt.comp ζ (h1.comp ζ h2)
      rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at h4
      refine h4.congr_of_eventuallyEq (.of_forall fun ζ' => ?_)
      rw [ptS_apply' hh, Kinetic.toTest_apply hφ hc]
      rfl
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h3.fderiv, _root_.zero_apply, zero_mul]
  have hw : ∀ f : L2 d, ∀ j : Fin d,
      fourierMul (∂_{(eb j : Pos d)} (ptS h (toTest φ)) : 𝓢(Pos d, ℂ)) (opP h b f) = 0 := by
    intro f j
    have h1 : (fourierMul (∂_{(eb j : Pos d)} (ptS h (toTest φ)) : 𝓢(Pos d, ℂ)) :
        L2 d →L[ℂ] L2 d) * opP h b = 0 := by
      rw [opP, ← Kinetic.fourierMul_mul (Kinetic.memLp_top_schwartz _) hbm]
      simp_rw [h0]
      exact Kinetic.fourierMul_zero
    exact congrArg (fun T : L2 d →L[ℂ] L2 d => T f) h1
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  have h1 := norm_commutator_fourierMul_apply_le (ptS h (toTest φ)) hU hu hM₂ (hw f)
  have h2 : ‖opP h b f‖ ≤ ‖f‖ := by
    refine ((opP h b).le_of_opNorm_le (Kinetic.norm_fourierMul_le zero_le_one
      (.of_forall fun ζ => ?_)) f).trans_eq (one_mul _)
    rw [Complex.norm_real]
    exact hb1 _
  rw [kerMom_ptS hh] at h1
  calc _ ≤ M₂ / 2 * ((2 * Real.pi * h) ^ 2 * kerMom 2 (toTest φ)) * ‖opP h b f‖ := h1
    _ ≤ M₂ / 2 * ((2 * Real.pi * h) ^ 2 * kerMom 2 (toTest φ)) * ‖f‖ := by
        have := kerMom_nonneg 2 (toTest φ)
        gcongr
    _ = _ := by ring

/-! ## The operators `ψ_j(hD)` -/

section Psi

variable {K : ℝ}

theorem memLp_top_psiCut (h K : ℝ) (j : ℕ) :
    MemLp (fun ζ : Pos d => (psiCut K j ((2 * Real.pi * h) • ζ) : ℂ)) ∞ volume :=
  memLp_top_of_bdd (u := 1) ((contDiff_psiCut K j).continuous.comp (continuous_const_smul _))
    fun ζ => abs_le.2 ⟨by linarith [psiCut_nonneg K j ((2 * Real.pi * h) • ζ)], psiCut_le_one _ _ _⟩

/-- `(1-ψ_j)(hD) = 1 - ψ_j(hD)`. -/
theorem opP_one_sub_psiCut (h K : ℝ) (j : ℕ) :
    (opP h fun p : Pos d => 1 - psiCut K j p) = 1 - opP h (psiCut K j) := by
  rw [opP, opP]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  rw [Kinetic.fourierMul_sub (memLp_top_const 1) (memLp_top_psiCut h K j), Kinetic.fourierMul_one]

/-- `ψ_j(hD) ψ_{j+1}(hD) = ψ_j(hD)`. -/
theorem opP_psiCut_mul_succ (h K : ℝ) (j : ℕ) :
    opP h (psiCut K j : Pos d → ℝ) * opP h (psiCut K (j + 1)) = opP h (psiCut K j) := by
  rw [opP, opP, ← Kinetic.fourierMul_mul (memLp_top_psiCut h K j) (memLp_top_psiCut h K (j + 1))]
  simp_rw [← Complex.ofReal_mul, psiCut_mul_succ]

/-- `ψ_j(hD) (1-ψ_{j+1})(hD) = 0`. -/
theorem opP_psiCut_mul_one_sub_succ (h K : ℝ) (j : ℕ) :
    opP h (psiCut K j : Pos d → ℝ) * (opP h fun p : Pos d => 1 - psiCut K (j + 1) p) = 0 := by
  rw [opP_one_sub_psiCut, mul_sub, mul_one, opP_psiCut_mul_succ, sub_self]

private theorem isSelfAdjoint_opP (h : ℝ) (G : Pos d → ℝ) : IsSelfAdjoint (opP h G) :=
  Kinetic.isSelfAdjoint_fourierMul _

private theorem isSelfAdjoint_opX (F : Pos d → ℝ) : IsSelfAdjoint (opX F) :=
  Kinetic.isSelfAdjoint_mulFn _

theorem norm_opP_psiCut_le (h K : ℝ) (j : ℕ) : ‖opP h (psiCut K j : Pos d → ℝ)‖ ≤ 1 :=
  Kinetic.norm_fourierMul_le zero_le_one (.of_forall fun ζ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (psiCut_nonneg _ _ _)]
    exact psiCut_le_one _ _ _)

/-- The commutator with `ψ_j(hD)` is minus the commutator with `(1-ψ_j)(hD)`. -/
theorem commutator_psiCut_eq (h K : ℝ) (j : ℕ) (U : Pos d → ℝ) :
    opX U * opP h (psiCut K j) - opP h (psiCut K j) * opX U =
      -(opX U * (opP h fun p : Pos d => 1 - psiCut K j p) -
        (opP h fun p : Pos d => 1 - psiCut K j p) * opX U) := by
  rw [opP_one_sub_psiCut, mul_sub, sub_mul, mul_one, one_mul]
  abel

/-- `ψ_j(hD) U (1-ψ_{j+1})(hD) = [U, (1-ψ_j)(hD)] (1-ψ_{j+1})(hD)`. -/
theorem opP_psiCut_mul_opX_mul (h K : ℝ) (j : ℕ) (U : Pos d → ℝ) :
    opP h (psiCut K j) * opX U * (opP h fun p : Pos d => 1 - psiCut K (j + 1) p) =
      (opX U * (opP h fun p : Pos d => 1 - psiCut K j p) -
        (opP h fun p : Pos d => 1 - psiCut K j p) * opX U) *
          (opP h fun p : Pos d => 1 - psiCut K (j + 1) p) := by
  have h1 := commutator_psiCut_eq h K j U
  rw [eq_comm, ← neg_neg (_ - _), ← h1, neg_sub, sub_mul, mul_assoc (opX U),
    opP_psiCut_mul_one_sub_succ, mul_zero, sub_zero]

/-- **Corollary of A09, uniform in `U`.**  For all `C²` potentials with `|D^nU| ≤ M`, `n ≤ 2`, the
commutators with `ψ_j(hD)` are `O(h)`, and `ψ_j(hD) U (1-ψ_{j+1})(hD)` and its adjoint are
`O(h²)`. -/
theorem exists_commutator_psiCut_of_bound (d : ℕ) (K M : ℝ) (J : ℕ) : ∃ A, 0 ≤ A ∧
    ∀ U : Pos d → ℝ, ContDiff ℝ 2 U → (∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n U x‖ ≤ M) →
    ∀ h, 0 < h → ∀ j ≤ J,
      ‖opX U * opP h (psiCut K j) - opP h (psiCut K j) * opX U‖ ≤ A * h ∧
      ‖opP h (psiCut K j) * opX U * (opP h fun p : Pos d => 1 - psiCut K (j + 1) p)‖ ≤ A * h ^ 2 ∧
      ‖(opP h fun p : Pos d => 1 - psiCut K (j + 1) p) * opX U * opP h (psiCut K j)‖ ≤
        A * h ^ 2 := by
  set k : ℕ → ℕ → ℝ := fun i j => kerMom i (toTest fun p : Pos d => 1 - psiCut K j p) with hk
  have hk0 : ∀ i j, 0 ≤ k i j := fun i j => kerMom_nonneg _ _
  set A : ℝ := ∑ j ∈ Finset.range (J + 1),
    (2 * Real.pi * |M| * k 1 j + (2 * Real.pi) ^ 2 * (|M| / 2) * k 2 j) with hA
  have hterm : ∀ j, 0 ≤ 2 * Real.pi * |M| * k 1 j ∧
      0 ≤ (2 * Real.pi) ^ 2 * (|M| / 2) * k 2 j := fun j =>
    ⟨mul_nonneg (by positivity) (hk0 1 j), mul_nonneg (by positivity) (hk0 2 j)⟩
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => add_nonneg (hterm j).1 (hterm j).2
  refine ⟨A, hA0, fun U hU hUb h hh j hj => ?_⟩
  have hjA : 2 * Real.pi * |M| * k 1 j + (2 * Real.pi) ^ 2 * (|M| / 2) * k 2 j ≤ A :=
    Finset.single_le_sum (f := fun j => 2 * Real.pi * |M| * k 1 j +
      (2 * Real.pi) ^ 2 * (|M| / 2) * k 2 j)
      (fun j _ => add_nonneg (hterm j).1 (hterm j).2) (Finset.mem_range.2 (by lia))
  have hu : ∀ x, |U x| ≤ |M| := fun x => by
    have := hUb 0 (by lia) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (le_abs_self M)
  have hM₁ : ∀ x, ‖fderiv ℝ U x‖ ≤ |M| := fun x => by
    have := hUb 1 (by lia) x
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (le_abs_self M)
  have hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 U x‖ ≤ |M| := fun x =>
    (hUb 2 le_rfl x).trans (le_abs_self M)
  have h1 := norm_commutator_le (contDiff_one_sub_psiCut K j) (hasCompactSupport_one_sub_psiCut K j)
    (hU.of_le (by norm_num)) hu hM₁ hh
  have h2 := norm_commutator_mul_le (contDiff_one_sub_psiCut K j)
    (hasCompactSupport_one_sub_psiCut K j) hU hu hM₂ (b := fun p : Pos d => 1 - psiCut K (j + 1) p)
    (fun p => abs_le.2 ⟨by linarith [psiCut_le_one K (j + 1) p],
      by linarith [psiCut_nonneg K (j + 1) p]⟩)
    (fun p hp => by
      rw [fderiv_const_sub, fderiv_psiCut_eq_zero fun h => hp (by rw [h, sub_self]), neg_zero]) hh
  have h3 : ‖opP h (psiCut K j) * opX U * (opP h fun p : Pos d => 1 - psiCut K (j + 1) p)‖ ≤
      A * h ^ 2 := by
    rw [opP_psiCut_mul_opX_mul]
    refine h2.trans ?_
    calc _ = ((2 * Real.pi) ^ 2 * (|M| / 2) * k 2 j) * h ^ 2 := by rw [hk]; ring
      _ ≤ A * h ^ 2 := by
        gcongr
        linarith [(hterm j).1]
  refine ⟨?_, h3, ?_⟩
  · rw [commutator_psiCut_eq, norm_neg]
    refine h1.trans ?_
    calc _ = (2 * Real.pi * |M| * k 1 j) * h := by rw [hk]; ring
      _ ≤ A * h := by
        gcongr
        linarith [(hterm j).2]
  · rw [← norm_star]
    simpa only [star_mul, (isSelfAdjoint_opP _ _).star_eq, (isSelfAdjoint_opX _).star_eq,
      ← mul_assoc] using h3

/-- The derivatives of `W + hV` are bounded, uniformly in `0 < h ≤ 1`. -/
theorem exists_bound_add_mul {W V : Pos d → ℝ} {v₀ B : ℝ} (hP : Pots W V v₀ B) (N : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ContDiff ℝ ∞ (fun x => W x + h * V x) ∧
      ∀ n ≤ N, ∀ x, ‖iteratedFDeriv ℝ n (fun x => W x + h * V x) x‖ ≤ M := by
  choose CW hCW using hP.W_bdd
  choose CV hCV using hP.V_bdd
  have hW0 : ∀ n, 0 ≤ CW n := fun n => (norm_nonneg _).trans (hCW n 0)
  have hV0 : ∀ n, 0 ≤ CV n := fun n => (norm_nonneg _).trans (hCV n 0)
  refine ⟨∑ n ∈ Finset.range (N + 1), (CW n + CV n),
    Finset.sum_nonneg fun n _ => add_nonneg (hW0 n) (hV0 n), fun h hh hh1 =>
      ⟨hP.W_smooth.add (contDiff_const.mul hP.V_smooth), fun n hn x => ?_⟩⟩
  have h1 : iteratedFDeriv ℝ n (fun x => W x + h * V x) x =
      iteratedFDeriv ℝ n W x + h • iteratedFDeriv ℝ n V x := by
    have h2 : iteratedFDeriv ℝ n (fun x => W x + h * V x) x =
        iteratedFDeriv ℝ n W x + iteratedFDeriv ℝ n (fun x => h • V x) x :=
      iteratedFDeriv_add_apply (hP.W_smooth.of_le (by exact_mod_cast le_top)).contDiffAt
        ((contDiff_const.mul hP.V_smooth).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [h2]
    congr 1
    exact iteratedFDeriv_const_smul_apply' (a := h)
      (hP.V_smooth.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [h1]
  calc _ ≤ ‖iteratedFDeriv ℝ n W x‖ + ‖h • iteratedFDeriv ℝ n V x‖ := norm_add_le _ _
    _ ≤ CW n + CV n := by
        refine add_le_add (hCW n x) ?_
        rw [norm_smul, Real.norm_of_nonneg hh.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hh1).trans (hCV n x)
    _ ≤ _ := Finset.single_le_sum (f := fun n => CW n + CV n)
        (fun n _ => add_nonneg (hW0 n) (hV0 n)) (Finset.mem_range.2 (by lia))

/-- **Corollary of A09** for `U = W + hV`, `0 < h ≤ 1`. -/
theorem exists_commutator_psiCut {W V : Pos d → ℝ} {v₀ B : ℝ} (hP : Pots W V v₀ B) (K : ℝ)
    (J : ℕ) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ j ≤ J,
      ‖opX (fun x => W x + h * V x) * opP h (psiCut K j) -
        opP h (psiCut K j) * opX (fun x => W x + h * V x)‖ ≤ A * h ∧
      ‖opP h (psiCut K j) * opX (fun x => W x + h * V x) *
        (opP h fun p : Pos d => 1 - psiCut K (j + 1) p)‖ ≤ A * h ^ 2 ∧
      ‖(opP h fun p : Pos d => 1 - psiCut K (j + 1) p) * opX (fun x => W x + h * V x) *
        opP h (psiCut K j)‖ ≤ A * h ^ 2 := by
  obtain ⟨M, -, hM⟩ := exists_bound_add_mul hP 2
  obtain ⟨A, hA, h1⟩ := exists_commutator_psiCut_of_bound d K M J
  exact ⟨A, hA, fun h hh hh1 j hj =>
    h1 _ (contDiff_infty.1 (hM h hh hh1).1 2) (hM h hh hh1).2 h hh j hj⟩

/-! ## The Hamiltonian and `ψ_j(hD)` -/

/-- `H ψ_j(hD) = ψ_j(hD) H - [U, ψ_j(hD)]`. -/
theorem ham_mul_opP_psiCut (h : ℝ) (m U : Pos d → ℝ) (K : ℝ) (j : ℕ) :
    ham h m U * opP h (psiCut K j) = opP h (psiCut K j) * ham h m U +
      -(opX U * opP h (psiCut K j) - opP h (psiCut K j) * opX U) := by
  have h1 : opP h m * opP h (psiCut K j) = opP h (psiCut K j) * opP h m :=
    (Kinetic.fourierMul_commute _ _).eq
  rw [ham, sub_mul, mul_sub, h1]
  abel

private theorem integrable_normSq_and_eq (g : L2 d) :
    Integrable (fun x => ‖g x‖ ^ 2) ∧ ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have h := Kinetic.inner_mulFn_self (a := fun _ : Pos d => 1) (memLp_top_const _) g
  simp only [one_mul, Complex.ofReal_one, Kinetic.mulFn_one] at h
  refine ⟨h.1, ?_⟩
  have h2 : ⟪g, g⟫_ℂ = ((∫ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := h.2
  rw [inner_self_eq_norm_sq_to_K] at h2
  refine Complex.ofReal_injective ?_
  rw [← h2, Complex.ofReal_pow]
  rfl

/-- On the range of `ψ_j(hD)`, `j ≤ 2`, the operator `m(hD)` is at least `B + 1`. -/
theorem le_re_inner_opP_m_psiCut {B : ℝ} (C : Cut d B) {j : ℕ} (hj : j ≤ 2) (h : ℝ) (y : L2 d) :
    (B + 1) * ‖opP h (psiCut C.K j) y‖ ^ 2 ≤
      (⟪opP h (psiCut C.K j) y, opP h C.m (opP h (psiCut C.K j) y)⟫_ℂ).re := by
  obtain ⟨M, hM⟩ := C.m_bounded 0
  have hm : MemLp (fun ζ : Pos d => (C.m ((2 * Real.pi * h) • ζ) : ℂ)) ∞ volume :=
    memLp_top_of_bdd (u := M) (C.m_smooth.continuous.comp (continuous_const_smul _)) fun ζ => by
      have := hM ((2 * Real.pi * h) • ζ)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  set g := opP h (psiCut C.K j) y with hg
  obtain ⟨h1, h2⟩ := Kinetic.inner_fourierMul_self hm g
  obtain ⟨h4, h3⟩ := integrable_normSq_and_eq (𝓕 g)
  rw [Lp.norm_fourier_eq] at h3
  rw [show opP h C.m g = fourierMul (fun ζ => (C.m ((2 * Real.pi * h) • ζ) : ℂ)) g from rfl, h2,
    Complex.ofReal_re, h3, ← integral_const_mul]
  refine integral_mono_ae (h4.const_mul _) h1 ?_
  filter_upwards [Kinetic.fourier_fourierMul_ae (memLp_top_psiCut h C.K j) y] with ζ hζ
  beta_reduce
  rw [hg, opP, hζ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (psiCut_nonneg _ _ _), mul_pow,
    ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_psiCut_sq_le C hj _) (sq_nonneg _)

/-- On the range of `ψ_j(hD)`, `j ≤ 2`, the Hamiltonian is at least `B + 1 - u`, if `U ≤ u`. -/
theorem le_re_inner_ham_psiCut {B : ℝ} (C : Cut d B) {j : ℕ} (hj : j ≤ 2) (h : ℝ) {U : Pos d → ℝ}
    (hU : Continuous U) {b u : ℝ} (hb : ∀ x, |U x| ≤ b) (hu : ∀ x, U x ≤ u) (y : L2 d) :
    (B + 1 - u) * ‖opP h (psiCut C.K j) y‖ ^ 2 ≤
      (⟪opP h (psiCut C.K j) y, ham h C.m U (opP h (psiCut C.K j) y)⟫_ℂ).re := by
  have h1 := le_re_inner_opP_m_psiCut C hj h y
  set g := opP h (psiCut C.K j) y with hg
  obtain ⟨h2, h3⟩ := Kinetic.inner_mulFn_self (memLp_top_of_bdd hU hb) g
  have h4 : (⟪g, opX U g⟫_ℂ).re ≤ u * ‖g‖ ^ 2 := by
    obtain ⟨h5, h6⟩ := integrable_normSq_and_eq g
    rw [show opX U g = mulFn (fun x => (U x : ℂ)) g from rfl, h3, Complex.ofReal_re, h6,
      ← integral_const_mul]
    refine integral_mono h2 (h5.const_mul u) fun x => ?_
    exact mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)
  have h5 : (⟪g, ham h C.m U g⟫_ℂ).re = (⟪g, opP h C.m g⟫_ℂ).re - (⟪g, opX U g⟫_ℂ).re := by
    rw [ham, _root_.sub_apply, inner_sub_right, Complex.sub_re]
  rw [h5]
  linarith

end Psi

end NextOrder.Asm
