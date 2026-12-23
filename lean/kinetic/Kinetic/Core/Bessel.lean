/-
Kinetic energy at prescribed density: countable Bessel families.
Everything in this file is proved.
-/
module

public import Kinetic.Sanity.Factorization
public import Kinetic.Sanity.Scaling
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Bessel families

A family `g_j` in a complex Hilbert space `H` is a *Bessel family* (`IsBessel g`) if
`∑_j |⟨g_j, h⟩|² ≤ ‖h‖²` for all `h`.  No orthogonality and no normalization is assumed.  All sums
are in `[0,∞]`; the abstract facts hold for any index type.

1. **New families from old.**  `IsBessel.of_dual` is the general rule: if
   `⟨G_{ij}, k⟩ = ⟨g^i_j, a_i(k)⟩` and `∑_i ‖a_i(k)‖² ≤ ‖k‖²`, then `(G_{ij})_{i,j}` is Bessel.
   Special cases: `map`, `sigma_map`, `prod_map`, `comp_injective`, `smul`, `extend`, `dilate`.
2. **Integrals.**  `∑_j ∫ |⟨g_j, v(x)⟩|² ≤ ∫ ‖v(x)‖²` (`IsBessel.tsum_lintegral_inner_le`), for
   every `v`, measurable or not.
3. **Comparison of quadratic forms.**  For `N ≥ 0`, `G_j = P(χ g_j)` and `P* k = ⟨φ^x, k⟩`:
   `∑_j ⟨G_j, N G_j⟩ ≤ ∫ |χ(x)|² ⟨φ^x, N φ^x⟩ dx` (`IsBessel.tsum_form_convolution_le`; abstract
   version `IsBessel.tsum_form_le_lintegral`).  With `N + D ≥ 0` this bounds `-∑ ⟨G_j, D G_j⟩`.
4. **Densities.**  Measurability, Tonelli and finiteness of `∑_j |g_j(x)|²`.
5. **Spin.**  `component σ` and `spinEmbed σ`; the family `q^{-1/2} (g_j)_σ` is Bessel, with density
   `ρ/q` and energy divided by `q`; the family `g_j ⊗ e_σ` is Bessel, with density `q ρ`.
6. **The headlines for scalar families.**  `lowerBound_iff_scalar`, `upperBound_iff_scalar`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace Kinetic

/-! ## Definition and first properties -/

section Abstract

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι κ : Type*}

/-- `(g_j)` is a **Bessel family**: `∑_j |⟨g_j, h⟩|² ≤ ‖h‖²` for all `h`, as a sum in `[0,∞]`. -/
def IsBessel (g : ι → H) : Prop := ∀ h : H, ∑' j, ‖⟪g j, h⟫_ℂ‖ₑ ^ 2 ≤ ‖h‖ₑ ^ 2

theorem ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Bessel's inequality for finite sums of real numbers. -/
theorem IsBessel.sum_le {g : ι → H} (hg : IsBessel g) (s : Finset ι) (h : H) :
    ∑ j ∈ s, ‖⟪g j, h⟫_ℂ‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  have h1 := (sum_le_tsum s).trans (hg h)
  simp_rw [← ofReal_norm_sq] at h1
  rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1

/-- It suffices to check finite sums. -/
theorem isBessel_iff_sum_le {g : ι → H} :
    IsBessel g ↔ ∀ (s : Finset ι) (h : H), ∑ j ∈ s, ‖⟪g j, h⟫_ℂ‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  refine ⟨fun hg => hg.sum_le, fun H h => tsum_eq_iSup_sum.trans_le (iSup_le fun s => ?_)⟩
  simp_rw [← ofReal_norm_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact ENNReal.ofReal_le_ofReal (H s h)

theorem IsBessel.summable {g : ι → H} (hg : IsBessel g) (h : H) :
    Summable fun j => ‖⟪g j, h⟫_ℂ‖ ^ 2 :=
  summable_of_sum_le (fun _ => by positivity) fun s => hg.sum_le s h

theorem IsBessel.norm_le_one {g : ι → H} (hg : IsBessel g) (j : ι) : ‖g j‖ ≤ 1 := by
  have h := hg.sum_le {j} (g j)
  rw [Finset.sum_singleton, inner_self_eq_norm_sq_to_K] at h
  have h1 : ‖((‖g j‖ : ℂ)) ^ 2‖ = ‖g j‖ ^ 2 := by simp
  have h2 : (‖g j‖ ^ 2) ^ 2 ≤ ‖g j‖ ^ 2 := h1 ▸ h
  by_contra hn
  have h3 : 1 < ‖g j‖ ^ 2 := one_lt_pow₀ (not_le.1 hn) two_ne_zero
  nlinarith

/-- It suffices to check Bessel's inequality on a dense set, for instance on `L¹ ∩ L²`. -/
theorem isBessel_of_dense {g : ι → H} {D : Set H} (hD : Dense D)
    (h : ∀ x ∈ D, ∑' j, ‖⟪g j, x⟫_ℂ‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2) : IsBessel g := by
  refine isBessel_iff_sum_le.2 fun s => ?_
  have hcl : IsClosed {x : H | ∑ j ∈ s, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine fun x => hcl.closure_subset_iff.2 (fun y hy => ?_) (hD x)
  have h1 := (sum_le_tsum s).trans (h y hy)
  simp_rw [← ofReal_norm_sq] at h1
  rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1

theorem isBessel_of_orthonormal {g : ι → H} (hg : Orthonormal ℂ g) : IsBessel g :=
  isBessel_iff_sum_le.2 fun s h => hg.sum_inner_products_le (s := s) h

/-! ## New families from old -/

/-- **The general rule.**  If `⟨G_{ij}, k⟩ = ⟨g^i_j, a_i(k)⟩` with Bessel families `g^i` and
`∑_i ‖a_i(k)‖² ≤ ‖k‖²`, then `(G_{ij})_{i,j}` is a Bessel family. -/
theorem IsBessel.of_dual {κ : ι → Type*} {g : ∀ i, κ i → H} (hg : ∀ i, IsBessel (g i))
    {G : (Σ i, κ i) → K} (a : ι → K → H) (hG : ∀ i j k, ⟪G ⟨i, j⟩, k⟫_ℂ = ⟪g i j, a i k⟫_ℂ)
    (ha : ∀ k, ∑' i, ‖a i k‖ₑ ^ 2 ≤ ‖k‖ₑ ^ 2) : IsBessel G := fun k => by
  rw [tsum_sigma']
  simp_rw [hG]
  exact (tsum_le_tsum fun i => hg i (a i k)).trans (ha k)

/-- The rule for one family. -/
theorem IsBessel.of_dual_single {g : ι → H} (hg : IsBessel g) {G : ι → K} (a : K → H)
    (hG : ∀ j k, ⟪G j, k⟫_ℂ = ⟪g j, a k⟫_ℂ) (ha : ∀ k, ‖a k‖ ≤ ‖k‖) : IsBessel G := fun k => by
  simp_rw [hG]
  refine (hg (a k)).trans ?_
  rw [← ofReal_norm_sq, ← ofReal_norm_sq]
  exact ENNReal.ofReal_le_ofReal (by gcongr; exact ha k)

/-- A subfamily of a Bessel family. -/
theorem IsBessel.comp_injective {g : ι → H} (hg : IsBessel g) {e : κ → ι}
    (he : Function.Injective e) : IsBessel (g ∘ e) := fun h =>
  (tsum_comp_le_tsum_of_injective he fun j => ‖⟪g j, h⟫_ℂ‖ₑ ^ 2).trans (hg h)

theorem isBessel_comp_equiv {g : ι → H} (e : κ ≃ ι) : IsBessel (g ∘ e) ↔ IsBessel g :=
  ⟨fun h => by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h => h.comp_injective e.injective⟩

/-- Factors of modulus at most one. -/
theorem IsBessel.smul {g : ι → H} (hg : IsBessel g) {c : ι → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) :
    IsBessel fun j => c j • g j := fun h => by
  refine (tsum_le_tsum fun j => ?_).trans (hg h)
  rw [← ofReal_norm_sq, ← ofReal_norm_sq, inner_smul_left, norm_mul, RCLike.norm_conj]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (hc j)

/-- Extension by `0` to a larger index type. -/
theorem IsBessel.extend {g : ι → H} (hg : IsBessel g) {e : ι → κ} (he : Function.Injective e) :
    IsBessel (Function.extend e g 0) := fun h => by
  have h1 : (fun k => ‖⟪Function.extend e g 0 k, h⟫_ℂ‖ₑ ^ 2) =
      Function.extend e (fun j => ‖⟪g j, h⟫_ℂ‖ₑ ^ 2) 0 := by
    funext k
    by_cases hk : ∃ j, e j = k
    · obtain ⟨j, rfl⟩ := hk
      rw [he.extend_apply, he.extend_apply]
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
      simp
  rw [h1, tsum_extend_zero he]
  exact hg h

/-- Sums over an extension by `0`. -/
theorem tsum_comp_extend {E : Type*} [Zero E] {e : ι → κ} (he : Function.Injective e) (g : ι → E)
    (F : E → ℝ≥0∞) (hF : F 0 = 0) : ∑' k, F (Function.extend e g 0 k) = ∑' j, F (g j) := by
  rw [← tsum_extend_zero he]
  refine tsum_congr fun k => ?_
  by_cases hk : ∃ j, e j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [he.extend_apply, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
    exact hF

/-- Convex combinations: weights `c_i` with `∑ |c_i|² ≤ 1`. -/
theorem IsBessel.sigma_smul {κ : ι → Type*} {g : ∀ i, κ i → H} (hg : ∀ i, IsBessel (g i))
    {c : ι → ℂ} (hc : ∑' i, ‖c i‖ₑ ^ 2 ≤ 1) :
    IsBessel fun p : Σ i, κ i => c p.1 • g p.1 p.2 :=
  IsBessel.of_dual hg (fun i k => starRingEnd ℂ (c i) • k)
    (fun i j k => by rw [inner_smul_left, inner_smul_right]) fun k => by
      simp_rw [eNorm_smul, mul_pow, RCLike.eNorm_conj]
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left' hc

variable [CompleteSpace H] [CompleteSpace K]

/-- **The image of a Bessel family under a contraction.** -/
theorem IsBessel.map {g : ι → H} (hg : IsBessel g) (T : H →L[ℂ] K) (hT : ‖T‖ ≤ 1) :
    IsBessel fun j => T (g j) :=
  hg.of_dual_single (ContinuousLinearMap.adjoint T)
    (fun j k => (ContinuousLinearMap.adjoint_inner_right T (g j) k).symm) fun k => by
      refine (ContinuousLinearMap.le_opNorm _ k).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) hT

theorem IsBessel.map_isometry {g : ι → H} (hg : IsBessel g) (T : H →ₗᵢ[ℂ] K) :
    IsBessel fun j => T (g j) :=
  hg.map T.toContinuousLinearMap T.norm_toContinuousLinearMap_le

/-- **Union of images.**  If `∑_i T_i T_i* ≤ 1`, that is `∑_i ‖T_i* k‖² ≤ ‖k‖²`, then the images
`T_i g^i_j`, for all `i` and `j` together, form a Bessel family. -/
theorem IsBessel.sigma_map {κ : ι → Type*} {g : ∀ i, κ i → H} (hg : ∀ i, IsBessel (g i))
    (T : ι → H →L[ℂ] K)
    (hT : ∀ k, ∑' i, ‖ContinuousLinearMap.adjoint (T i) k‖ₑ ^ 2 ≤ ‖k‖ₑ ^ 2) :
    IsBessel fun p : Σ i, κ i => T p.1 (g p.1 p.2) :=
  IsBessel.of_dual hg (fun i => ContinuousLinearMap.adjoint (T i))
    (fun i j k => (ContinuousLinearMap.adjoint_inner_right (T i) (g i j) k).symm) hT

/-- The same for one Bessel family and several operators, for example a partition `∑ χ_i² ≤ 1`. -/
theorem IsBessel.prod_map {g : κ → H} (hg : IsBessel g) (T : ι → H →L[ℂ] K)
    (hT : ∀ k, ∑' i, ‖ContinuousLinearMap.adjoint (T i) k‖ₑ ^ 2 ≤ ‖k‖ₑ ^ 2) :
    IsBessel fun p : ι × κ => T p.1 (g p.2) :=
  (isBessel_comp_equiv (Equiv.sigmaEquivProd ι κ)).1
    (IsBessel.sigma_map (fun _ => hg) T hT)

end Abstract

/-! ## Integrals -/

section Integrals

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι κ : Type*}
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- One half of Tonelli's theorem needs neither measurability nor countability. -/
theorem tsum_lintegral_le (f : ι → X → ℝ≥0∞) : ∑' j, ∫⁻ x, f j x ∂μ ≤ ∫⁻ x, ∑' j, f j x ∂μ := by
  classical
  refine tsum_eq_iSup_sum.trans_le (iSup_le fun s => ?_)
  refine le_trans ?_ (lintegral_mono fun x => sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

/-- **`∑_j ∫ |⟨g_j, v(x)⟩|² dμ ≤ ∫ ‖v(x)‖² dμ`** in `[0,∞]`, for every function `v` with values in
`H`.  Measurability is not needed. -/
theorem IsBessel.tsum_lintegral_inner_le {g : ι → H} (hg : IsBessel g) (v : X → H) :
    ∑' j, ∫⁻ x, ‖⟪g j, v x⟫_ℂ‖ₑ ^ 2 ∂μ ≤ ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ :=
  (tsum_lintegral_le _).trans (lintegral_mono fun x => hg (v x))

/-- The same with a weight. -/
theorem IsBessel.tsum_lintegral_mul_inner_le {g : ι → H} (hg : IsBessel g) (w : X → ℝ≥0∞)
    (v : X → H) :
    ∑' j, ∫⁻ x, w x * ‖⟪g j, v x⟫_ℂ‖ₑ ^ 2 ∂μ ≤ ∫⁻ x, w x * ‖v x‖ₑ ^ 2 ∂μ :=
  (tsum_lintegral_le _).trans (lintegral_mono fun x => by
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact hg (v x))

/-! ## Comparison of quadratic forms -/

/-- The form of a bounded operator along an `L²` function is integrable. -/
theorem integrable_form {Φ : X → K} (hΦ : MemLp Φ 2 μ) (N : K →L[ℂ] K) :
    Integrable (fun x => (⟪Φ x, N (Φ x)⟫_ℂ).re) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) hΦ.toLp (N.comp_memLp' hΦ).toLp).re.congr ?_
  filter_upwards [hΦ.coeFn_toLp, (N.comp_memLp' hΦ).coeFn_toLp] with x h1 h2
  rw [h1, h2]
  rfl

variable [CompleteSpace K]

/-- For `N ≥ 0` there is `B` with `⟨x, N x⟩ = ‖B x‖²`. -/
theorem exists_form_eq_norm_sq {N : K →L[ℂ] K} (hN : 0 ≤ N) :
    ∃ B : K →L[ℂ] K, ∀ x, ENNReal.ofReal (⟪x, N x⟫_ℂ).re = ‖B x‖ₑ ^ 2 :=
  ⟨opSqrt N, fun x => by rw [← norm_sqrt_sq hN, ofReal_norm_sq]⟩

theorem form_nonneg {N : K →L[ℂ] K} (hN : 0 ≤ N) (x : K) : 0 ≤ (⟪x, N x⟫_ℂ).re := by
  rw [← norm_sqrt_sq hN]
  positivity

/-- **Comparison of a Bessel family with a continuous family**, abstract form.  Let `g` be a Bessel
family in `H`, let `⟨k, G_j⟩ = ⟨a(k), g_j⟩` and `‖a(k)‖² ≤ ∫ w(x) |⟨Φ(x), k⟩|² dμ`.  Then
`∑_j ⟨G_j, N G_j⟩ ≤ ∫ w(x) ⟨Φ(x), N Φ(x)⟩ dμ` in `[0,∞]` for every bounded `N ≥ 0`. -/
theorem IsBessel.tsum_form_le_lintegral {g : ι → H} (hg : IsBessel g) {G : ι → K} {a : K → H}
    {w : X → ℝ≥0∞} {Φ : X → K} (hG : ∀ j k, ⟪k, G j⟫_ℂ = ⟪a k, g j⟫_ℂ)
    (ha : ∀ k, ‖a k‖ₑ ^ 2 ≤ ∫⁻ x, w x * ‖⟪Φ x, k⟫_ℂ‖ₑ ^ 2 ∂μ) {N : K →L[ℂ] K} (hN : 0 ≤ N) :
    ∑' j, ENNReal.ofReal (⟪G j, N (G j)⟫_ℂ).re ≤
      ∫⁻ x, w x * ENNReal.ofReal (⟪Φ x, N (Φ x)⟫_ℂ).re ∂μ := by
  obtain ⟨B, hB⟩ := exists_form_eq_norm_sq hN
  obtain ⟨s, o, -⟩ := exists_hilbertBasis ℂ K
  simp_rw [hB]
  calc ∑' j, ‖B (G j)‖ₑ ^ 2
      = ∑' i, ∑' j, ‖⟪g j, a (ContinuousLinearMap.adjoint B (o i))⟫_ℂ‖ₑ ^ 2 := by
        rw [tsum_comm]
        refine tsum_congr fun j => ?_
        rw [← o.tsum_eNorm_inner_sq]
        refine tsum_congr fun i => ?_
        rw [← ContinuousLinearMap.adjoint_inner_left, hG, ← ofReal_norm_sq, ← ofReal_norm_sq,
          norm_inner_symm]
    _ ≤ ∑' i, ∫⁻ x, w x * ‖⟪Φ x, ContinuousLinearMap.adjoint B (o i)⟫_ℂ‖ₑ ^ 2 ∂μ :=
        tsum_le_tsum fun i => (hg _).trans (ha _)
    _ ≤ ∫⁻ x, ∑' i, w x * ‖⟪Φ x, ContinuousLinearMap.adjoint B (o i)⟫_ℂ‖ₑ ^ 2 ∂μ :=
        tsum_lintegral_le _
    _ = ∫⁻ x, w x * ‖B (Φ x)‖ₑ ^ 2 ∂μ := lintegral_congr fun x => by
        rw [ENNReal.tsum_mul_left, ← o.tsum_eNorm_inner_sq]
        congr 1
        refine tsum_congr fun i => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, ← ofReal_norm_sq, ← ofReal_norm_sq,
          norm_inner_symm]

/-- **Bessel on a patch.**  Let `g` be a Bessel family in `L²(μ)` and `P` a bounded operator whose
adjoint is `(P* k)(x) = ⟨φ^x, k⟩`, for instance a self-adjoint convolution.  Let `χ` be bounded and
`f_j = χ g_j`.  Then `∑_j ⟨P f_j, N P f_j⟩ ≤ ∫ |χ(x)|² ⟨φ^x, N φ^x⟩ dμ` in `[0,∞]` for `N ≥ 0`. -/
theorem IsBessel.tsum_form_convolution_le {g : ι → Lp ℂ 2 μ} (hg : IsBessel g)
    {P : Lp ℂ 2 μ →L[ℂ] K} {φ : X → K}
    (hP : ∀ k, ContinuousLinearMap.adjoint P k =ᵐ[μ] fun x => ⟪φ x, k⟫_ℂ)
    {χ : X → ℂ} (hχ : AEStronglyMeasurable χ μ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    {f : ι → Lp ℂ 2 μ} (hf : ∀ j, f j =ᵐ[μ] fun x => χ x * g j x) {N : K →L[ℂ] K} (hN : 0 ≤ N) :
    ∑' j, ENNReal.ofReal (⟪P (f j), N (P (f j))⟫_ℂ).re ≤
      ∫⁻ x, ‖χ x‖ₑ ^ 2 * ENNReal.ofReal (⟪φ x, N (φ x)⟫_ℂ).re ∂μ := by
  have hm (k : K) : MemLp (fun x => starRingEnd ℂ (χ x) * ContinuousLinearMap.adjoint P k x) 2 μ :=
    (Lp.memLp (ContinuousLinearMap.adjoint P k)).of_le_mul (c := C)
      ((Complex.continuous_conj.comp_aestronglyMeasurable hχ).mul (Lp.aestronglyMeasurable _))
      (.of_forall fun x => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  refine hg.tsum_form_le_lintegral (a := fun k => (hm k).toLp) (fun j k => ?_) (fun k => ?_) hN
  · rw [← ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf j, (hm k).coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul, RCLike.conj_conj]
    ring
  · rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    refine le_of_eq ?_
    norm_num
    refine lintegral_congr_ae ?_
    filter_upwards [(hm k).coeFn_toLp, hP k] with x h1 h2
    rw [h1, h2, eNorm_mul, RCLike.eNorm_conj, mul_pow]

/-- Comparison with a Hilbert basis: `∑_j ⟨g_j, N g_j⟩ ≤ Tr N`. -/
theorem IsBessel.tsum_form_le_basis {g : ι → K} (hg : IsBessel g) {N : K →L[ℂ] K} (hN : 0 ≤ N)
    (b : HilbertBasis κ ℂ K) : ∑' j, ENNReal.ofReal (⟪g j, N (g j)⟫_ℂ).re ≤
      ∑' i, ENNReal.ofReal (⟪b i, N (b i)⟫_ℂ).re := by
  obtain ⟨B, hB⟩ := exists_form_eq_norm_sq hN
  obtain ⟨s, o, -⟩ := exists_hilbertBasis ℂ K
  simp_rw [hB, tsum_sq_eq_adjoint B b o, ← o.tsum_eNorm_inner_sq (B _)]
  rw [tsum_comm]
  refine tsum_le_tsum fun i => (hg (ContinuousLinearMap.adjoint B (o i))).trans' ?_
  refine le_of_eq (tsum_congr fun j => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, ← ofReal_norm_sq, ← ofReal_norm_sq, norm_inner_symm]

/-- The Hilbert–Schmidt sum over a Bessel family is at most the sum over a Hilbert basis. -/
theorem IsBessel.tsum_norm_sq_map_le [CompleteSpace H] {g : ι → H} (hg : IsBessel g) (T : H →L[ℂ] K)
    (b : HilbertBasis κ ℂ H) : ∑' j, ‖T (g j)‖ₑ ^ 2 ≤ ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  obtain ⟨s, o, -⟩ := exists_hilbertBasis ℂ K
  simp_rw [tsum_sq_eq_adjoint T b o, ← o.tsum_eNorm_inner_sq (T _)]
  rw [tsum_comm]
  refine tsum_le_tsum fun i => (hg (ContinuousLinearMap.adjoint T (o i))).trans' ?_
  refine le_of_eq (tsum_congr fun j => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, ← ofReal_norm_sq, ← ofReal_norm_sq, norm_inner_symm]

theorem neg_form_le {N D : K →L[ℂ] K} (hND : 0 ≤ N + D) (x : K) :
    -(⟪x, D x⟫_ℂ).re ≤ (⟪x, N x⟫_ℂ).re := by
  have h := form_nonneg hND x
  rw [add_apply, inner_add_right, Complex.add_re] at h
  linarith

/-- **Lower bound by the negative part**, finite sums: `N + D ≥ 0` gives
`-∑ ⟨f_j, D f_j⟩ ≤ ∑ ⟨f_j, N f_j⟩`. -/
theorem neg_sum_form_le {N D : K →L[ℂ] K} (hND : 0 ≤ N + D) (s : Finset ι) (f : ι → K) :
    -∑ j ∈ s, (⟪f j, D (f j)⟫_ℂ).re ≤ ∑ j ∈ s, (⟪f j, N (f j)⟫_ℂ).re := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun j _ => neg_form_le hND (f j)

/-- The same in `[0,∞]`, for any family. -/
theorem tsum_ofReal_neg_form_le {N D : K →L[ℂ] K} (hND : 0 ≤ N + D) (f : ι → K) :
    ∑' j, ENNReal.ofReal (-(⟪f j, D (f j)⟫_ℂ).re) ≤ ∑' j, ENNReal.ofReal (⟪f j, N (f j)⟫_ℂ).re :=
  tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (neg_form_le hND (f j))

/-- **Lower bound of an energy by the negative part, without subtraction.**  If
`p_j ≤ t_j - c ⟨f_j, D f_j⟩` with `c ≥ 0` and `N + D ≥ 0`, then
`∑ p_j ≤ ∑ t_j + c ∑ ⟨f_j, N f_j⟩` in `[0,∞]`. -/
theorem tsum_ofReal_le_add_form {N D : K →L[ℂ] K} (hND : 0 ≤ N + D) (f : ι → K)
    {c : ℝ} (hc : 0 ≤ c) {p t : ι → ℝ} (h : ∀ j, p j ≤ t j - c * (⟪f j, D (f j)⟫_ℂ).re) :
    ∑' j, ENNReal.ofReal (p j) ≤
      ∑' j, ENNReal.ofReal (t j) +
        ENNReal.ofReal c * ∑' j, ENNReal.ofReal (⟪f j, N (f j)⟫_ℂ).re := by
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun j => ?_
  rw [← ENNReal.ofReal_mul hc]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  nlinarith [h j, mul_le_mul_of_nonneg_left (neg_form_le hND (f j)) hc]

/-- The real version with a Bochner integral.  If `∑ ‖G_j‖² < ∞` and
`∑ ⟨G_j, N G_j⟩ ≤ ∫ ⟨Φ, N Φ⟩` in `[0,∞]`, with `N ≥ 0`, `N + D ≥ 0`, `Φ ∈ L²`, then
`∑ ⟨G_j, D G_j⟩` converges and is at least `-∫ ⟨Φ, N Φ⟩`. -/
theorem neg_integral_le_tsum_form {N D : K →L[ℂ] K} (hN : 0 ≤ N) (hND : 0 ≤ N + D) {G : ι → K}
    (hG : ∑' j, ‖G j‖ₑ ^ 2 ≠ ⊤) {Φ : X → K} (hΦ : MemLp Φ 2 μ)
    (h : ∑' j, ENNReal.ofReal (⟪G j, N (G j)⟫_ℂ).re ≤
      ∫⁻ x, ENNReal.ofReal (⟪Φ x, N (Φ x)⟫_ℂ).re ∂μ) :
    Summable (fun j => (⟪G j, D (G j)⟫_ℂ).re) ∧
      -∫ x, (⟪Φ x, N (Φ x)⟫_ℂ).re ∂μ ≤ ∑' j, (⟪G j, D (G j)⟫_ℂ).re := by
  have hs : Summable fun j => ‖G j‖ ^ 2 := by simpa using ENNReal.summable_toReal hG
  have hf (T : K →L[ℂ] K) : Summable fun j => (⟪G j, T (G j)⟫_ℂ).re := by
    refine Summable.of_norm_bounded (hs.mul_left ‖T‖) fun j => ?_
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith [T.le_opNorm (G j), norm_nonneg (G j)]
  refine ⟨hf D, ?_⟩
  have h1 : ∑' j, (⟪G j, N (G j)⟫_ℂ).re ≤ ∫ x, (⟪Φ x, N (Φ x)⟫_ℂ).re ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => form_nonneg hN _),
      ENNReal.ofReal_tsum_of_nonneg (fun j => form_nonneg hN _) (hf N),
      ofReal_integral_eq_lintegral_ofReal (integrable_form hΦ N)
        (.of_forall fun x => form_nonneg hN _)]
    exact h
  have h2 := ((hf D).neg).tsum_le_tsum (fun j => neg_form_le hND (G j)) (hf N)
  rw [tsum_neg] at h2
  linarith

end Integrals

/-! ## Densities -/

section Density

variable {K : Type*} [NormedAddCommGroup K] {ι : Type*}
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem lp_enorm_sq (f : Lp K 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem aemeasurable_enorm_sq (f : Lp K 2 μ) : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) μ :=
  (Lp.aestronglyMeasurable f).eNorm.pow_const 2

/-- The density `∑_j |g_j|²` is almost everywhere measurable. -/
theorem aemeasurable_tsum_enorm_sq [Countable ι] (g : ι → Lp K 2 μ) :
    AEMeasurable (fun x => ∑' j, ‖g j x‖ₑ ^ 2) μ :=
  AEMeasurable.tsum fun j => aemeasurable_enorm_sq (g j)

/-- Tonelli with a weight: `∫ w ∑ |g_j|² = ∑ ∫ w |g_j|²`. -/
theorem lintegral_mul_tsum_enorm_sq [Countable ι] (g : ι → Lp K 2 μ) {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) :
    ∫⁻ x, w x * ∑' j, ‖g j x‖ₑ ^ 2 ∂μ = ∑' j, ∫⁻ x, w x * ‖g j x‖ₑ ^ 2 ∂μ := by
  simp_rw [← ENNReal.tsum_mul_left]
  exact lintegral_tsum fun j => hw.mul (aemeasurable_enorm_sq (g j))

/-- `∫ ∑ |g_j|² = ∑ ‖g_j‖²`. -/
theorem lintegral_tsum_enorm_sq [Countable ι] (g : ι → Lp K 2 μ) :
    ∫⁻ x, ∑' j, ‖g j x‖ₑ ^ 2 ∂μ = ∑' j, ‖g j‖ₑ ^ 2 := by
  simp_rw [lp_enorm_sq]
  exact lintegral_tsum fun j => aemeasurable_enorm_sq (g j)

/-- The density of `(χ g_j)` is `|χ|² ∑ |g_j|²`. -/
theorem tsum_enorm_sq_mul [Countable ι] {f g : ι → Lp ℂ 2 μ} {χ : X → ℂ}
    (hf : ∀ j, f j =ᵐ[μ] fun x => χ x * g j x) :
    ∀ᵐ x ∂μ, ∑' j, ‖f j x‖ₑ ^ 2 = ‖χ x‖ₑ ^ 2 * ∑' j, ‖g j x‖ₑ ^ 2 := by
  filter_upwards [ae_all_iff.2 hf] with x hx
  simp_rw [hx, eNorm_mul, mul_pow, ENNReal.tsum_mul_left]

theorem ae_tsum_enorm_sq_lt_top [Countable ι] {g : ι → Lp K 2 μ} (h : ∑' j, ‖g j‖ₑ ^ 2 ≠ ⊤) :
    ∀ᵐ x ∂μ, ∑' j, ‖g j x‖ₑ ^ 2 < ⊤ :=
  ae_lt_top' (aemeasurable_tsum_enorm_sq g) (by rwa [lintegral_tsum_enorm_sq])

/-- A density in `[0,∞]` and as a convergent sum of real numbers. -/
theorem tsum_enorm_sq_eq_ofReal_iff {a : ι → K} {r : ℝ} (hr : 0 ≤ r) :
    ∑' j, ‖a j‖ₑ ^ 2 = ENNReal.ofReal r ↔ HasSum (fun j => ‖a j‖ ^ 2) r := by
  simp_rw [← ofReal_norm_sq]
  constructor
  · intro h
    have hs : Summable fun j => ‖a j‖ ^ 2 := by
      have h1 := ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)
      simpa using h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs,
      ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun j => by positivity) hr] at h
    exact h ▸ hs.hasSum
  · intro h
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h.summable]

/-- If the family has density `ρ`, then `∑_j ∫ w |g_j|² = ∫ w ρ` for bounded real `w`, with an
absolutely convergent sum of Bochner integrals. -/
theorem hasSum_integral_mul_norm_sq [Countable ι] {g : ι → Lp K 2 μ} {ρ : X → ℝ}
    (hg : ∀ᵐ x ∂μ, HasSum (fun j => ‖g j x‖ ^ 2) (ρ x)) (hρ : Integrable ρ μ) {w : X → ℝ}
    (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    HasSum (fun j => ∫ x, w x * ‖g j x‖ ^ 2 ∂μ) (∫ x, w x * ρ x ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun j x => C * ‖g j x‖ ^ 2)
    (fun j => hw.mul ((Lp.aestronglyMeasurable (g j)).norm.pow 2)) (fun j => .of_forall fun x => ?_)
    (hg.mono fun x hx => hx.summable.mul_left C) ?_ (hg.mono fun x hx => hx.mul_left (w x))
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hC x) (by positivity)
  · exact (hρ.const_mul C).congr (hg.mono fun x hx => ((hx.mul_left C).tsum_eq).symm)

end Density

/-! ## Dilations -/

section Dilation

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem coeFn_dilation_aux {s : ℝ} (hs : 0 < s) (f : Lp K 2 (volume : Measure (Pos d))) :
    ((memLp_comp_dilation (Lp.memLp f) hs).const_smul √(s ^ d)).toLp =ᵐ[volume]
      fun x => √(s ^ d) • f (s • x) := MemLp.coeFn_toLp _

/-- The isometry `f ↦ s^{d/2} f(s ·)` of `L²(ℝ^d; K)`, for every Hilbert space `K`. -/
noncomputable def dilateLp (s : ℝ) (hs : 0 < s) :
    Lp K 2 (volume : Measure (Pos d)) →ₗᵢ[ℂ] Lp K 2 (volume : Measure (Pos d)) where
  toFun f := ((memLp_comp_dilation (Lp.memLp f) hs).const_smul √(s ^ d)).toLp
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_dilation_aux hs (f + g), coeFn_dilation_aux hs f, coeFn_dilation_aux hs g,
      Lp.coeFn_add ((memLp_comp_dilation (Lp.memLp f) hs).const_smul √(s ^ d)).toLp
        ((memLp_comp_dilation (Lp.memLp g) hs).const_smul √(s ^ d)).toLp,
      ae_comp_dilation (Lp.coeFn_add f g) hs] with x h1 h2 h3 h4 h5
    rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, smul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_dilation_aux hs (c • f), coeFn_dilation_aux hs f,
      Lp.coeFn_smul c ((memLp_comp_dilation (Lp.memLp f) hs).const_smul √(s ^ d)).toLp,
      ae_comp_dilation (Lp.coeFn_smul c f) hs] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_comm]
  norm_map' f := by
    have hsd : 0 < s ^ d := by positivity
    have h : ‖((memLp_comp_dilation (Lp.memLp f) hs).const_smul √(s ^ d)).toLp‖ₑ ^ 2 =
        ‖f‖ₑ ^ 2 := by
      rw [lp_enorm_sq, lp_enorm_sq]
      refine (lintegral_congr_ae
        (g := fun x => ENNReal.ofReal (s ^ d) * ‖f (s • x)‖ₑ ^ 2) ?_).trans ?_
      · filter_upwards [coeFn_dilation_aux hs f] with x hx
        rw [hx, eNorm_smul, mul_pow, enorm_sqrt_pow_sq hs]
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_comp_dilation (fun x => ‖f x‖ₑ ^ 2) hs, ← mul_assoc,
          ← ENNReal.ofReal_mul hsd.le, mul_inv_cancel₀ hsd.ne', ENNReal.ofReal_one, one_mul]
    have h2 := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_pow, toReal_eNorm] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem coeFn_dilateLp {s : ℝ} (hs : 0 < s) (f : Lp K 2 (volume : Measure (Pos d))) :
    dilateLp s hs f =ᵐ[volume] fun x => √(s ^ d) • f (s • x) := coeFn_dilation_aux hs f

/-- The density of `s^{d/2} g_j(s ·)` is `s^d ρ(s ·)`. -/
theorem tsum_enorm_sq_dilateLp {ι : Type*} [Countable ι]
    (g : ι → Lp K 2 (volume : Measure (Pos d))) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ x, ∑' j, ‖dilateLp s hs (g j) x‖ₑ ^ 2 =
      ENNReal.ofReal (s ^ d) * ∑' j, ‖g j (s • x)‖ₑ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun j => coeFn_dilateLp hs (g j)] with x hx
  simp_rw [hx, eNorm_smul, mul_pow, enorm_sqrt_pow_sq hs, ENNReal.tsum_mul_left]

variable [CompleteSpace K]

/-- `∫ |∇ (s^{d/2} f(s ·))|² = s² ∫ |∇f|²`. -/
theorem dirichlet_dilateLp {s : ℝ} (hs : 0 < s) (f : Lp K 2 (volume : Measure (Pos d))) :
    dirichlet (dilateLp s hs f : Pos d → K) =
      ENNReal.ofReal (s ^ 2) * dirichlet (f : Pos d → K) := by
  rw [dirichlet_congr (coeFn_dilateLp hs f), dirichlet_const_smul (fun x => f (s • x)),
    enorm_sqrt_pow_sq hs, dirichlet_dilation _ hs]

/-- The family `s^{d/2} g_j(s ·)` is Bessel. -/
theorem IsBessel.dilate {ι : Type*} {g : ι → Lp K 2 (volume : Measure (Pos d))} (hg : IsBessel g)
    {s : ℝ} (hs : 0 < s) : IsBessel fun j => dilateLp s hs (g j) :=
  hg.map_isometry (dilateLp s hs)

end Dilation

/-! ## Spin components -/

section Spin

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℕ} {ι : Type*}

/-- The component `f_σ` of `f ∈ L²(X; ℂ^q)`. -/
noncomputable def component (σ : Fin q) : Lp (EuclideanSpace ℂ (Fin q)) 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (EuclideanSpace.proj σ : EuclideanSpace ℂ (Fin q) →L[ℂ] ℂ).compLpL 2 μ

/-- The function `f ⊗ e_σ`, for `f ∈ L²(X; ℂ)`. -/
noncomputable def spinEmbed (σ : Fin q) : Lp ℂ 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin q)) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single σ (1 : ℂ))).compLpL 2 μ

theorem coeFn_component (σ : Fin q) (f : Lp (EuclideanSpace ℂ (Fin q)) 2 μ) :
    component σ f =ᵐ[μ] fun x => f x σ := ContinuousLinearMap.coeFn_compLpL _ f

theorem coeFn_spinEmbed (σ : Fin q) (f : Lp ℂ 2 μ) :
    spinEmbed σ f =ᵐ[μ] fun x => f x • EuclideanSpace.single σ (1 : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL _ f

theorem inner_spinEmbed_left (σ : Fin q) (f : Lp ℂ 2 μ) (g : Lp (EuclideanSpace ℂ (Fin q)) 2 μ) :
    ⟪spinEmbed σ f, g⟫_ℂ = ⟪f, component σ g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spinEmbed σ f, coeFn_component σ g] with x h1 h2
  rw [h1, h2, inner_smul_left, EuclideanSpace.inner_single_left, RCLike.inner_apply]
  simp [mul_comm]

theorem inner_component_left (σ : Fin q) (f : Lp (EuclideanSpace ℂ (Fin q)) 2 μ) (g : Lp ℂ 2 μ) :
    ⟪component σ f, g⟫_ℂ = ⟪f, spinEmbed σ g⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_spinEmbed_left, inner_conj_symm]

theorem enorm_sq_eq_sum (v : EuclideanSpace ℂ (Fin q)) : ‖v‖ₑ ^ 2 = ∑ σ, ‖v σ‖ₑ ^ 2 := by
  simp_rw [← ofReal_norm_sq]
  rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]

theorem enorm_spinEmbed (σ : Fin q) (f : Lp ℂ 2 μ) : ‖spinEmbed σ f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  rw [lp_enorm_sq, lp_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_spinEmbed σ f] with x hx
  rw [hx, eNorm_smul, mul_pow, ← ofReal_norm_sq (EuclideanSpace.single σ (1 : ℂ))]
  simp

theorem sum_enorm_component (f : Lp (EuclideanSpace ℂ (Fin q)) 2 μ) :
    ∑ σ, ‖component σ f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  simp_rw [lp_enorm_sq]
  rw [← lintegral_finsetSum' _ fun σ _ => aemeasurable_enorm_sq (component σ f)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun σ => coeFn_component σ f] with x hx
  simp_rw [hx, enorm_sq_eq_sum]

/-- The factor `q^{-1/2}` of the average over spin. -/
noncomputable def spinFactor (q : ℕ) : ℂ := ((√(q : ℝ))⁻¹ : ℝ)

theorem enorm_spinFactor_sq {q : ℕ} (hq : 1 ≤ q) : ‖spinFactor q‖ₑ ^ 2 = (q : ℝ≥0∞)⁻¹ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← ofReal_norm_sq, spinFactor, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hq0.le, ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_natCast]

/-- The scalar family `q^{-1/2} (g_j)_σ` of a family `g_j` with values in `ℂ^q`. -/
noncomputable def spinAverage (g : ι → Lp (EuclideanSpace ℂ (Fin q)) 2 μ) (p : Fin q × ι) :
    Lp ℂ 2 μ := spinFactor q • component p.1 (g p.2)

/-- **Average over spin.**  If `(g_j)` is a Bessel family in `L²(X; ℂ^q)`, then the functions
`q^{-1/2} (g_j)_σ`, for all `σ` and `j` together, form a Bessel family in `L²(X; ℂ)`. -/
theorem IsBessel.spinAverage (hq : 1 ≤ q) {g : ι → Lp (EuclideanSpace ℂ (Fin q)) 2 μ}
    (hg : IsBessel g) : IsBessel (spinAverage g) := by
  refine (isBessel_comp_equiv (Equiv.sigmaEquivProd (Fin q) ι)).1 (IsBessel.of_dual
    (κ := fun _ => ι) (fun _ => hg) (fun σ k => starRingEnd ℂ (spinFactor q) • spinEmbed σ k)
    (fun σ j k => ?_) fun k => ?_)
  · change ⟪spinFactor q • Kinetic.component σ (g j), k⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, inner_component_left]
  · simp_rw [eNorm_smul, mul_pow, RCLike.eNorm_conj, enorm_spinFactor_sq hq, enorm_spinEmbed]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by simpa using (by omega : q ≠ 0))
        (ENNReal.natCast_ne_top q), one_mul]

/-- For one spin state the components alone form a Bessel family, without a factor. -/
theorem IsBessel.component {g : ι → Lp (EuclideanSpace ℂ (Fin q)) 2 μ} (hg : IsBessel g)
    (σ : Fin q) : IsBessel fun j => component σ (g j) :=
  hg.of_dual_single (spinEmbed σ) (fun j k => inner_component_left σ (g j) k) fun k => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_sq, ofReal_norm_sq,
      enorm_spinEmbed]

/-- The density of the spin average is `ρ / q`. -/
theorem tsum_enorm_sq_spinAverage [Countable ι] (hq : 1 ≤ q)
    (g : ι → Lp (EuclideanSpace ℂ (Fin q)) 2 μ) :
    ∀ᵐ x ∂μ, ∑' p, ‖spinAverage g p x‖ₑ ^ 2 = (q : ℝ≥0∞)⁻¹ * ∑' j, ‖g j x‖ₑ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun p : Fin q × ι =>
    Lp.coeFn_smul (spinFactor q) (component p.1 (g p.2)),
    ae_all_iff.2 fun p : Fin q × ι => coeFn_component p.1 (g p.2)] with x h1 h2
  have h3 (p : Fin q × ι) : ‖spinAverage g p x‖ₑ ^ 2 = (q : ℝ≥0∞)⁻¹ * ‖g p.2 x p.1‖ₑ ^ 2 := by
    rw [spinAverage, h1, Pi.smul_apply, h2, eNorm_smul, mul_pow, enorm_spinFactor_sq hq]
  simp_rw [h3, ENNReal.tsum_mul_left, enorm_sq_eq_sum]
  rw [tsum_prod' (f := fun p : Fin q × ι => ‖g p.2 x p.1‖ₑ ^ 2), tsum_comm]
  simp_rw [tsum_fintype]

/-- The family `g_j ⊗ e_σ` with `q` spin states made of a scalar family. -/
noncomputable def spinCopies (q : ℕ) (g : ι → Lp ℂ 2 μ) (p : Fin q × ι) :
    Lp (EuclideanSpace ℂ (Fin q)) 2 μ := spinEmbed p.1 (g p.2)

/-- **Copies for spin.**  If `(g_j)` is a Bessel family in `L²(X; ℂ)`, then the functions
`g_j ⊗ e_σ`, for all `σ` and `j` together, form a Bessel family in `L²(X; ℂ^q)`. -/
theorem IsBessel.spinCopies (q : ℕ) {g : ι → Lp ℂ 2 μ} (hg : IsBessel g) :
    IsBessel (spinCopies q g) :=
  (isBessel_comp_equiv (Equiv.sigmaEquivProd (Fin q) ι)).1 <|
    IsBessel.of_dual (κ := fun _ => ι) (fun _ => hg) (fun σ k => Kinetic.component σ k)
      (fun σ j k => inner_spinEmbed_left σ (g j) k) fun k => by
        rw [tsum_fintype, sum_enorm_component]

/-- The density of `(g_j ⊗ e_σ)` is `q ∑ |g_j|²`. -/
theorem tsum_enorm_sq_spinCopies [Countable ι] (q : ℕ) (g : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ∑' p, ‖spinCopies q g p x‖ₑ ^ 2 = q * ∑' j, ‖g j x‖ₑ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun p : Fin q × ι => coeFn_spinEmbed p.1 (g p.2)] with x h1
  have h3 (p : Fin q × ι) : ‖spinCopies q g p x‖ₑ ^ 2 = ‖g p.2 x‖ₑ ^ 2 := by
    rw [spinCopies, h1, eNorm_smul, mul_pow, ← ofReal_norm_sq (EuclideanSpace.single p.1 (1 : ℂ))]
    simp
  simp_rw [h3]
  rw [tsum_prod' (f := fun p : Fin q × ι => ‖g p.2 x‖ₑ ^ 2), tsum_fintype]
  simp

end Spin

/-! ## Spin and the Dirichlet energy -/

section SpinEnergy

variable {d q : ℕ} {ι : Type*}

/-- A weak gradient of a function with values in `ℂ^q` is a weak gradient of each component. -/
theorem isWeakGradient_component_iff {f : Pos d → EuclideanSpace ℂ (Fin q)}
    {G : Fin d → Pos d → EuclideanSpace ℂ (Fin q)} : IsWeakGradient f G ↔
      ∀ σ, IsWeakGradient (fun x => f x σ) fun j x => G j x σ := by
  have hI {φ : Pos d → ℝ} (h1 : Continuous φ) (h2 : HasCompactSupport φ)
      {u : Pos d → EuclideanSpace ℂ (Fin q)} (hu : MemLp u 2 volume) (σ : Fin q) :
      (∫ x, φ x • u x) σ = ∫ x, φ x • u x σ := by
    rw [eval_integral_piLp fun τ => (integrable_smul_of_memLp h1 h2 hu).eval_piLp τ]
    rfl
  have hD {φ : Pos d → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (j : Fin d) :
      Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) ∧
        HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    ⟨(h1.continuous_fderiv (by simp)).clm_apply continuous_const, h2.fderiv_apply ℝ _⟩
  constructor
  · intro h σ
    refine ⟨h.memLp.eval_piLp σ, fun j => (h.memLp_grad j).eval_piLp σ, fun j φ h1 h2 => ?_⟩
    have h3 := congrArg (fun v => v σ) (h.integral_eq j φ h1 h2)
    simp only [PiLp.neg_apply] at h3
    rwa [hI (hD h1 h2 j).1 (hD h1 h2 j).2 h.memLp, hI h1.continuous h2 (h.memLp_grad j)] at h3
  · intro h
    have hf : MemLp f 2 volume := .of_eval_piLp fun σ => (h σ).memLp
    have hG (j : Fin d) : MemLp (G j) 2 volume := .of_eval_piLp fun σ => (h σ).memLp_grad j
    refine ⟨hf, hG, fun j φ h1 h2 => ?_⟩
    ext σ
    rw [PiLp.neg_apply, hI (hD h1 h2 j).1 (hD h1 h2 j).2 hf, hI h1.continuous h2 (hG j)]
    exact (h σ).integral_eq j φ h1 h2

/-- `∑_σ ∫ |∇f_σ|² = ∫ |∇f|²`, also with the value `∞`. -/
theorem sum_dirichlet_component (f : OneBody d q) :
    ∑ σ, dirichlet (component σ f : Pos d → ℂ) = dirichlet f := by
  simp_rw [dirichlet_congr (coeFn_component _ f)]
  by_cases h : ∀ σ, MemH1 fun x => f x σ
  · choose G hG using h
    have h1 : IsWeakGradient f fun j x => WithLp.toLp 2 fun σ => G σ j x :=
      isWeakGradient_component_iff.2 hG
    rw [dirichlet_eq h1]
    simp_rw [fun σ => dirichlet_eq (hG σ), enorm_sq_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (lintegral_finsetSum' _ fun σ _ => ?_).symm
    exact ((hG σ).memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2
  · obtain ⟨σ, hσ⟩ := not_forall.1 h
    have h1 : ¬ MemH1 (f : Pos d → EuclideanSpace ℂ (Fin q)) := fun ⟨G, hG⟩ =>
      hσ ⟨_, isWeakGradient_component_iff.1 hG σ⟩
    rw [dirichlet_eq_top h1, ENNReal.sum_eq_top]
    exact ⟨σ, Finset.mem_univ σ, dirichlet_eq_top hσ⟩

theorem dirichlet_smul_lp (c : ℂ) (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    dirichlet (c • f : Lp ℂ 2 (volume : Measure (Pos d))) =
      ‖c‖ₑ ^ 2 * dirichlet (f : Pos d → ℂ) := by
  rw [dirichlet_congr (Lp.coeFn_smul c f)]
  exact dirichlet_const_smul _ c

theorem dirichlet_spinEmbed (σ : Fin q) (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    dirichlet (spinEmbed σ f : OneBody d q) = dirichlet (f : Pos d → ℂ) := by
  classical
  rw [← sum_dirichlet_component, Finset.sum_eq_single σ]
  · refine dirichlet_congr ?_
    filter_upwards [coeFn_component σ (spinEmbed σ f), coeFn_spinEmbed σ f] with x h1 h2
    rw [h1, h2]
    simp
  · intro τ _ hτ
    refine (dirichlet_congr (f' := fun _ => 0) ?_).trans dirichlet_zero
    filter_upwards [coeFn_component τ (spinEmbed σ f), coeFn_spinEmbed σ f] with x h1 h2
    rw [h1, h2]
    simp [hτ]
  · exact fun h => absurd (Finset.mem_univ σ) h

/-- The energy of the spin average is the energy divided by `q`. -/
theorem tsum_dirichlet_spinAverage (hq : 1 ≤ q) (g : ι → OneBody d q) :
    ∑' p, dirichlet (spinAverage g p : Pos d → ℂ) = (q : ℝ≥0∞)⁻¹ * ∑' j, dirichlet (g j) := by
  simp_rw [spinAverage, dirichlet_smul_lp, enorm_spinFactor_sq hq, ENNReal.tsum_mul_left]
  rw [tsum_prod' (f := fun p : Fin q × ι => dirichlet (component p.1 (g p.2) : Pos d → ℂ)),
    tsum_comm]
  simp_rw [tsum_fintype, sum_dirichlet_component]

/-- The energy of `(g_j ⊗ e_σ)` is `q` times the energy. -/
theorem tsum_dirichlet_spinCopies (q : ℕ) (g : ι → Lp ℂ 2 (volume : Measure (Pos d))) :
    ∑' p, dirichlet (spinCopies q g p : OneBody d q) = q * ∑' j, dirichlet (g j : Pos d → ℂ) := by
  simp_rw [spinCopies, dirichlet_spinEmbed]
  rw [tsum_prod' (f := fun p : Fin q × ι => dirichlet (g p.2 : Pos d → ℂ)), tsum_fintype]
  simp

end SpinEnergy

/-! ## The headlines for scalar families -/

section Reduction

variable {d q : ℕ}

/-- `Admissible.exists_bessel` with the predicate `IsBessel`. -/
theorem Admissible.exists_isBessel {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ}
    (h : Admissible γ ρ) (hρ : IsH1Density ρ) :
    ∃ (w : Set (OneBody d q)) (g : w → OneBody d q), Countable w ∧ IsBessel g ∧
      (∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) ∧ kinetic γ = ∑' j, dirichlet (g j) := by
  obtain ⟨w, g, h1, h2, h3, h4⟩ := h.exists_bessel hρ
  exact ⟨w, g, h1, h2, h3, h4⟩

/-- **From an operator to a scalar family.**  For an admissible `γ` with density `ρ` there is a
countable Bessel family in `L²(ℝ^d; ℂ)` with density `ρ/q` and energy `Tr (-Δ) γ / q`. -/
theorem Admissible.exists_scalar_bessel (hq : 1 ≤ q) {γ : OneBody d q →L[ℂ] OneBody d q}
    {ρ : Pos d → ℝ} (h : Admissible γ ρ) (hρ : IsH1Density ρ) :
    ∃ g : ℕ → Lp ℂ 2 (volume : Measure (Pos d)), IsBessel g ∧
      (∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal ((q : ℝ)⁻¹ * ρ x)) ∧
      ∑' j, dirichlet (g j : Pos d → ℂ) = (q : ℝ≥0∞)⁻¹ * kinetic γ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨w, ψ, hw, h1, h2, h3⟩ := h.exists_isBessel hρ
  obtain ⟨e, he⟩ := exists_injective_nat (Fin q × w)
  refine ⟨Function.extend e (spinAverage ψ) 0, (h1.spinAverage hq).extend he, ?_, ?_⟩
  · filter_upwards [tsum_enorm_sq_spinAverage hq ψ, h2] with x h4 h5
    rw [tsum_comp_extend he (spinAverage ψ) (fun f => ‖f x‖ₑ ^ 2) (by simp), h4, h5,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_natCast]
  · rw [tsum_comp_extend he (spinAverage ψ) (fun f => dirichlet (f : Pos d → ℂ)) ?_,
      tsum_dirichlet_spinAverage hq, h3]
    exact (dirichlet_congr (Lp.coeFn_zero ℂ 2 volume)).trans dirichlet_zero

/-- **From a scalar family to an operator.**  A countable Bessel family in `L²(ℝ^d; ℂ)` with density
`ρ/q` gives an admissible `γ` with density `ρ` and `Tr (-Δ) γ = q ∑ ∫ |∇g_j|²`. -/
theorem exists_admissible_of_scalar_bessel {ι : Type*} [Countable ι] (hq : 1 ≤ q)
    {g : ι → Lp ℂ 2 (volume : Measure (Pos d))} (hg : IsBessel g) {ρ : Pos d → ℝ}
    (hρ : IsH1Density ρ) (h : ∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal ((q : ℝ)⁻¹ * ρ x)) :
    ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧
      kinetic γ = q * ∑' j, dirichlet (g j : Pos d → ℂ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← tsum_dirichlet_spinCopies]
  refine exists_admissible_of_bessel (hg.spinCopies q) hρ ?_
  filter_upwards [tsum_enorm_sq_spinCopies q g, h] with x h1 h2
  rw [h1, h2, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul hq0.le,
    mul_inv_cancel_left₀ hq0.ne']

/-- The lower bound for scalar Bessel families of finite energy:
`c_TF ∫ ρ^{1+2/d} ≤ ∑ ∫ |∇g_j|² + C ∫ |∇√ρ|²` if `∑ |g_j|² = ρ`. -/
def ScalarLowerBound (d : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ ρ : Pos d → ℝ, IsH1Density ρ →
    ∀ g : ℕ → Lp ℂ 2 (volume : Measure (Pos d)), IsBessel g →
      (∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) →
        ∑' j, dirichlet (g j : Pos d → ℂ) ≠ ⊤ →
          bulk 1 ρ ≤ ∑' j, dirichlet (g j : Pos d → ℂ) + C * gradCost ρ

/-- The upper bound for scalar Bessel families: every density `ρ` has a countable Bessel family with
`∑ |g_j|² = ρ` and `∑ ∫ |∇g_j|² ≤ c_TF ∫ ρ^{1+2/d} + C ∫ |∇√ρ|²`. -/
def ScalarUpperBound (d : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ ρ : Pos d → ℝ, IsH1Density ρ →
    ∃ (ι : Type) (_ : Countable ι) (g : ι → Lp ℂ 2 (volume : Measure (Pos d))), IsBessel g ∧
      (∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) ∧
        ∑' j, dirichlet (g j : Pos d → ℂ) ≤ bulk 1 ρ + C * gradCost ρ

theorem bulk_one (ρ : Pos d → ℝ) :
    bulk 1 ρ = ENNReal.ofReal (tfConst d) * ∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ) := by
  simp [bulk]

/-- `ρ = q (ρ/q)`: the semiclassical and the gradient term. -/
theorem bulk_eq_mul_bulk_one (hq : 1 ≤ q) (ρ : Pos d → ℝ) :
    bulk q ρ = q * bulk 1 (fun x => (q : ℝ)⁻¹ * ρ x) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [← bulk_copies hq]
  simp_rw [mul_inv_cancel_left₀ hq0]

theorem gradCost_eq_mul_gradCost (hq : 1 ≤ q) (ρ : Pos d → ℝ) :
    gradCost ρ = q * gradCost (fun x => (q : ℝ)⁻¹ * ρ x) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h := gradCost_const_mul (Nat.cast_nonneg' q : (0 : ℝ) ≤ q) fun x => (q : ℝ)⁻¹ * ρ x
  simp_rw [mul_inv_cancel_left₀ hq0, ENNReal.ofReal_natCast] at h
  exact h

theorem IsH1Density.const_mul {ρ : Pos d → ℝ} (h : IsH1Density ρ) {c : ℝ} (hc : 0 ≤ c) :
    IsH1Density fun x => c * ρ x := by
  refine ⟨h.nonneg.mono fun x hx => mul_nonneg hc hx, ?_⟩
  have h1 : gradCost (fun x => c * ρ x) < ⊤ := by
    rw [gradCost_const_mul hc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.gradCost_lt_top
  exact dirichlet_lt_top_iff.1 h1

/-- **The lower bound follows from the lower bound for scalar Bessel families**, with the same
constant for every number `q` of spin states. -/
theorem LowerBound.of_scalar (H : ScalarLowerBound d) : LowerBound d := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ hρ γ hγ => ?_⟩
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by simpa using (by omega : q ≠ 0)
  have hcan (a : ℝ≥0∞) : (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * a) = a := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top q), one_mul]
  rcases eq_or_ne (kinetic γ) ⊤ with htop | htop
  · rw [htop, top_add]
    exact le_top
  obtain ⟨g, h1, h2, h3⟩ := hγ.exists_scalar_bessel hq hρ
  have h4 := hC _ (hρ.const_mul (c := (q : ℝ)⁻¹) (by positivity)) g h1 h2
    (h3 ▸ ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hq0) htop)
  rw [bulk_eq_mul_bulk_one hq, gradCost_eq_mul_gradCost hq, ← hcan (kinetic γ), ← h3,
    mul_left_comm, ← mul_add]
  gcongr

/-- **The upper bound follows from the upper bound for scalar Bessel families**, with the same
constant for every number `q` of spin states. -/
theorem UpperBound.of_scalar (H : ScalarUpperBound d) : UpperBound d := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ hρ => ?_⟩
  obtain ⟨ι, _, g, h1, h2, h3⟩ := hC _ (hρ.const_mul (c := (q : ℝ)⁻¹) (by positivity))
  obtain ⟨γ, h4, h5⟩ := exists_admissible_of_scalar_bessel hq h1 hρ h2
  refine ⟨γ, h4, ?_⟩
  rw [h5, bulk_eq_mul_bulk_one hq, gradCost_eq_mul_gradCost hq, mul_left_comm, ← mul_add]
  gcongr

/-- The two forms of the lower bound are equivalent. -/
theorem lowerBound_iff_scalar : LowerBound d ↔ ScalarLowerBound d := by
  refine ⟨fun ⟨C, hC⟩ => ⟨C, fun ρ hρ g hg h _ => ?_⟩, LowerBound.of_scalar⟩
  obtain ⟨γ, h1, h2⟩ := exists_admissible_of_scalar_bessel (q := 1) le_rfl hg hρ (by simpa using h)
  have h3 := hC 1 le_rfl ρ hρ γ h1
  rwa [h2, Nat.cast_one, one_mul] at h3

/-- The two forms of the upper bound are equivalent. -/
theorem upperBound_iff_scalar : UpperBound d ↔ ScalarUpperBound d := by
  refine ⟨fun ⟨C, hC⟩ => ⟨C, fun ρ hρ => ?_⟩, UpperBound.of_scalar⟩
  obtain ⟨γ, h1, h2⟩ := hC 1 le_rfl ρ hρ
  obtain ⟨g, h3, h4, h5⟩ := h1.exists_scalar_bessel le_rfl hρ
  refine ⟨ℕ, inferInstance, g, h3, by simpa using h4, ?_⟩
  rwa [h5, Nat.cast_one, inv_one, one_mul]

/-- **The lower bound from a statement about Borel functions `r = √ρ`.**  It suffices to treat
Bessel families with `∑ |g_j|² = r²` for Borel measurable `r ≥ 0` in `L²`, with both energies
finite. -/
theorem LowerBound.of_scalar_sqrt (H : ∃ C : ℝ≥0, ∀ r : Pos d → ℝ, Measurable r → (∀ x, 0 ≤ r x) →
    MemLp r 2 volume → dirichlet r ≠ ⊤ →
      ∀ g : ℕ → Lp ℂ 2 (volume : Measure (Pos d)), IsBessel g →
        (∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (r x ^ 2)) →
          ∑' j, dirichlet (g j : Pos d → ℂ) ≠ ⊤ →
            ENNReal.ofReal (tfConst d) * ∫⁻ x, ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ) ≤
              ∑' j, dirichlet (g j : Pos d → ℂ) + C * dirichlet r) : LowerBound d := by
  obtain ⟨C, hC⟩ := H
  refine .of_scalar ⟨C, fun ρ hρ g hg h hfin => ?_⟩
  obtain ⟨G, hG⟩ := hρ.sqrt_memH1
  have hm := hG.memLp.aestronglyMeasurable.aemeasurable
  let r : Pos d → ℝ := fun x => max (hm.mk _ x) 0
  have hr : (fun x => √(ρ x)) =ᵐ[volume] r := by
    filter_upwards [hm.ae_eq_mk] with x hx
    change _ = max _ 0
    rw [← hx, max_eq_left (Real.sqrt_nonneg _)]
  have hr2 : ρ =ᵐ[volume] fun x => r x ^ 2 := by
    filter_upwards [hr, hρ.nonneg] with x h1 h2
    rw [← h1, Real.sq_sqrt h2]
  have h1 : gradCost ρ = dirichlet r := dirichlet_congr hr
  rw [bulk_congr hr2, bulk_one, h1]
  refine hC r (hm.measurable_mk.max measurable_const) (fun x => le_max_right _ _)
    (hG.memLp.ae_eq hr) (h1 ▸ hρ.gradCost_lt_top.ne) g hg ?_ hfin
  filter_upwards [h, hr2] with x h2 h3
  rw [h2, h3]

end Reduction

end Kinetic
