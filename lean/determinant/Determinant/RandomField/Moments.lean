/-
Moments of a standard Gaussian vector `g` in `ℝᴺ`, and of the clipped vector `clip (g / √N)`.
-/
module

public import Determinant.Gaussian.Concentration
public import Determinant.Gaussian.Quadratic
public import Determinant.RandomField.Clip
public import Determinant.RandomField.L2
public import Determinant.RandomField.Union

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.Second

variable {N : ℕ}

/-- The Hilbert-Schmidt norm of the linear form `a · x`. -/
theorem sum_norm_innerSL_sq (a : Vec N) :
    ∑ i, ‖innerSL ℝ a (EuclideanSpace.basisFun (Fin N) ℝ i)‖ ^ 2 = ‖a‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_single_right]

/-- `E (a · g)² = |a|²`. -/
theorem lintegral_inner_sq (a : Vec N) :
    ∫⁻ g, ENNReal.ofReal (⟪a, g⟫_ℝ ^ 2) ∂stdGaussian (Vec N) = ENNReal.ofReal (‖a‖ ^ 2) := by
  have := integral_norm_sq_eq (innerSL ℝ a) (EuclideanSpace.basisFun (Fin N) ℝ)
  rw [sum_norm_innerSL_sq] at this
  simpa using this

/-- `E (a · g)⁴ ≤ C |a|⁴`. -/
theorem lintegral_inner_pow_four : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : Vec N),
    ∫⁻ g, ENNReal.ofReal (⟪a, g⟫_ℝ ^ 4) ∂stdGaussian (Vec N) ≤ ENNReal.ofReal (C * ‖a‖ ^ 4) := by
  obtain ⟨C, hC⟩ := lintegral_norm_pow_le 2
  refine ⟨|C|, abs_nonneg _, fun N a => ?_⟩
  have := hC (Vec N) ℝ (innerSL ℝ a) (Fin N) (EuclideanSpace.basisFun (Fin N) ℝ)
  rw [sum_norm_innerSL_sq] at this
  have h4 : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  simp only [innerSL_apply_apply, Real.norm_eq_abs, Nat.reduceMul, h4] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

/-- `E |g|² = N`. -/
theorem lintegral_norm_sq :
    ∫⁻ g, ENNReal.ofReal (‖g‖ ^ 2) ∂stdGaussian (Vec N) = ENNReal.ofReal N := by
  have := integral_norm_sq_eq (ContinuousLinearMap.id ℝ (Vec N))
    (EuclideanSpace.basisFun (Fin N) ℝ)
  simpa using this

/-- `E |g|⁴ ≤ C N²`. -/
theorem lintegral_norm_pow_four : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    ∫⁻ g, ENNReal.ofReal (‖g‖ ^ 4) ∂stdGaussian (Vec N) ≤ ENNReal.ofReal (C * (N : ℝ) ^ 2) := by
  obtain ⟨C, hC⟩ := lintegral_norm_pow_le 2
  refine ⟨|C|, abs_nonneg _, fun N => ?_⟩
  have := hC (Vec N) (Vec N) (ContinuousLinearMap.id ℝ (Vec N)) (Fin N)
    (EuclideanSpace.basisFun (Fin N) ℝ)
  simp only [ContinuousLinearMap.id_apply, Nat.reduceMul, OrthonormalBasis.norm_eq_one, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  exact this.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))

/-- `E |a · g| / √N ≤ N^(-1/2)` for `|a| ≤ 1`, also after clipping. -/
theorem lintegral_lin_clip (hN : 0 < N) {h : Vec N} (hh : ‖h‖ ≤ 1) :
    ∫⁻ g, ENNReal.ofReal |⟪clip ((√(N : ℝ))⁻¹ • g), h⟫_ℝ| ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal (√(N : ℝ))⁻¹ := by
  have hr : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  set r := √(N : ℝ) with hrdef
  have h1 : ∀ g : Vec N, ENNReal.ofReal |⟪clip (r⁻¹ • g), h⟫_ℝ| ≤
      ENNReal.ofReal (r⁻¹ / 2) * ENNReal.ofReal (⟪h, g⟫_ℝ ^ 2) + ENNReal.ofReal (r⁻¹ / 2) := by
    intro g
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((abs_inner_clip_le _ _).trans ?_)
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 hr), real_inner_comm]
    have : |⟪h, g⟫_ℝ| ≤ (⟪h, g⟫_ℝ ^ 2 + 1) / 2 := by
      nlinarith [sq_nonneg (|⟪h, g⟫_ℝ| - 1), sq_abs ⟪h, g⟫_ℝ]
    calc r⁻¹ * |⟪h, g⟫_ℝ| ≤ r⁻¹ * ((⟪h, g⟫_ℝ ^ 2 + 1) / 2) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
    lintegral_inner_sq, lintegral_const, measure_univ, mul_one,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ‖h‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hh
  have h3 : r⁻¹ / 2 * ‖h‖ ^ 2 ≤ r⁻¹ / 2 * 1 := by gcongr
  linarith

/-- The second moments of `clip (c g)` in the directions of an orthonormal basis are equal. -/
theorem integral_clip_sq_eq (c : ℝ) (b : OrthonormalBasis (Fin N) ℝ (Vec N)) (i j : Fin N) :
    ∫ g, ⟪b i, clip (c • g)⟫_ℝ ^ 2 ∂stdGaussian (Vec N) =
      ∫ g, ⟪b j, clip (c • g)⟫_ℝ ^ 2 ∂stdGaussian (Vec N) := by
  set U := b.equiv b (Equiv.swap i j) with hU
  have h1 : U (b j) = b i := by rw [hU, OrthonormalBasis.equiv_apply_basis, Equiv.swap_apply_right]
  have hm : Measurable fun g : Vec N => ⟪b i, clip (c • g)⟫_ℝ ^ 2 := by
    have := continuous_clip (E := Vec N)
    exact Continuous.measurable (by fun_prop)
  calc ∫ g, ⟪b i, clip (c • g)⟫_ℝ ^ 2 ∂stdGaussian (Vec N)
      = ∫ g, ⟪b i, clip (c • g)⟫_ℝ ^ 2 ∂(stdGaussian (Vec N)).map U := by rw [stdGaussian_map]
    _ = ∫ g, ⟪b i, clip (c • U g)⟫_ℝ ^ 2 ∂stdGaussian (Vec N) :=
        integral_map U.continuous.measurable.aemeasurable hm.aestronglyMeasurable
    _ = _ := by
        congr 1; ext g
        rw [← map_smul, clip_isometry, ← h1, LinearIsometryEquiv.inner_map_map]

/-- A quadratic form with a traceless symmetric matrix has mean zero, also after clipping. -/
theorem integral_quad_clip_eq_zero (c : ℝ) (H : Vec N →L[ℝ] Vec N)
    (hs : ∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ)
    (ht : LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0) :
    ∫ g, ⟪clip (c • g), H (clip (c • g))⟫_ℝ ∂stdGaussian (Vec N) = 0 := by
  have hsym : (H : Vec N →ₗ[ℝ] Vec N).IsSymmetric := hs
  have hn : Module.finrank ℝ (Vec N) = N := by simp
  set b := hsym.eigenvectorBasis hn with hb
  set lam := hsym.eigenvalues hn with hlam
  have h1 : ∀ x : Vec N, ⟪x, H x⟫_ℝ = ∑ i, lam i * ⟪b i, x⟫_ℝ ^ 2 := fun x => by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : H (b i) = lam i • b i := hsym.apply_eigenvectorBasis hn i
    rw [← hs, h2, real_inner_smul_left, real_inner_comm]
    ring
  have h3 : ∀ i, Integrable (fun g : Vec N => lam i * ⟪b i, clip (c • g)⟫_ℝ ^ 2)
      (stdGaussian (Vec N)) := fun i => by
    refine Integrable.const_mul ?_ _
    have := continuous_clip (E := Vec N)
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun g => ?_)
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
    rw [b.norm_eq_one, one_mul]
    exact norm_clip_le_one _
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => h3 i]
  simp_rw [integral_const_mul]
  have h5 : ∑ i, lam i = 0 := by
    have := hsym.trace_eq_sum_eigenvalues hn
    rw [ht] at this
    exact_mod_cast this.symm
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Finset.sum_congr rfl fun i _ => by rw [integral_clip_sq_eq c b i ⟨0, hN⟩],
      ← Finset.sum_mul, h5, zero_mul]

/-- `E |X · H X| ≤ (160 / N)^(1/2)` for `X = clip (g / √N)`, `H` symmetric and traceless. -/
theorem lintegral_quad_clip (hN : 0 < N) (H : Vec N →L[ℝ] Vec N)
    (hs : ∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ)
    (ht : LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0) (hH : ‖H‖ ≤ 1) :
    ∫⁻ g, ENNReal.ofReal |⟪clip ((√(N : ℝ))⁻¹ • g), H (clip ((√(N : ℝ))⁻¹ • g))⟫_ℝ|
      ∂stdGaussian (Vec N) ≤ ENNReal.ofReal √(160 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  set F : Vec N → ℝ := fun g => ⟪clip ((√(N : ℝ))⁻¹ • g), H (clip ((√(N : ℝ))⁻¹ • g))⟫_ℝ with hF
  have hl : 0 ≤ 4 * (√(N : ℝ))⁻¹ := by positivity
  have hlip := lipschitzWith_of_abs_sub_le (f := F) hl fun z z' => by
    refine (abs_quad_clip_sub_le H hH _ _).trans (le_of_eq ?_)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, mul_assoc]
  have hmem := integrable_sq_of_lipschitz hlip
  have hvar := stdGaussian_variance_le hlip
  rw [show ∫ y, F y ∂stdGaussian (Vec N) = 0 from integral_quad_clip_eq_zero _ H hs ht,
    Real.coe_toNNReal _ hl] at hvar
  simp only [sub_zero] at hvar
  rw [← ofReal_integral_eq_lintegral_ofReal (hmem.integrable (by norm_num)).abs
    (.of_forall fun _ => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((integral_abs_le hmem).trans ?_)
  rw [probReal_univ, Real.sqrt_one, one_mul]
  refine Real.sqrt_le_sqrt (hvar.trans (le_of_eq ?_))
  rw [mul_pow, inv_pow, Real.sq_sqrt hN'.le]
  ring

end Determinant.Second
