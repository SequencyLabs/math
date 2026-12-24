/-
Gaussian matrices acting on vectors.
-/
module

public import Determinant.Gaussian.Quadratic
public import Determinant.RandomField.L2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Matrices as vectors

`Mat N J` is the Euclidean space of `N × J` matrices, `mat Z y` the matrix-vector product.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.Second

/-- `N × J` matrices with the Hilbert-Schmidt norm. -/
abbrev Mat (N J : ℕ) := EuclideanSpace ℝ (Fin N × Fin J)

/-- The matrix-vector product, as a bilinear map. -/
def matLin (N J : ℕ) : Mat N J →ₗ[ℝ] Vec J →ₗ[ℝ] Vec N :=
  LinearMap.mk₂ ℝ (fun Z y => WithLp.toLp 2 fun i => ∑ j, Z (i, j) * y j)
    (fun Z Z' y => by ext i; simp [add_mul, Finset.sum_add_distrib])
    (fun c Z y => by ext i; simp [Finset.mul_sum, mul_assoc])
    (fun Z y y' => by ext i; simp [mul_add, Finset.sum_add_distrib])
    (fun c Z y => by ext i; simp [Finset.mul_sum, mul_left_comm])

/-- The matrix-vector product, as a continuous bilinear map. -/
def mat {N J : ℕ} : Mat N J →L[ℝ] Vec J →L[ℝ] Vec N :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Vec J) (F' := Vec N)).toLinearMap ∘ₗ
      matLin N J)

variable {N J : ℕ}

/-- The entries of `Z y`. -/
theorem mat_apply (Z : Mat N J) (y : Vec J) (i : Fin N) :
    mat Z y i = ∑ j, Z (i, j) * y j := by
  simp [mat, matLin]

/-- The matrix `a yᵀ`. -/
def tensor (a : Vec N) (y : Vec J) : Mat N J := WithLp.toLp 2 fun p => a p.1 * y p.2

/-- `|a yᵀ| = |a| |y|` for the Hilbert-Schmidt norm. -/
theorem norm_tensor (a : Vec N) (y : Vec J) : ‖tensor a y‖ = ‖a‖ * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [tensor, mul_pow]

/-- `a · Z y` is the inner product of `a yᵀ` and `Z`. -/
theorem inner_mat (a : Vec N) (Z : Mat N J) (y : Vec J) :
    ⟪a, mat Z y⟫_ℝ = ⟪tensor a y, Z⟫_ℝ := by
  simp only [PiLp.inner_apply, mat_apply, Fintype.sum_prod_type, tensor, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The image of a Gaussian matrix under the evaluation at a unit vector is a standard Gaussian
vector. -/
theorem map_mat {y : Vec J} (hy : ‖y‖ = 1) :
    (stdGaussian (Mat N J)).map (fun Z => mat Z y) = stdGaussian (Vec N) := by
  refine stdGaussian_map_coisometry ((mat (N := N) (J := J)).flip y) fun a => ?_
  have : ContinuousLinearMap.adjoint ((mat (N := N) (J := J)).flip y) a = tensor a y := by
    refine ext_inner_right ℝ fun Z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_mat]
    rfl
  rw [this, norm_tensor, hy, mul_one]

/-- Integrals of functions of `Z y`, for a unit vector `y`. -/
theorem lintegral_mat {y : Vec J} (hy : ‖y‖ = 1) {φ : Vec N → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ Z, φ (mat Z y) ∂stdGaussian (Mat N J) = ∫⁻ g, φ g ∂stdGaussian (Vec N) := by
  rw [← map_mat (N := N) hy, lintegral_map hφ]
  exact ((mat (N := N) (J := J)).flip y).continuous.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {w : Ω → Vec J} {η : ℝ}

/-- Bounded measurable functions are square integrable. -/
theorem memLp_of_bdd {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : Ω → F} (hf : Measurable f) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (.of_forall h)

/-- Bounded measurable functions are integrable. -/
theorem integrable_of_bdd {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall h)

/-- `D w` is measurable. -/
theorem measurable_mat (hw : Measurable w) (D : Mat N J) : Measurable fun x => mat D (w x) :=
  (mat D).continuous.measurable.comp hw

omit [MeasurableSpace Ω] in
/-- `D w` is bounded. -/
theorem norm_mat_le (hw1 : ∀ x, ‖w x‖ = 1) (D : Mat N J) (x : Ω) :
    ‖mat D (w x)‖ ≤ ‖mat D‖ := by
  simpa [hw1 x] using (mat D).le_opNorm (w x)

/-- `∫ |D w|² ≤ η |D|²` if the Gram matrix of `w` is at most `η`. -/
theorem integral_norm_mat_sq_le (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1)
    (hη : ∀ b : Vec J, ∫ x, ⟪b, w x⟫_ℝ ^ 2 ∂μ ≤ η * ‖b‖ ^ 2) (D : Mat N J) :
    ∫ x, ‖mat D (w x)‖ ^ 2 ∂μ ≤ η * ‖D‖ ^ 2 := by
  have h1 : ∀ x, ‖mat D (w x)‖ ^ 2 =
      ∑ i, ⟪(WithLp.toLp 2 fun j => D (i, j) : Vec J), w x⟫_ℝ ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mat_apply]
    simp [PiLp.inner_apply, mul_comm]
  have h2 : ∀ b : Vec J, Integrable (fun x => ⟪b, w x⟫_ℝ ^ 2) μ := fun b => by
    refine MemLp.integrable_sq (memLp_of_bdd (by fun_prop) ‖b‖ fun x => ?_)
    simpa [hw1 x] using norm_inner_le_norm (𝕜 := ℝ) b (w x)
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => h2 _]
  refine (Finset.sum_le_sum fun i _ => hη _).trans ?_
  rw [← Finset.mul_sum]
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

/-- `|D w|` has `L²` norm at most `√η |D|`. -/
theorem l2_norm_mat_le (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1) (hη0 : 0 ≤ η)
    (hη : ∀ b : Vec J, ∫ x, ⟪b, w x⟫_ℝ ^ 2 ∂μ ≤ η * ‖b‖ ^ 2) (D : Mat N J) :
    l2 μ (fun x => ‖mat D (w x)‖) ≤ √η * ‖D‖ := by
  refine l2_le (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hη0]
  exact integral_norm_mat_sq_le hw hw1 hη D

end Determinant.Second
