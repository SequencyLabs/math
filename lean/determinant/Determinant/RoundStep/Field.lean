/-
The field form of the rounding lemma: orthonormal components, and the energy as a trace.
-/
module

public import Determinant.Grad.Energy
public import Determinant.Round
public import Determinant.Slack.Energy
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The field form

For a state `W` with positive occupation numbers `lam i` the field `unc lam W` has the components
`lam_i^(-1/2) W_i`, which are orthonormal.  For a matrix `R` the field `mulF R V` is `x ↦ R (V x)`.
The energy of `mulF R V` is `Tr (L Rᵀ R)` for one positive semidefinite matrix `L = gradMat G`,
where `G` is the gradient of `V`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix
open Kinetic.Textbook

namespace Determinant.RoundStep

variable {d n m : ℕ}

/-! ## Matrices and fields -/

/-- The field `x ↦ R (V x)`. -/
def mulF (R : Matrix (Fin m) (Fin n) ℝ) (V : Rd d → Vec n) (x : Rd d) : Vec m :=
  WithLp.toLp 2 (R *ᵥ (V x).ofLp)

/-- The continuous linear map of a matrix. -/
def matL (R : Matrix (Fin m) (Fin n) ℝ) : Vec n →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (R *ᵥ v.ofLp)
      map_add' := fun v w => by simp [Matrix.mulVec_add]
      map_smul' := fun c v => by simp [Matrix.mulVec_smul] }

/-- `mulF R V` is the composition of `V` with a continuous linear map. -/
theorem mulF_eq (R : Matrix (Fin m) (Fin n) ℝ) (V : Rd d → Vec n) (x : Rd d) :
    mulF R V x = matL R (V x) := rfl

/-- The components of `mulF R V`. -/
theorem mulF_apply (R : Matrix (Fin m) (Fin n) ℝ) (V : Rd d → Vec n) (x : Rd d) (a : Fin m) :
    mulF R V x a = ∑ i, R a i * V x i := rfl

/-- `mulF R V` is measurable if `V` is. -/
theorem measurable_mulF (R : Matrix (Fin m) (Fin n) ℝ) {V : Rd d → Vec n} (hV : Measurable V) :
    Measurable (mulF R V) := (matL R).continuous.measurable.comp hV

/-- `mulF R V` is in `L²` if `V` is. -/
theorem memLp_mulF (R : Matrix (Fin m) (Fin n) ℝ) {V : Rd d → Vec n} (hV : MemLp V 2 volume) :
    MemLp (mulF R V) 2 volume := (matL R).comp_memLp' hV

/-- The Gram matrix of `R V` is `R Rᵀ` if the components of `V` are orthonormal. -/
theorem gram_mulF {R : Matrix (Fin m) (Fin n) ℝ} (hR : R * Rᵀ = 1) {V : Rd d → Vec n}
    (hV : MemLp V 2 volume) (hg : ∀ i j, ∫ x, V x i * V x j = if i = j then 1 else 0)
    (a b : Vec m) : ∫ x, ⟪a, mulF R V x⟫_ℝ * ⟪b, mulF R V x⟫_ℝ = ⟪a, b⟫_ℝ := by
  have hin (a : Vec m) (x : Rd d) :
      ⟪a, mulF R V x⟫_ℝ = ∑ i, (a.ofLp ᵥ* R) i * V x i := by
    have h1 : ⟪a, mulF R V x⟫_ℝ = a.ofLp ⬝ᵥ (R *ᵥ (V x).ofLp) := by
      simp [PiLp.inner_apply, mulF, dotProduct, mul_comm]
    rw [h1, Matrix.dotProduct_mulVec]
    rfl
  have h1 (i j : Fin n) : Integrable fun x => V x i * V x j :=
    (memLp_component hV i).integrable_mul (memLp_component hV j)
  have h2 (x : Rd d) : ⟪a, mulF R V x⟫_ℝ * ⟪b, mulF R V x⟫_ℝ =
      ∑ i, ∑ j, (a.ofLp ᵥ* R) i * (b.ofLp ᵥ* R) j * (V x i * V x j) := by
    rw [hin, hin, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h1 i j).const_mul _]
  have h3 (i : Fin n) : ∫ x, ∑ j, (a.ofLp ᵥ* R) i * (b.ofLp ᵥ* R) j * (V x i * V x j) =
      (a.ofLp ᵥ* R) i * (b.ofLp ᵥ* R) i := by
    rw [integral_finsetSum _ fun j _ => (h1 i j).const_mul _]
    simp_rw [integral_const_mul, hg, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  simp_rw [h3]
  have h4 : ∑ i, (a.ofLp ᵥ* R) i * (b.ofLp ᵥ* R) i = (a.ofLp ᵥ* R) ⬝ᵥ (Rᵀ *ᵥ b.ofLp) := by
    rw [Matrix.mulVec_transpose]
    rfl
  rw [h4, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-! ## The energy as a trace -/

/-- The matrix `∑_k ∫ ∂_k V_i ∂_k V_j` for `G k = ∂_k V`. -/
def gradMat (G : Fin d → Rd d → Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k, ∫ x, G k x i * G k x j

/-- `|R g|² = ∑_{i,j} (Rᵀ R)_{ji} g_i g_j`. -/
theorem norm_matL_sq (R : Matrix (Fin m) (Fin n) ℝ) (g : Vec n) :
    ‖matL R g‖ ^ 2 = ∑ i, ∑ j, g i * g j * (Rᵀ * R) j i := by
  have h1 : ‖matL R g‖ ^ 2 = ∑ a, (∑ i, R a i * g i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
  rw [h1]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

/-- **The energy of `R V` is `Tr (L Rᵀ R)`.** -/
theorem toReal_energy_mulF {V : Rd d → Vec n} {G : Fin d → Rd d → Vec n} (h : HasGrad V G)
    (R : Matrix (Fin m) (Fin n) ℝ) :
    (energy (mulF R V)).toReal = (gradMat G * (Rᵀ * R)).trace := by
  have h1 : HasGrad (mulF R V) fun k x => matL R (G k x) := h.clm_apply (matL R)
  have h2 (k : Fin d) (i j : Fin n) : Integrable fun x => G k x i * G k x j :=
    (memLp_component (h.grad_memLp k) i).integrable_mul (memLp_component (h.grad_memLp k) j)
  rw [h1.toReal_energy]
  simp_rw [norm_matL_sq]
  have h3 (k : Fin d) : ∫ x, ∑ i, ∑ j, G k x i * G k x j * (Rᵀ * R) j i =
      ∑ i, ∑ j, (∫ x, G k x i * G k x j) * (Rᵀ * R) j i := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h2 k i j).mul_const _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (h2 k i j).mul_const _]
    simp_rw [integral_mul_const]
  simp_rw [h3]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gradMat, Matrix.of_apply, Finset.sum_mul]

/-- The matrix `L` is positive semidefinite. -/
theorem posSemidef_gradMat {V : Rd d → Vec n} {G : Fin d → Rd d → Vec n} (h : HasGrad V G) :
    (gradMat G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [gradMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun k _ => integral_congr_ae (.of_forall fun x => mul_comm _ _)
  · have h1 := toReal_energy_mulF h (Matrix.of fun (_ : Fin 1) i => v i)
    have h2 : (gradMat G * ((Matrix.of fun (_ : Fin 1) i => v i)ᵀ *
        Matrix.of fun (_ : Fin 1) i => v i)).trace = star v ⬝ᵥ gradMat G *ᵥ v := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, dotProduct, Matrix.mulVec,
        star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← h2, ← h1]
    exact ENNReal.toReal_nonneg

/-- Rescaled components are a multiple by a diagonal matrix. -/
theorem scale_eq_mulF (a : Fin n → ℝ) (V : Rd d → Vec n) :
    scale a V = mulF (Matrix.diagonal a) V := by
  funext x
  ext i
  rw [scale_apply, mulF_apply]
  simp [Matrix.diagonal_apply]

/-- The energy of rescaled components as a trace. -/
theorem toReal_energy_scale_eq_trace {V : Rd d → Vec n} {G : Fin d → Rd d → Vec n}
    (h : HasGrad V G) (a : Fin n → ℝ) :
    (energy (scale a V)).toReal = (gradMat G * Matrix.diagonal fun i => a i ^ 2).trace := by
  rw [scale_eq_mulF, toReal_energy_mulF h, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  simp_rw [sq]

/-! ## Orthonormal components -/

section Unc

variable {ρ : Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- The field with the components `lam_i^(-1/2) W_i`. -/
def unc (lam : Fin n → ℝ) (W : Rd d → Vec n) : Rd d → Vec n := scale (fun i => (√(lam i))⁻¹) W

/-- The components of `unc lam W`. -/
theorem unc_apply (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) (i : Fin n) :
    unc lam W x i = (√(lam i))⁻¹ * W x i := rfl

/-- `unc lam W` is measurable if `W` is. -/
theorem measurable_unc (hW : Measurable W) : Measurable (unc lam W) := measurable_scale _ hW

/-- `unc lam W` is in `L²` if `W` is. -/
theorem memLp_unc (hW : MemLp W 2 volume) : MemLp (unc lam W) 2 volume := by
  rw [unc, scale_eq_mulF]
  exact memLp_mulF _ hW

/-- The components of `unc lam W` are orthonormal. -/
theorem gram_unc (hg : ∀ i j, ∫ x, W x i * W x j = if i = j then lam i else 0)
    (hpos : ∀ i, 0 < lam i) (i j : Fin n) :
    ∫ x, unc lam W x i * unc lam W x j = if i = j then 1 else 0 := by
  have h1 : (fun x => unc lam W x i * unc lam W x j) =
      fun x => (√(lam i))⁻¹ * (√(lam j))⁻¹ * (W x i * W x j) := by
    funext x
    rw [unc_apply, unc_apply]
    ring
  rw [h1, integral_const_mul, hg]
  split_ifs with hij
  · rw [← hij, ← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  · rw [mul_zero]

/-- The state in terms of the orthonormal components. -/
theorem scale_unc (hpos : ∀ i, 0 < lam i) : scale (fun i => √(lam i)) (unc lam W) = W := by
  funext x
  ext i
  rw [scale_apply, unc_apply, mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hpos i)).ne']

/-- The slack field in terms of the orthonormal components. -/
theorem scale_unc_slack (hpos : ∀ i, 0 < lam i) :
    scale (fun i => √(lam i * (1 - lam i))) (unc lam W) = slack lam W := by
  funext x
  ext i
  have h2 : √(lam i) ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
  rw [scale_apply, unc_apply, slack_apply, Real.sqrt_mul (hpos i).le]
  field_simp

/-- `|unc lam W|² ≤ (∑ lam_i⁻¹) |W|²`. -/
theorem norm_unc_sq_le (hpos : ∀ i, 0 < lam i) (x : Rd d) :
    ‖unc lam W x‖ ^ 2 ≤ (∑ i, (lam i)⁻¹) * ‖W x‖ ^ 2 := by
  rw [unc, norm_scale_sq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inv_pow, Real.sq_sqrt (hpos i).le]
  have := (inv_pos.2 (hpos i)).le
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => W x k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)) this

end Unc

end Determinant.RoundStep
