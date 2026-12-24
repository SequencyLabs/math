/-
The Gram matrix of a square integrable field as an operator.
-/
module

public import Determinant.Core

/-!
# Gram matrices of square integrable fields

* `gramL U = ∫ U(x) U(x)ᵀ dx` as an operator on `ℝ^N`, its quadratic form and its trace.
* `energy_const_smul_le`: `T(c U) ≤ c² T(U)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant.Finish

variable {d N n : ℕ} {U : Rd d → Vec N}

/-- `∫ U Uᵀ dx`. -/
def gramL (U : Rd d → Vec N) : Vec N →L[ℝ] Vec N :=
  ∫ x, InnerProductSpace.rankOne ℝ (U x) (U x)

/-- A component of a square integrable field is square integrable. -/
theorem memLp_inner_left (hU : MemLp U 2 volume) (a : Vec N) :
    MemLp (fun x => ⟪a, U x⟫_ℝ) 2 volume :=
  (innerSL ℝ a).comp_memLp' hU

/-- Products of components are integrable. -/
theorem integrable_inner_mul (hU : MemLp U 2 volume) {V : Rd d → Vec n} (hV : MemLp V 2 volume)
    (a : Vec N) (b : Vec n) : Integrable fun x => ⟪a, U x⟫_ℝ * ⟪b, V x⟫_ℝ :=
  (memLp_inner_left hU a).integrable_mul (memLp_inner_left hV b)

/-- `U Uᵀ` is integrable. -/
theorem integrable_rankOne (hU : MemLp U 2 volume) :
    Integrable fun x => InnerProductSpace.rankOne ℝ (U x) (U x) := by
  have h : Continuous fun y : Vec N => InnerProductSpace.rankOne ℝ y y :=
    (InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id
  refine (hU.integrable_norm_pow two_ne_zero).mono'
    (h.comp_aestronglyMeasurable hU.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [InnerProductSpace.norm_rankOne, sq]

/-- The matrix elements of `gramL U`. -/
theorem inner_gramL (hU : MemLp U 2 volume) (a b : Vec N) :
    ⟪a, gramL U b⟫_ℝ = ∫ x, ⟪a, U x⟫_ℝ * ⟪b, U x⟫_ℝ := by
  have hi := integrable_rankOne hU
  rw [gramL, ContinuousLinearMap.integral_apply hi,
    ← integral_inner (hi.apply_continuousLinearMap b)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [real_inner_comm b (U x), mul_comm]

/-- `gramL U` is symmetric. -/
theorem gramL_symm (hU : MemLp U 2 volume) (a b : Vec N) :
    ⟪gramL U a, b⟫_ℝ = ⟪a, gramL U b⟫_ℝ := by
  rw [real_inner_comm, inner_gramL hU, inner_gramL hU]
  simp_rw [mul_comm]

/-- `|U|²` is the sum of the squares of the components, integrated. -/
theorem sum_integral_sq_basis (hU : MemLp U 2 volume) :
    ∑ i, ∫ x, ⟪EuclideanSpace.basisFun (Fin N) ℝ i, U x⟫_ℝ ^ 2 = ∫ x, ‖U x‖ ^ 2 := by
  rw [← integral_finsetSum _ fun i _ => (memLp_inner_left hU _).integrable_sq]
  exact integral_congr_ae (.of_forall fun x =>
    (EuclideanSpace.basisFun (Fin N) ℝ).sum_sq_inner_right (U x))

/-- The trace of `gramL U` is `∫ |U|²`. -/
theorem trace_gramL (hU : MemLp U 2 volume) :
    LinearMap.trace ℝ (Vec N) (gramL U : Vec N →ₗ[ℝ] Vec N) = ∫ x, ‖U x‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin N) ℝ),
    ← sum_integral_sq_basis hU]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, inner_gramL hU]
  simp_rw [sq]

/-- `T(c V) ≤ c² T(V)`. -/
theorem energy_const_smul_le {V : Rd d → Vec n} (hV : MemLp V 2 volume) (c : ℝ) :
    energy (fun x => c • V x) ≤ ENNReal.ofReal (c ^ 2) * energy V := by
  refine (energy_le_iff (hV.const_smul c)).2 fun t => ?_
  calc _ ≤ ∑ j, ENNReal.ofReal (c ^ 2) * Kinetic.diffSq V (t • ev j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := diffSq_le_of_sq_le (W := fun x => c • V x) (V := V) hV.aestronglyMeasurable
          (sq_nonneg c) le_rfl (fun x y => by
            rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, zero_mul, add_zero])
          (t • ev j)
        rwa [ENNReal.ofReal_zero, zero_mul, add_zero] at h
    _ = ENNReal.ofReal (c ^ 2) * ∑ j, Kinetic.diffSq V (t • ev j) := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (c ^ 2) * (‖t‖ₑ ^ 2 * energy V) := by
        gcongr
        exact sum_diffSq_le_energy hV t
    _ = _ := by ring

end Determinant.Finish
