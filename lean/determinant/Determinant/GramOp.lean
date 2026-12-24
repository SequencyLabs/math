/-
The Gram matrix of a bounded field as an operator.
-/
module

public import Determinant.FirstApply

/-!
# Gram matrices as operators

`gramOp μ v = ∫ v vᵀ dμ` for a field `v` with values in `ℝ^N`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Determinant

variable {X : Type} [MeasurableSpace X] {N : ℕ}

/-- `∫ v vᵀ dμ`. -/
def gramOp (μ : Measure X) (v : X → Vec N) : Vec N →L[ℝ] Vec N :=
  ∫ x, InnerProductSpace.rankOne ℝ (v x) (v x) ∂μ

variable {μ : Measure X} [IsFiniteMeasure μ] {v : X → Vec N}

theorem integrable_rankOne_unit (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ = 1) :
    Integrable (fun x => InnerProductSpace.rankOne ℝ (v x) (v x)) μ := by
  have h : Continuous fun y : Vec N => InnerProductSpace.rankOne ℝ y y :=
    (InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id
  refine Integrable.of_bound (C := 1) (h.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  simp [InnerProductSpace.norm_rankOne, hv1 x]

theorem inner_gramOp (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ = 1) (a b : Vec N) :
    ⟪a, gramOp μ v b⟫_ℝ = ∫ x, ⟪a, v x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ := by
  have hi := integrable_rankOne_unit (μ := μ) hv hv1
  rw [gramOp, ContinuousLinearMap.integral_apply hi,
    ← integral_inner (hi.apply_continuousLinearMap b)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [real_inner_comm b (v x), mul_comm]

theorem gramOp_symm (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ = 1) (a b : Vec N) :
    ⟪gramOp μ v a, b⟫_ℝ = ⟪a, gramOp μ v b⟫_ℝ := by
  rw [real_inner_comm, inner_gramOp hv hv1, inner_gramOp hv hv1]
  simp_rw [mul_comm]

theorem trace_gramOp (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ = 1) :
    LinearMap.trace ℝ (Vec N) (gramOp μ v : Vec N →ₗ[ℝ] Vec N) = μ.real Set.univ := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin N) ℝ)]
  have h1 (i : Fin N) : Integrable (fun x => ⟪EuclideanSpace.basisFun (Fin N) ℝ i, v x⟫_ℝ *
      ⟪EuclideanSpace.basisFun (Fin N) ℝ i, v x⟫_ℝ) μ :=
    integrable_inner_mul_inner hv.aestronglyMeasurable hv.aestronglyMeasurable
      (.of_forall fun x => (hv1 x).le) (.of_forall fun x => (hv1 x).le) _ _
  simp only [ContinuousLinearMap.coe_coe, inner_gramOp hv hv1]
  rw [← integral_finsetSum _ fun i _ => h1 i]
  have h2 (x : X) : ∑ i, ⟪EuclideanSpace.basisFun (Fin N) ℝ i, v x⟫_ℝ *
      ⟪EuclideanSpace.basisFun (Fin N) ℝ i, v x⟫_ℝ = 1 := by
    have h3 := (EuclideanSpace.basisFun (Fin N) ℝ).sum_sq_inner_right (v x)
    simp_rw [← sq]
    rw [h3, hv1 x, one_pow]
  simp_rw [h2]
  simp

/-- A symmetric operator is bounded by its quadratic form. -/
theorem norm_le_of_quadratic {S : Vec N →L[ℝ] Vec N} (hS : ∀ a b, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, |⟪a, S a⟫_ℝ| ≤ c * ‖a‖ ^ 2) : ‖S‖ ≤ c := by
  refine S.opNorm_le_bound hc fun b => ?_
  by_cases hb : S b = 0
  · rw [hb, norm_zero]; positivity
  have hb0 : b ≠ 0 := fun h0 => hb (by rw [h0, map_zero])
  have hn : 0 < ‖S b‖ := norm_pos_iff.2 hb
  have hn' : 0 < ‖b‖ := norm_pos_iff.2 hb0
  set a : Vec N := (‖b‖ / ‖S b‖) • S b with ha
  have ha1 : ‖a‖ = ‖b‖ := by
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have h1 : ⟪a, S b⟫_ℝ = ‖b‖ * ‖S b‖ := by
    rw [ha, inner_smul_left, real_inner_self_eq_norm_sq]; simp; field_simp
  have h2 : 4 * ⟪a, S b⟫_ℝ = ⟪a + b, S (a + b)⟫_ℝ - ⟪a - b, S (a - b)⟫_ℝ := by
    have h3 : ⟪b, S a⟫_ℝ = ⟪a, S b⟫_ℝ := by rw [← hS b a, real_inner_comm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [h3]; ring
  have h4 := (abs_le.1 (h (a + b))).2
  have h5 := (abs_le.1 (h (a - b))).1
  have h6 : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 * ‖b‖ ^ 2 := by
    have := parallelogram_law_with_norm ℝ a b
    rw [ha1] at this
    nlinarith
  have h7 : ‖b‖ * ‖S b‖ ≤ ‖b‖ * (c * ‖b‖) := by nlinarith
  exact le_of_mul_le_mul_left h7 hn'

end Determinant
