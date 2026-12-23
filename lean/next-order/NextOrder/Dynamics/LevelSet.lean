module

public import NextOrder.Defs

/-!
# Almost every point of a level set is a critical point
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- a.e. point of a level set is a critical point -/
theorem ae_fderiv_eq_zero_of_level [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} (hS : MeasurableSet S) (f : E → E) (c : E)
    (hf : ∀ x ∈ S, f x = c) (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    ∀ᵐ x ∂μ.restrict S, fderiv ℝ f x = 0 := by
  have h1 : ApproximatesLinearOn f (0 : E →L[ℝ] E) S 0 := by
    intro x hx y hy; simp [hf x hx, hf y hy]
  filter_upwards [h1.norm_fderiv_sub_le μ hS (fderiv ℝ f)
    fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt] with x hx
  simpa using hx

end NextOrder.Dyn
