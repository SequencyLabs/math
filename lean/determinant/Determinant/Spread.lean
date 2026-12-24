/-
The conditions on a spread-out unit field.
-/
module

public import Determinant.Defs

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Determinant

/-- The unit field `u` is spread out on the scale `α`, also relative to the unit field `v`: its
Gram matrix is close to one, it is almost orthogonal to `v`, and the quadratic forms `u · H u`
(`H` symmetric and traceless) and `u · T v` are small on average, with any weight `(a · u)²`. -/
structure Spread {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} (u v : Ω → Vec N)
    (α : ℝ) : Prop where
  gram : ∀ a : Vec N, |∫ x, ⟪a, u x⟫_ℝ ^ 2 ∂μ - ‖a‖ ^ 2| ≤ α * ‖a‖ ^ 2
  cross : ∀ a b : Vec N, |∫ x, ⟪a, u x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ α * (‖a‖ * ‖b‖)
  quad : ∀ (a : Vec N) (H : Vec N →L[ℝ] Vec N), (∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) →
    LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0 →
      ∫ x, ⟪a, u x⟫_ℝ ^ 2 * |⟪u x, H (u x)⟫_ℝ| ∂μ ≤ α * (‖H‖ * ‖a‖ ^ 2)
  bilin : ∀ (a : Vec N) (T : Vec N →L[ℝ] Vec N),
      ∫ x, ⟪a, u x⟫_ℝ ^ 2 * |⟪u x, T (v x)⟫_ℝ| ∂μ ≤ α * (‖T‖ * ‖a‖ ^ 2)

end Determinant
