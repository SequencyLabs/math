/-
Exact correction of the Gram matrix by a contraction argument.
-/
module

public import Determinant.Spread
public import Determinant.Correction.Contract

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Determinant

/-- **Exact correction.**  Let `u` be a unit field that is spread out relative to the
field `v`, `|v| ≤ 1`.  Then small matrices `H`, `T` exist such that the unit field `y = z/|z|`,
`z = u + Hu + Tv`, has exactly the prescribed Gram matrix `D` (symmetric, trace `N`, close to one)
and is exactly orthogonal to `v`. -/
theorem exists_correction : ∃ α c₀ : ℝ, 0 < α ∧ 0 < c₀ ∧ ∀ (N : ℕ) (Ω : Type)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (u v : Ω → Vec N),
    AEStronglyMeasurable u μ → AEStronglyMeasurable v μ → (∀ᵐ x ∂μ, ‖u x‖ = 1) →
    (∀ᵐ x ∂μ, ‖v x‖ ≤ 1) → μ.real Set.univ = N → Spread μ u v α →
    (∀ b : Vec N, 1 / 2 * ‖b‖ ^ 2 ≤ ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ) →
    (∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2) →
    ∀ D : Vec N →L[ℝ] Vec N, (∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ) →
      LinearMap.trace ℝ (Vec N) (D : Vec N →ₗ[ℝ] Vec N) = N → ‖D - 1‖ ≤ c₀ →
      ∃ H T : Vec N →L[ℝ] Vec N, ‖H‖ ≤ 1 / 4 ∧ ‖T‖ ≤ 1 / 4 ∧
        (∀ a b : Vec N, ∫ x, ⟪a, ‖u x + H (u x) + T (v x)‖⁻¹ • (u x + H (u x) + T (v x))⟫_ℝ *
          ⟪b, ‖u x + H (u x) + T (v x)‖⁻¹ • (u x + H (u x) + T (v x))⟫_ℝ ∂μ = ⟪a, D b⟫_ℝ) ∧
        ∀ a b : Vec N, ∫ x, ⟪a, ‖u x + H (u x) + T (v x)‖⁻¹ • (u x + H (u x) + T (v x))⟫_ℝ *
          ⟪b, v x⟫_ℝ ∂μ = 0 := by
  refine ⟨(1 / 4000) ^ 2, 1 / 4000 / 8, by norm_num, by norm_num, ?_⟩
  intro N Ω _ μ _ u v hu hv nu nv hμ hs hlow hup D hDs hDt hD
  have F : Fields μ u v (1 / 4000) :=
    ⟨hu, hv, nu, nv, hs, hlow, hup, by norm_num, le_rfl⟩
  obtain ⟨H, T, hH, hT, h1, h2⟩ := F.exists_fixed hDs (hDt.trans hμ.symm) hD
  refine ⟨H, T, hH.trans (by norm_num), hT.trans (by norm_num), fun a b => ?_, fun a b => ?_⟩
  · rw [← h1]
    exact (inner_gram (F.bcorr H T) (F.bcorr H T) a b).symm
  · have h := inner_gram (F.bcorr H T) F.bv a b
    rw [h2, zero_apply, inner_zero_right] at h
    exact h.symm

end Determinant
