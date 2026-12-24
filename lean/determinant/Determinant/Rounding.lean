/-
Rounding a matrix with eigenvalues between zero and one to a projection.
-/
module

public import Determinant.Rounding.Reduce
public import Determinant.Rounding.Signs
public import Mathlib.Algebra.Order.Star.Real

/-!
# Rounding to a projection

A diagonal matrix with entries `lam i ∈ [0, 1]` and integer trace `N` is replaced by a projection
of rank `N`, such that a linear functional and finitely many integrals of even powers of matrix
elements change by little, if `∑ lam i (1 - lam i)` is large.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Determinant

open Rounding

/-- **Rounding.**  The projection is `Rᵀ R`, where the `N` rows of `R` are orthonormal. -/
theorem exists_rounding : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ) (lam : Fin n → ℝ), 1 ≤ N →
    (∀ i, 0 ≤ lam i) → (∀ i, lam i ≤ 1) → ∑ i, lam i = N → 0 < ∑ i, lam i * (1 - lam i) →
    ∀ L : Matrix (Fin n) (Fin n) ℝ, L.PosSemidef →
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) (T : ι → Test Ω n),
      (∀ i, (T i).Adm μ) → ∀ ε : ℝ, 0 < ε →
      ∃ R : Matrix (Fin N) (Fin n) ℝ, R * Rᵀ = 1 ∧
        (L * (Rᵀ * R)).trace +
            ∑ i, ∫ x, (T i).c x * ((T i).val (Rᵀ * R - Matrix.diagonal lam) x ^ 2) ^ (T i).r ∂μ ≤
          (L * Matrix.diagonal lam).trace +
          C * ((L * Matrix.diagonal fun i => lam i * (1 - lam i)).trace /
            √(∑ i, lam i * (1 - lam i))) +
          C * ∑ i, ∫ x, (T i).c x * ((T i).slackVal (Matrix.diagonal lam) x /
            ∑ i, lam i * (1 - lam i)) ^ (T i).r ∂μ + ε := by
  obtain ⟨K, hK, hsigns⟩ := exists_signs
  obtain ⟨C, hC, hred⟩ := exists_reduced K hK
  refine ⟨C, hC, ?_⟩
  intro n N lam hN h0 h1 hsum hV L hL Ω ι _ _ μ T hT ε hε
  have hX := Signs.diagonal_sub_sq lam
  have hone : 1 - Matrix.diagonal lam = Matrix.diagonal fun i => 1 - lam i := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  have hV' : (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam).trace =
      ∑ i, lam i * (1 - lam i) := by
    rw [hX, Matrix.trace_diagonal]
  obtain ⟨M, hM, hM', ht, hM48, hle⟩ := hred n N (Matrix.diagonal lam) hN
    (Matrix.PosSemidef.diagonal h0)
    (by rw [hone]; exact Matrix.PosSemidef.diagonal fun i => sub_nonneg.2 (h1 i))
    (by rw [Matrix.trace_diagonal, hsum]) (by rw [hV']; exact hV) L hL μ T hT ε hε
  obtain ⟨R, hR, hRle⟩ := hsigns n N M (Matrix.diagonal lam) hN hM hM' ht hM48 L hL μ T hT
  rw [hV', hX] at hle
  exact ⟨R, hR, hRle.trans hle⟩

end Determinant
