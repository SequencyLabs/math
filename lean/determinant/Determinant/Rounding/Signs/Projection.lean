/-
Diagonal form of a symmetric matrix, and the rows that span the range of a projection.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Projections and orthonormal rows

A symmetric idempotent matrix with trace `N` is `Rᵀ R` with `R Rᵀ = 1`, where `R` has `N` rows.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Matrix

namespace Determinant.Rounding.Signs

variable {n : ℕ}

/-- The spectral theorem for a real symmetric matrix, written with transposed matrices. -/
theorem exists_diag (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      M = U * Matrix.diagonal lam * Uᵀ := by
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM]
  have hst : star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · rw [← hst]; exact Unitary.coe_star_mul_self _
  · rw [← hst]; exact Unitary.coe_mul_star_self _
  · have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hst] at h
    exact h

/-- **Orthonormal rows of a projection.** -/
theorem exists_rows {N : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hs : Pᵀ = P) (hi : P * P = P)
    (ht : P.trace = N) : ∃ R : Matrix (Fin N) (Fin n) ℝ, R * Rᵀ = 1 ∧ Rᵀ * R = P := by
  obtain ⟨U, d, hU, -, hP⟩ := exists_diag P hs
  have hD : Matrix.diagonal d = Uᵀ * P * U := by
    calc Matrix.diagonal d = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
          rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hP]
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hDD : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    calc Matrix.diagonal d * Matrix.diagonal d = Uᵀ * P * (U * Uᵀ) * P * U := by
          rw [hD]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * (P * P) * U := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hi, hD]
  have hd : ∀ i, d i = 0 ∨ d i = 1 := by
    intro i
    rw [Matrix.diagonal_mul_diagonal] at hDD
    have h1 : d i * d i = d i := congrFun (Matrix.diagonal_injective hDD) i
    have h2 : d i * (d i - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hd' : ∀ i, d i = if d i = 1 then 1 else 0 := by
    intro i
    rcases hd i with h | h <;> rw [h] <;> norm_num
  have hsum : ∑ i, d i = N := by
    rw [← ht, hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hcard : Fintype.card {i // d i = 1} = N := by
    have h1 : ((Finset.univ.filter fun i => d i = 1).card : ℝ) = N := by
      rw [← hsum, Finset.sum_congr rfl fun i _ => hd' i, Finset.sum_boole]
    rw [Fintype.card_subtype]
    exact_mod_cast h1
  set e : Fin N ≃ {i // d i = 1} := (Fintype.equivFinOfCardEq hcard).symm with he
  refine ⟨Matrix.of fun s j => U j (e s), ?_, ?_⟩
  · ext s t
    have h1 := congrFun (congrFun hU (e s)) (e t)
    rw [Matrix.mul_apply] at h1 ⊢
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h1 ⊢
    refine h1.trans ?_
    simp only [Matrix.one_apply]
    by_cases hst : s = t
    · rw [hst, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hst, ite_eq_right fun h => hst (e.injective (Subtype.ext h))]
  · ext i j
    rw [Matrix.mul_apply, hP, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_diagonal]
    rw [Equiv.sum_comp e (fun l : {i // d i = 1} => U i l * U j l),
      ← Finset.sum_subtype (Finset.univ.filter fun i => d i = 1) (by simp)
        (fun l => U i l * U j l), Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hd l with h | h <;> rw [h] <;> norm_num

end Determinant.Rounding.Signs
