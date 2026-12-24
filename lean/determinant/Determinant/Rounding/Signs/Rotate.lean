/-
Projections with random signs near a symmetric matrix that is not diagonal.
-/
module

public import Determinant.Rounding.Signs.Moments
public import Determinant.Rounding.Signs.Projection
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Projections with random signs near a symmetric matrix

The family of `Determinant.Rounding.Signs.Moments` is rotated into the eigenbasis of `M`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Matrix

namespace Determinant.Rounding.Signs

variable {n : ℕ}

/-- A rotated matrix as a bilinear form. -/
theorem dotProduct_conj_mulVec (U A : Matrix (Fin n) (Fin n) ℝ) (y y' : Fin n → ℝ) :
    y ⬝ᵥ (U * A * Uᵀ) *ᵥ y' = (Uᵀ *ᵥ y) ⬝ᵥ A *ᵥ (Uᵀ *ᵥ y') := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y U,
    ← Matrix.mulVec_transpose]

/-- The quadratic form of a diagonal matrix. -/
theorem dotProduct_diagonal_mulVec_self (d u : Fin n → ℝ) :
    u ⬝ᵥ Matrix.diagonal d *ᵥ u = ∑ j, d j * u j ^ 2 := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- `D - D²` for a diagonal matrix. -/
theorem diagonal_sub_sq (lam : Fin n → ℝ) :
    Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam =
      Matrix.diagonal fun i => lam i * (1 - lam i) := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  congr 1
  ext i
  ring

/-- `M - M²` in the eigenbasis of `M`. -/
theorem conj_diag_sub_sq {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (lam : Fin n → ℝ) :
    U * Matrix.diagonal lam * Uᵀ - U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) =
      U * (Matrix.diagonal fun i => lam i * (1 - lam i)) * Uᵀ := by
  have h1 : U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) =
      U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
    calc _ = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, ← diagonal_sub_sq, Matrix.mul_sub, Matrix.sub_mul]

/-- The trace is invariant under rotations. -/
theorem trace_conj {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) : (U * A * Uᵀ).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- A linear functional of a rotated matrix. -/
theorem trace_mul_conj (L U A : Matrix (Fin n) (Fin n) ℝ) :
    (L * (U * A * Uᵀ)).trace = (Uᵀ * L * U * A).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- A linear functional of a rotated diagonal matrix. -/
theorem trace_mul_conj_diagonal (L U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (L * (U * Matrix.diagonal d * Uᵀ)).trace = ∑ i, (Uᵀ * L * U) i i * d i := by
  rw [trace_mul_conj, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]

/-- **Projections with random signs.**  For `0 ≤ M ≤ 1` with trace `N` and `Tr (M - M²) ≤ 48` there
are projections of rank `N`, indexed by signs, whose mean and whose moments are controlled by
`M - M²`. -/
theorem exists_projections {N : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (hM' : (1 - M).PosSemidef) (ht : M.trace = N) (hV : (M - M * M).trace ≤ 48) :
    ∃ Q : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ,
      (∀ e, ∃ R : Matrix (Fin N) (Fin n) ℝ, R * Rᵀ = 1 ∧ Rᵀ * R = Q e) ∧
      (∀ L : Matrix (Fin n) (Fin n) ℝ, L.PosSemidef →
        ∑ e, (L * Q e).trace ≤ 2 ^ n * ((L * M).trace + 2 * (L * (M - M * M)).trace)) ∧
      (∀ y, 0 ≤ y ⬝ᵥ (M - M * M) *ᵥ y) ∧
      ∀ r, 1 ≤ r → ∀ y y', ∑ e, ((y ⬝ᵥ (Q e - M) *ᵥ y') ^ 2) ^ r ≤
        2 ^ n * (momConst r *
          ((y ⬝ᵥ (M - M * M) *ᵥ y) * (y' ⬝ᵥ (M - M * M) *ᵥ y')) ^ r) := by
  have hMs : Mᵀ = M := by
    have := hM.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨U, lam, hU, hU', rfl⟩ := exists_diag M hMs
  have hconj : ∀ A : Matrix (Fin n) (Fin n) ℝ, Uᵀ * (U * A * Uᵀ) * U = A := by
    intro A
    calc Uᵀ * (U * A * Uᵀ) * U = Uᵀ * U * A * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have h0 : ∀ i, 0 ≤ lam i := by
    intro i
    have h := (hM.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hconj, Matrix.diagonal_apply_eq] at h
  have h1 : ∀ i, lam i ≤ 1 := by
    intro i
    have h := (hM'.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, hconj,
      Matrix.mul_one, hU, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
    linarith
  rw [conj_diag_sub_sq hU] at hV ⊢
  rw [trace_conj hU, Matrix.trace_diagonal] at ht hV
  obtain ⟨P, hP⟩ := exists_isFamily h0 h1 ht hV
  have hq : ∀ y, y ⬝ᵥ (U * (Matrix.diagonal fun i => lam i * (1 - lam i)) * Uᵀ) *ᵥ y =
      slackQ lam (Uᵀ *ᵥ y) := by
    intro y
    rw [dotProduct_conj_mulVec, dotProduct_diagonal_mulVec_self, slackQ]
  refine ⟨fun e => U * P e * Uᵀ, fun e => ?_, fun L hL => ?_, fun y => ?_, fun r hr y y' => ?_⟩
  · refine exists_rows _ ?_ ?_ ?_
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.symm]
      exact (Matrix.mul_assoc _ _ _).symm
    · calc U * P e * Uᵀ * (U * P e * Uᵀ) = U * P e * (Uᵀ * U) * P e * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (P e * P e) * Uᵀ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP.idem]
    · rw [trace_conj hU, hP.trace]
  · obtain ⟨d, hd1, hd2⟩ := hP.mean
    have hL' : ∀ i, 0 ≤ (Uᵀ * L * U) i i := by
      intro i
      have h := (hL.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have h2 : ∑ e, (L * (U * P e * Uᵀ)).trace = 2 ^ n * ∑ i, (Uᵀ * L * U) i i * d i := by
      simp only [trace_mul_conj]
      rw [← Matrix.trace_sum, ← Finset.mul_sum, hd2, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Matrix.trace]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_diagonal]
    rw [h2, trace_mul_conj_diagonal, trace_mul_conj_diagonal,
      Finset.mul_sum _ _ (2 : ℝ), ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    have h3 := (abs_le.1 (hd1 i)).2
    nlinarith [mul_le_mul_of_nonneg_left h3 (hL' i)]
  · rw [hq]
    exact slackQ_nonneg h0 h1 _
  · rw [hq, hq]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ => ?_) (hP.moment r hr _ _)
    rw [← dotProduct_conj_mulVec, Matrix.mul_sub, Matrix.sub_mul]

end Determinant.Rounding.Signs
