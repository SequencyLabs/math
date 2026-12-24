/-
A family of projections, indexed by signs, whose mean is close to a diagonal matrix.
-/
module

public import Determinant.Rounding.Signs.Average
public import Determinant.Rounding.Signs.Groups

/-!
# Projections with random signs

The heavy coordinates `H` are kept, and `k` vectors with random signs are added.  This file contains
the algebra and the mean; the moments are in `Determinant.Rounding.Signs.Moments`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Matrix

namespace Determinant.Rounding.Signs

variable {n k : ℕ}

/-- The indicator function of a set of indices. -/
def ind (H : Finset (Fin n)) (j : Fin n) : ℝ := if j ∈ H then 1 else 0

/-- The rows of `a` with signs. -/
def signRow (a : Matrix (Fin k) (Fin n) ℝ) (e : Fin n → Bool) : Matrix (Fin k) (Fin n) ℝ :=
  a * Matrix.diagonal fun j => sg (e j)

/-- The projection for the signs `e`. -/
def signProj (H : Finset (Fin n)) (a : Matrix (Fin k) (Fin n) ℝ) (e : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (ind H) + (signRow a e)ᵀ * signRow a e

/-- `signProj` is symmetric. -/
theorem signProj_transpose (H : Finset (Fin n)) (a : Matrix (Fin k) (Fin n) ℝ)
    (e : Fin n → Bool) : (signProj H a e)ᵀ = signProj H a e := by
  simp [signProj, Matrix.transpose_mul]

/-- The rows stay orthonormal when signs are inserted. -/
theorem signRow_mul_transpose {a : Matrix (Fin k) (Fin n) ℝ} (ha : a * aᵀ = 1)
    (e : Fin n → Bool) : signRow a e * (signRow a e)ᵀ = 1 := by
  have h1 : (Matrix.diagonal fun j => sg (e j)) * (Matrix.diagonal fun j => sg (e j)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [sg_mul_self]
    exact Matrix.diagonal_one
  rw [signRow, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), h1, Matrix.one_mul, ha]

/-- The rows vanish on `H`. -/
theorem signRow_mul_ind {H : Finset (Fin n)} {a : Matrix (Fin k) (Fin n) ℝ}
    (haH : ∀ s, ∀ j ∈ H, a s j = 0) (e : Fin n → Bool) :
    signRow a e * Matrix.diagonal (ind H) = 0 := by
  ext s j
  rw [Matrix.mul_diagonal, signRow, Matrix.mul_diagonal, Matrix.zero_apply, ind]
  split_ifs with h
  · rw [haH s j h, zero_mul, zero_mul]
  · rw [mul_zero]

/-- `signProj` is idempotent. -/
theorem signProj_mul_self {H : Finset (Fin n)} {a : Matrix (Fin k) (Fin n) ℝ} (ha : a * aᵀ = 1)
    (haH : ∀ s, ∀ j ∈ H, a s j = 0) (e : Fin n → Bool) :
    signProj H a e * signProj H a e = signProj H a e := by
  have h1 := signRow_mul_transpose ha e
  have h2 := signRow_mul_ind haH e
  have h3 : Matrix.diagonal (ind H) * (signRow a e)ᵀ = 0 := by
    have := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_zero] at this
  have h4 : Matrix.diagonal (ind H) * Matrix.diagonal (ind H) = Matrix.diagonal (ind H) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    simp [ind]
  rw [signProj]
  generalize signRow a e = B at h1 h2 h3
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h4, Matrix.mul_assoc Bᵀ B (Matrix.diagonal _),
    h2, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc (Matrix.diagonal _), h3, Matrix.zero_mul,
    zero_add, Matrix.mul_assoc Bᵀ B, ← Matrix.mul_assoc B, h1, Matrix.one_mul]

/-- The trace of `signProj`. -/
theorem signProj_trace (H : Finset (Fin n)) {a : Matrix (Fin k) (Fin n) ℝ} (ha : a * aᵀ = 1)
    (e : Fin n → Bool) : (signProj H a e).trace = H.card + k := by
  rw [signProj, Matrix.trace_add, Matrix.trace_mul_comm, signRow_mul_transpose ha,
    Matrix.trace_diagonal, Matrix.trace_one, Fintype.card_fin]
  simp [ind]

/-- The matrix elements of `signProj`. -/
theorem signProj_apply (H : Finset (Fin n)) (a : Matrix (Fin k) (Fin n) ℝ) (e : Fin n → Bool)
    (i j : Fin n) : signProj H a e i j =
      Matrix.diagonal (ind H) i j + sg (e i) * sg (e j) * ∑ s, a s i * a s j := by
  rw [signProj, Matrix.add_apply, Matrix.mul_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.transpose_apply, signRow, Matrix.mul_diagonal, Matrix.mul_diagonal]
  ring

/-- **The mean of the projections** is diagonal. -/
theorem sum_signProj (H : Finset (Fin n)) (a : Matrix (Fin k) (Fin n) ℝ) :
    ∑ e : Fin n → Bool, signProj H a e =
      (2 ^ n : ℝ) • Matrix.diagonal fun j => ind H j + ∑ s, a s j ^ 2 := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [signProj_apply, Finset.sum_add_distrib, sum_signs_const, ← Finset.sum_mul]
  by_cases h : i = j
  · subst h
    simp only [sg_mul_self, sum_signs_const, Matrix.diagonal_apply_eq]
    simp only [← pow_two]
    ring
  · rw [sum_sg_mul_sg h, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h]
    ring

/-- The bilinear form of `signProj` minus a diagonal matrix. -/
theorem signProj_form (H : Finset (Fin n)) (a : Matrix (Fin k) (Fin n) ℝ) (e : Fin n → Bool)
    (lam u v : Fin n → ℝ) :
    u ⬝ᵥ (signProj H a e - Matrix.diagonal lam) *ᵥ v =
      ∑ j, (ind H j - lam j) * (u j * v j) +
        ∑ s, (∑ j, sg (e j) * (a s j * u j)) * ∑ j, sg (e j) * (a s j * v j) := by
  have h1 : ∀ (w : Fin n → ℝ) (s : Fin k),
      (signRow a e *ᵥ w) s = ∑ j, sg (e j) * (a s j * w j) := by
    intro w s
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [signRow, Matrix.mul_diagonal]
    ring
  have h2 : signProj H a e - Matrix.diagonal lam =
      Matrix.diagonal (fun j => ind H j - lam j) + (signRow a e)ᵀ * signRow a e := by
    rw [signProj, ← Matrix.diagonal_sub]
    abel
  rw [h2, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec u (signRow a e)ᵀ, Matrix.vecMul_transpose]
  congr 1
  · rw [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal]
    ring
  · rw [dotProduct]
    simp only [h1]

end Determinant.Rounding.Signs
