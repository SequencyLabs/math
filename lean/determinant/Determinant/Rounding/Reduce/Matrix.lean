/-
Matrices between zero and one in the coordinates of an eigenbasis.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Determinant.Rounding.Test
public import Determinant.Rounding.Reduce.Pointwise

/-!
# Directions in an eigenbasis

Let `v k` be an orthonormal eigenbasis of `M` with the eigenvalues `lam k ∈ [0, 1]` and
`x k = lam k (1 - lam k)`.  The direction of the pair `k ≠ l` is
`Z = √(x k x l) (v_k v_lᵀ + v_l v_kᵀ)`.  For `|s| ≤ 1` the matrix `M + s Z` is between `0` and `1`,
and the formulas for its matrix elements and for `(M + s Z) - (M + s Z)²` are exact.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Matrix

namespace Determinant.Rounding

variable {n : ℕ}

/-- The matrix `M - M²`. -/
def slackMat (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := M - M * M

/-- An orthonormal eigenbasis. -/
structure Eig (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) :
    Prop where
  orth : ∀ k l, v k ⬝ᵥ v l = if k = l then 1 else 0
  one : ∑ k, Matrix.vecMulVec (v k) (v k) = 1
  eig : ∀ k, M *ᵥ v k = lam k • v k
  eig' : ∀ k, v k ᵥ* M = lam k • v k

/-- A symmetric matrix has an orthonormal eigenbasis. -/
theorem exists_eig {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) : ∃ v lam, Eig M v lam := by
  have h1 : ∀ k, M *ᵥ ⇑(hM.eigenvectorBasis k) = hM.eigenvalues k • ⇑(hM.eigenvectorBasis k) :=
    fun k => hM.mulVec_eigenvectorBasis k
  refine ⟨fun k => ⇑(hM.eigenvectorBasis k), hM.eigenvalues, ?_, ?_, h1, ?_⟩
  · intro k l
    have h := (orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal) l k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial] at h
    rw [h]
    simp only [eq_comm]
  · have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    ext i j
    have h2 := congrFun (congrFun h i) j
    rw [← h2, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.vecMulVec_apply, Unitary.coe_star, Matrix.star_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
  · intro k
    have h2 : Mᵀ = M := by
      have := hM.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [← h1 k, ← Matrix.mulVec_transpose, h2]

/-- The direction of a pair, with the factor `b`. -/
def dirMat (v : Fin n → Fin n → ℝ) (b : ℝ) (k l : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  b • (Matrix.vecMulVec (v k) (v l) + Matrix.vecMulVec (v l) (v k))

/-- A matrix element of a matrix of rank one. -/
theorem dot_vecMulVec (a b y y' : Fin n → ℝ) :
    y ⬝ᵥ Matrix.vecMulVec a b *ᵥ y' = (y ⬝ᵥ a) * (y' ⬝ᵥ b) := by
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm b y']
  simp

/-- A matrix element is a linear function of the matrix. -/
theorem dot_add_mulVec (X Y : Matrix (Fin n) (Fin n) ℝ) (y y' : Fin n → ℝ) :
    y ⬝ᵥ (X + Y) *ᵥ y' = y ⬝ᵥ X *ᵥ y' + y ⬝ᵥ Y *ᵥ y' := by
  rw [Matrix.add_mulVec, dotProduct_add]

/-- A matrix element of a difference. -/
theorem dot_sub_mulVec (X Y : Matrix (Fin n) (Fin n) ℝ) (y y' : Fin n → ℝ) :
    y ⬝ᵥ (X - Y) *ᵥ y' = y ⬝ᵥ X *ᵥ y' - y ⬝ᵥ Y *ᵥ y' := by
  rw [Matrix.sub_mulVec, dotProduct_sub]

/-- A matrix element of a multiple. -/
theorem dot_smul_mulVec (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (y y' : Fin n → ℝ) :
    y ⬝ᵥ (c • X) *ᵥ y' = c * (y ⬝ᵥ X *ᵥ y') := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A matrix element of a direction. -/
theorem dot_dir (v : Fin n → Fin n → ℝ) (b : ℝ) (k l : Fin n) (y y' : Fin n → ℝ) :
    y ⬝ᵥ dirMat v b k l *ᵥ y' =
      b * ((y ⬝ᵥ v k) * (y' ⬝ᵥ v l) + (y ⬝ᵥ v l) * (y' ⬝ᵥ v k)) := by
  rw [dirMat, dot_smul_mulVec, dot_add_mulVec, dot_vecMulVec, dot_vecMulVec]

/-- A direction is symmetric. -/
theorem dir_isHermitian (v : Fin n → Fin n → ℝ) (b : ℝ) (k l : Fin n) :
    (dirMat v b k l).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, dirMat,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, add_comm]

namespace Eig

variable {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin n → ℝ} {lam : Fin n → ℝ}

/-- Product of two matrices of rank one from the basis. -/
theorem rank_mul (E : Eig M v lam) (i j k l : Fin n) :
    Matrix.vecMulVec (v i) (v j) * Matrix.vecMulVec (v k) (v l) =
      (if j = k then (1 : ℝ) else 0) • Matrix.vecMulVec (v i) (v l) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, E.orth, Matrix.vecMulVec_smul]

/-- `M` applied from the left. -/
theorem mul_rank (E : Eig M v lam) (k l : Fin n) :
    M * Matrix.vecMulVec (v k) (v l) = lam k • Matrix.vecMulVec (v k) (v l) := by
  rw [Matrix.mul_vecMulVec, E.eig, Matrix.smul_vecMulVec]

/-- `M` applied from the right. -/
theorem rank_mul_self (E : Eig M v lam) (k l : Fin n) :
    Matrix.vecMulVec (v k) (v l) * M = lam l • Matrix.vecMulVec (v k) (v l) := by
  rw [Matrix.vecMulVec_mul, E.eig', Matrix.vecMulVec_smul]

/-- The spectral decomposition. -/
theorem rep (E : Eig M v lam) : M = ∑ k, lam k • Matrix.vecMulVec (v k) (v k) := by
  calc M = M * 1 := (mul_one M).symm
    _ = _ := by
      rw [← E.one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => E.mul_rank k k

/-- The spectral decomposition of `M - M²`. -/
theorem slack_rep (E : Eig M v lam) :
    slackMat M = ∑ k, (lam k * (1 - lam k)) • Matrix.vecMulVec (v k) (v k) := by
  have h : M * M = ∑ k, (lam k * lam k) • Matrix.vecMulVec (v k) (v k) := by
    conv_lhs => rw [← mul_one (M * M), ← E.one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_assoc, E.mul_rank, Matrix.mul_smul, E.mul_rank, smul_smul]
  rw [slackMat, h]
  conv_lhs => rw [E.rep]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_smul]
  congr 1
  ring

/-- Matrix elements of a sum of matrices of rank one. -/
theorem dot_sum (c : Fin n → ℝ) (y y' : Fin n → ℝ) :
    y ⬝ᵥ (∑ k, c k • Matrix.vecMulVec (v k) (v k)) *ᵥ y' =
      ∑ k, c k * ((y ⬝ᵥ v k) * (y' ⬝ᵥ v k)) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dot_smul_mulVec, dot_vecMulVec]

/-- Matrix elements of `M`. -/
theorem dot_mulVec (E : Eig M v lam) (y y' : Fin n → ℝ) :
    y ⬝ᵥ M *ᵥ y' = ∑ k, lam k * ((y ⬝ᵥ v k) * (y' ⬝ᵥ v k)) := by
  conv_lhs => rw [E.rep]
  exact dot_sum lam y y'

/-- Parseval's identity. -/
theorem dot_self (E : Eig M v lam) (y : Fin n → ℝ) : y ⬝ᵥ y = ∑ k, (y ⬝ᵥ v k) ^ 2 := by
  have h := dot_sum (v := v) (fun _ => 1) y y
  simp only [one_smul, E.one, Matrix.one_mulVec, one_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => (sq _).symm

/-- The quadratic form of `M - M²`. -/
theorem dot_slack (E : Eig M v lam) (y : Fin n → ℝ) :
    y ⬝ᵥ slackMat M *ᵥ y = cP (fun k => lam k * (1 - lam k)) fun k => (y ⬝ᵥ v k) ^ 2 := by
  rw [E.slack_rep, dot_sum, cP]
  exact Finset.sum_congr rfl fun k _ => by rw [sq]

/-- The trace of a product with a matrix of rank one. -/
theorem trace_mul_rank (L : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    (L * Matrix.vecMulVec a b).trace = b ⬝ᵥ L *ᵥ a := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- The trace of `L (M - M²)`. -/
theorem trace_mul_slack (E : Eig M v lam) (L : Matrix (Fin n) (Fin n) ℝ) :
    (L * slackMat M).trace = cP (fun k => lam k * (1 - lam k)) fun k => v k ⬝ᵥ L *ᵥ v k := by
  rw [E.slack_rep, Finset.mul_sum, Matrix.trace_sum, cP]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rank, smul_eq_mul]

/-- The trace of `M - M²`. -/
theorem trace_slack (E : Eig M v lam) : (slackMat M).trace = ∑ k, lam k * (1 - lam k) := by
  have h := E.trace_mul_slack 1
  rw [one_mul] at h
  rw [h, cP]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.one_mulVec, E.orth, ite_eq_left rfl, mul_one]

/-- The square of a direction. -/
theorem dir_mul_dir (E : Eig M v lam) (b : ℝ) {k l : Fin n} (hkl : k ≠ l) :
    dirMat v b k l * dirMat v b k l =
      b ^ 2 • (Matrix.vecMulVec (v k) (v k) + Matrix.vecMulVec (v l) (v l)) := by
  rw [dirMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, E.rank_mul, E.rank_mul, E.rank_mul, E.rank_mul, ite_eq_right hkl.symm,
    ite_eq_right hkl, ite_eq_left rfl, ite_eq_left rfl]
  simp

/-- The anticommutator of `M` with a direction. -/
theorem anticomm (E : Eig M v lam) (b : ℝ) (k l : Fin n) :
    M * dirMat v b k l + dirMat v b k l * M = (lam k + lam l) • dirMat v b k l := by
  rw [dirMat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, E.mul_rank,
    E.mul_rank, E.rank_mul_self, E.rank_mul_self]
  module

/-- **Expansion of `M - M²` along a direction.** -/
theorem slack_dir (E : Eig M v lam) (b s : ℝ) {k l : Fin n} (hkl : k ≠ l) :
    slackMat (M + s • dirMat v b k l) = slackMat M + s • ((1 - lam k - lam l) • dirMat v b k l) -
      (s ^ 2 * b ^ 2) • (Matrix.vecMulVec (v k) (v k) + Matrix.vecMulVec (v l) (v l)) := by
  have h1 := E.anticomm b k l
  have h2 := E.dir_mul_dir b hkl
  have h3 : (M + s • dirMat v b k l) * (M + s • dirMat v b k l) = M * M +
      s • (M * dirMat v b k l + dirMat v b k l * M) +
        s ^ 2 • (dirMat v b k l * dirMat v b k l) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_smul, sq]
    abel
  rw [slackMat, h3, h1, h2, slackMat]
  module

/-- Quadratic form of `M - M²` along a direction. -/
theorem dot_slack_dir (E : Eig M v lam) (b s : ℝ) {k l : Fin n} (hkl : k ≠ l) (y : Fin n → ℝ) :
    y ⬝ᵥ slackMat (M + s • dirMat v b k l) *ᵥ y = y ⬝ᵥ slackMat M *ᵥ y +
      s * ((1 - lam k - lam l) * (b * ((y ⬝ᵥ v k) * (y ⬝ᵥ v l) + (y ⬝ᵥ v l) * (y ⬝ᵥ v k)))) -
      s ^ 2 * (b ^ 2 * ((y ⬝ᵥ v k) ^ 2 + (y ⬝ᵥ v l) ^ 2)) := by
  rw [E.slack_dir b s hkl, dot_sub_mulVec, dot_add_mulVec, dot_smul_mulVec, dot_smul_mulVec,
    dot_smul_mulVec, dot_add_mulVec, dot_dir, dot_vecMulVec, dot_vecMulVec]
  ring

/-- A linear functional of `M - M²` along a direction. -/
theorem trace_slack_dir (E : Eig M v lam) (b s : ℝ) {k l : Fin n} (hkl : k ≠ l)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (L * slackMat (M + s • dirMat v b k l)).trace = (L * slackMat M).trace +
      s * ((1 - lam k - lam l) * (L * dirMat v b k l).trace) -
      s ^ 2 * (b ^ 2 * (v k ⬝ᵥ L *ᵥ v k + v l ⬝ᵥ L *ᵥ v l)) := by
  rw [E.slack_dir b s hkl]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, trace_mul_rank, smul_eq_mul]
  ring

/-- A direction has trace zero. -/
theorem trace_dir (E : Eig M v lam) (b : ℝ) {k l : Fin n} (hkl : k ≠ l) :
    (dirMat v b k l).trace = 0 := by
  rw [dirMat, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec,
    E.orth, E.orth, ite_eq_right hkl, ite_eq_right hkl.symm]
  simp

/-- The trace of `M - M²` along a direction. -/
theorem trace_slack_dir_one (E : Eig M v lam) (b s : ℝ) {k l : Fin n} (hkl : k ≠ l) :
    (slackMat (M + s • dirMat v b k l)).trace = (slackMat M).trace - s ^ 2 * (b ^ 2 * 2) := by
  have h := E.trace_slack_dir b s hkl 1
  simp only [one_mul, Matrix.one_mulVec, E.trace_dir b hkl, E.orth, ite_true] at h
  rw [h]
  ring

end Eig

/-- A form with two crossed terms is nonnegative. -/
theorem sum_add_cross_nonneg (w a : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) {k l : Fin n} (hkl : k ≠ l)
    {c : ℝ} (hc : c ^ 2 ≤ w k * w l) : 0 ≤ ∑ j, w j * (a j * a j) + c * (2 * (a k * a l)) := by
  have h1 : w k * (a k * a k) + w l * (a l * a l) ≤ ∑ j, w j * (a j * a j) := by
    rw [← Finset.sum_pair (f := fun j => w j * (a j * a j)) hkl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      mul_nonneg (hw j) (mul_self_nonneg _)
  have h2 : |c * (2 * (a k * a l))| ≤ w k * (a k * a k) + w l * (a l * a l) := by
    have hk := mul_nonneg (hw k) (mul_self_nonneg (a k))
    have hl := mul_nonneg (hw l) (mul_self_nonneg (a l))
    refine abs_le_of_sq_le_sq ?_ (add_nonneg hk hl)
    have h3 := mul_le_mul_of_nonneg_right hc (sq_nonneg (a k * a l))
    nlinarith [sq_nonneg (w k * (a k * a k) - w l * (a l * a l))]
  linarith [(abs_le.mp h2).1]

namespace Eig

variable {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin n → ℝ} {lam : Fin n → ℝ}

/-- The eigenvalues are between zero and one. -/
theorem lam_mem (E : Eig M v lam) (h0 : M.PosSemidef) (h1 : (1 - M).PosSemidef) (k : Fin n) :
    0 ≤ lam k ∧ lam k ≤ 1 := by
  have e : v k ⬝ᵥ M *ᵥ v k = lam k := by
    rw [E.eig, dotProduct_smul, E.orth, ite_eq_left rfl, smul_eq_mul, mul_one]
  have g0 := h0.dotProduct_mulVec_nonneg (v k)
  have g1 := h1.dotProduct_mulVec_nonneg (v k)
  rw [star_trivial] at g0 g1
  rw [dot_sub_mulVec, Matrix.one_mulVec, E.orth, ite_eq_left rfl] at g1
  constructor <;> linarith

/-- **The directions are admissible.** -/
theorem posSemidef_dir (E : Eig M v lam) (h0 : M.PosSemidef) (h1 : (1 - M).PosSemidef) {b s : ℝ}
    {k l : Fin n} (hkl : k ≠ l) (hb : b ^ 2 = (lam k * (1 - lam k)) * (lam l * (1 - lam l)))
    (hs : s ^ 2 ≤ 1) :
    (M + s • dirMat v b k l).PosSemidef ∧ (1 - (M + s • dirMat v b k l)).PosSemidef := by
  have hZ : (s • dirMat v b k l).IsHermitian := by
    have h := dir_isHermitian v b k l
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, star_trivial]
  have hl := E.lam_mem h0 h1
  have a1 : (lam k * (1 - lam k)) * (lam l * (1 - lam l)) ≤ lam k * lam l := by
    have hk' : 1 - lam k ≤ 1 := by linarith [(hl k).1]
    have hl' : 1 - lam l ≤ 1 := by linarith [(hl l).1]
    exact mul_le_mul (mul_le_of_le_one_right (hl k).1 hk') (mul_le_of_le_one_right (hl l).1 hl')
      (mul_nonneg (hl l).1 (by linarith [(hl l).2])) (hl k).1
  have a2 : (lam k * (1 - lam k)) * (lam l * (1 - lam l)) ≤ (1 - lam k) * (1 - lam l) := by
    have hk' : 0 ≤ 1 - lam k := by linarith [(hl k).2]
    have hl' : 0 ≤ 1 - lam l := by linarith [(hl l).2]
    exact mul_le_mul (mul_le_of_le_one_left hk' (hl k).2) (mul_le_of_le_one_left hl' (hl l).2)
      (mul_nonneg (hl l).1 hl') hk'
  have hsb : (s * b) ^ 2 ≤ (lam k * (1 - lam k)) * (lam l * (1 - lam l)) := by
    rw [mul_pow, ← hb]
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (h0.isHermitian.add hZ) fun y => ?_
    rw [star_trivial, dot_add_mulVec, dot_smul_mulVec, dot_dir, E.dot_mulVec]
    have := sum_add_cross_nonneg lam (fun j => y ⬝ᵥ v j) (fun j => (hl j).1) hkl (hsb.trans a1)
    refine this.trans (le_of_eq ?_)
    ring
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub (h0.isHermitian.add hZ)) fun y => ?_
    rw [star_trivial, dot_sub_mulVec, dot_add_mulVec, dot_smul_mulVec, dot_dir, E.dot_mulVec,
      Matrix.one_mulVec, E.dot_self]
    have := sum_add_cross_nonneg (fun j => 1 - lam j) (fun j => y ⬝ᵥ v j)
      (fun j => by linarith [(hl j).2]) hkl (c := -(s * b)) (by rw [neg_sq]; exact hsb.trans a2)
    refine this.trans (le_of_eq ?_)
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, sq]
    ring

end Eig

/-- Cauchy-Schwarz inequality for a matrix between `0` and `1`. -/
theorem dot_mulVec_sq_le {M : Matrix (Fin n) (Fin n) ℝ} (h0 : M.PosSemidef)
    (h1 : (1 - M).PosSemidef) (y y' : Fin n → ℝ) :
    (y ⬝ᵥ M *ᵥ y') ^ 2 ≤ (y ⬝ᵥ y) * (y' ⬝ᵥ y') := by
  obtain ⟨v, lam, E⟩ := exists_eig h0.isHermitian
  have hl := E.lam_mem h0 h1
  rw [E.dot_mulVec, E.dot_self, E.dot_self]
  have h : ∑ k, lam k * ((y ⬝ᵥ v k) * (y' ⬝ᵥ v k)) =
      ∑ k, (lam k * (y ⬝ᵥ v k)) * (y' ⬝ᵥ v k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hl k).1 (hl k).2)

/-- The quadratic form of `M - M²` is between zero and the square of the length. -/
theorem dot_slack_bounds {M : Matrix (Fin n) (Fin n) ℝ} (h0 : M.PosSemidef)
    (h1 : (1 - M).PosSemidef) (y : Fin n → ℝ) :
    0 ≤ y ⬝ᵥ slackMat M *ᵥ y ∧ y ⬝ᵥ slackMat M *ᵥ y ≤ y ⬝ᵥ y := by
  obtain ⟨v, lam, E⟩ := exists_eig h0.isHermitian
  have hl := E.lam_mem h0 h1
  rw [E.dot_slack, E.dot_self, cP]
  constructor
  · exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hl k).1 (by linarith [(hl k).2])) (sq_nonneg _)
  · refine Finset.sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    nlinarith [sq_nonneg (lam k), hl k]

/-- Positivity of the trace of `L (M - M²)`. -/
theorem trace_mul_slack_nonneg {M L : Matrix (Fin n) (Fin n) ℝ} (h0 : M.PosSemidef)
    (h1 : (1 - M).PosSemidef) (hL : L.PosSemidef) : 0 ≤ (L * slackMat M).trace := by
  obtain ⟨v, lam, E⟩ := exists_eig h0.isHermitian
  have hl := E.lam_mem h0 h1
  rw [E.trace_mul_slack, cP]
  refine Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hl k).1 (by linarith [(hl k).2])) ?_
  have := hL.dotProduct_mulVec_nonneg (v k)
  rwa [star_trivial] at this

end Determinant.Rounding
