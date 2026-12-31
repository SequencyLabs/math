import Results.DiluteGas.Oscillator
import Results.DiluteGas.Taylor.Deriv
import Results.DiluteGas.Taylor.Remainder

/-! Hessian and Taylor formula of `confined` (package C8 of `notes/C/PLAN.md`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- `Tr √(H₊/2)` is the sum over the eigenvalues of the Hessian. -/
theorem zeroPoint_eq_sum {N : ℕ} {x : Pos N} (hx : Function.Injective x) :
    zeroPoint N x = ∑ k, √(max ((hessian_isHermitian hx).eigenvalues k) 0 / 2) := by
  rw [zeroPoint, (hessian_isHermitian hx).cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun k _ => by simp

/-- Each entry of the Hessian is the second derivative in two coordinate directions. -/
theorem hessian_eq_grad2 {N : ℕ} {x : Pos N} (hx : Function.Injective x)
    (p r : Fin N × Fin 3) : hessian N x p r = grad2 x (unit p) (unit r) := by
  rw [hessian, Matrix.of_apply]
  exact fderiv_fderiv_confined hx _ _

/-- The component of particle `k` of the unit vector `(i, a)`. -/
theorem unit_apply_particle {N : ℕ} (i k : Fin N) (a : Fin 3) :
    unit (i, a) k = (if k = i then (1 : ℝ) else 0) • EuclideanSpace.single a (1 : ℝ) := by
  by_cases h : k = i
  · subst h; simp [unit]
  · simp [unit, h]

/-- The `3 × 3` tensor of one pair: second derivative of `1/|v|` in the directions `a`, `b`. -/
def pairT (v : E3) (a b : Fin 3) : ℝ :=
  3 * v a * v b / ‖v‖ ^ 5 - (if a = b then 1 else 0) / ‖v‖ ^ 3

/-- The pair form on multiples of coordinate vectors. -/
theorem pair2_single (v : E3) (s t : ℝ) (a b : Fin 3) :
    pair2 v (s • EuclideanSpace.single a (1 : ℝ)) (t • EuclideanSpace.single b (1 : ℝ))
      = s * t * pairT v a b := by
  have h : inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
      = if a = b then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  have h' : ∀ c, inner ℝ v (EuclideanSpace.single c (1 : ℝ)) = v c := fun c => by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [pair2, pairT, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, h, h', h']
  ring

/-- Coefficient of the particle `i` in the difference `k - l`. -/
def chi {N : ℕ} (i k l : Fin N) : ℝ := (if k = i then 1 else 0) - (if l = i then 1 else 0)

/-- The entries of the Hessian as a sum over pairs. -/
theorem hessian_formula {N : ℕ} {x : Pos N} (hx : Function.Injective x) (i j : Fin N)
    (a b : Fin 3) :
    hessian N x (i, a) (j, b)
      = (∑ k : Fin N, ∑ l : Fin N with k < l, chi i k l * chi j k l * pairT (x k - x l) a b)
        + 2 * Real.pi / 3 * ∑ k : Fin N,
          2 * ((if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0)
            * (if a = b then 1 else 0)) := by
  rw [hessian_eq_grad2 hx, grad2]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [unit_apply_particle, ← sub_smul]
    exact pair2_single _ _ _ _ _
  · refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [unit_apply_particle, unit_apply_particle, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp

/-- Each `3 × 3` block of the Hessian is symmetric. -/
theorem hessian_symm {N : ℕ} {x : Pos N} (hx : Function.Injective x) (i j : Fin N) (a b : Fin 3) :
    hessian N x (i, a) (j, b) = hessian N x (i, b) (j, a) := by
  have hT : ∀ v, pairT v a b = pairT v b a := fun v => by
    simp only [pairT, eq_comm (a := a)]
    ring
  simp only [hessian_formula hx, hT, eq_comm (a := a)]

/-- The pair tensor has trace zero. -/
theorem sum_pairT (v : E3) : ∑ a, pairT v a a = 0 := by
  by_cases hv : v = 0
  · simp [pairT, hv]
  have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h : ∑ a, v a * v a = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ => (sq _).symm
  have e : ∀ a, pairT v a a = 3 / ‖v‖ ^ 5 * (v a * v a) - 1 / ‖v‖ ^ 3 := fun a => by
    rw [pairT, ite_eq_left rfl]
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- The trace over the coordinates of each block of the Hessian. -/
theorem sum_hessian {N : ℕ} {x : Pos N} (hx : Function.Injective x) (i j : Fin N) :
    ∑ a, hessian N x (i, a) (j, a) = if i = j then 4 * Real.pi else 0 := by
  have h1 : ∑ a : Fin 3, ∑ k : Fin N, ∑ l : Fin N with k < l,
      chi i k l * chi j k l * pairT (x k - x l) a a = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.mul_sum, sum_pairT, mul_zero]
  have h2 : ∑ k : Fin N, 2 * ((if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) * 1)
      = if i = j then 2 else 0 := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    by_cases h : i = j <;> simp [h]
  simp only [hessian_formula hx, Finset.sum_add_distrib, h1, ite_true, h2, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs <;> ring

/-- The trace of the Hessian is `4πN`. -/
theorem trace_hessian {N : ℕ} {x : Pos N} (hx : Function.Injective x) :
    (hessian N x).trace = 4 * Real.pi * N := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, sum_hessian hx, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A configuration is the sum of its coordinates times the unit vectors. -/
theorem sum_smul_unit {N : ℕ} (u : Pos N) : ∑ p : Fin N × Fin 3, u p.1 p.2 • unit p = u := by
  have h : ∀ v : E3, ∑ a, v a • EuclideanSpace.single a (1 : ℝ) = v := fun v => by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have e : ∀ i : Fin N, ∑ a, u i a • unit (i, a) = Pi.single i (u i) := fun i => by
    conv_rhs => rw [← h (u i)]
    funext k
    by_cases hk : k = i
    · subst hk; simp [unit]
    · simp [unit, hk]
  simp only [Fintype.sum_prod_type, e]
  exact Finset.univ_sum_single u

/-- The quadratic form of the Hessian is the second derivative of `confined`. -/
theorem quad_hessian {N : ℕ} {X : Pos N} (hX : Function.Injective X) (u : Pos N) :
    quad (hessian N X) u = grad2 X u u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (confined N)) X :=
    ((confined_contDiffAt hX).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set B := fderiv ℝ (fderiv ℝ (confined N)) X with hB
  have e : ∀ h k, grad2 X h k = B h k := fun h k => by
    rw [← fderiv_fderiv_confined hX, fderiv_clm_apply hd (differentiableAt_const _)]
    simp [hB]
  rw [e]
  conv_rhs => rw [← sum_smul_unit u]
  simp only [quad, hessian_eq_grad2 hX, e, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring

/-- Second-order Taylor formula of one pair term; this is the definition of `pairRem`. -/
theorem one_div_norm_add (v z : E3) :
    1 / ‖v + z‖ = 1 / ‖v‖ + pair1 v z + pair2 v z z / 2 + pairRem v z := by
  rw [pairRem, pair1, pair2, real_inner_self_eq_norm_sq]
  ring

/-- Taylor formula of `confined` with the pair remainders. -/
theorem confined_taylor {N : ℕ} {X : Pos N} (hX : Function.Injective X) :
    ∃ L : Pos N →ₗ[ℝ] ℝ, ∀ u, confined N (X + u) = confined N X + L u + quad (hessian N X) u / 2
      + ∑ i : Fin N, ∑ j : Fin N with i < j, pairRem (X i - X j) (u i - u j) := by
  refine ⟨(fderiv ℝ (confined N) X).toLinearMap, fun u => ?_⟩
  have hp : ∀ i j : Fin N, 1 / ‖(X + u) i - (X + u) j‖
      = 1 / ‖X i - X j‖ + pair1 (X i - X j) (u i - u j)
        + pair2 (X i - X j) (u i - u j) (u i - u j) / 2 + pairRem (X i - X j) (u i - u j) := by
    intro i j
    rw [← one_div_norm_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  have hs : ∀ i : Fin N, ‖(X + u) i‖ ^ 2
      = ‖X i‖ ^ 2 + 2 * inner ℝ (X i) (u i) + inner ℝ (u i) (u i) := fun i => by
    rw [Pi.add_apply, norm_add_sq_real, real_inner_self_eq_norm_sq]
  rw [ContinuousLinearMap.coe_coe, fderiv_confined hX, quad_hessian hX]
  simp only [confined, grad1, grad2, hp, hs, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  ring

/-- Near part of the pair remainder. -/
theorem abs_pairRem_le {v z : E3} (hv : v ≠ 0) (h : ‖z‖ ≤ ‖v‖ / 2) :
    |pairRem v z| ≤ 64 * ‖z‖ ^ 3 / ‖v‖ ^ 4 := by
  refine (abs_pairRem_le_six hv h).trans ?_
  gcongr
  norm_num

/-- Far part of the pair remainder. -/
theorem abs_pairRem_le' {v z : E3} (hv : v ≠ 0) (h : ‖v‖ / 2 < ‖z‖) :
    |pairRem v z| ≤ 1 / ‖v + z‖ + 14 * ‖z‖ ^ 3 / ‖v‖ ^ 4 :=
  abs_pairRem_le_far hv h

end Results.DiluteGas
