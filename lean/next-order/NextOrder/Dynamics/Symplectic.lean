module

public import NextOrder.Defs

/-!
# Linear symplectic algebra on `ℝ^{2d}`

`omega` (in `NextOrder/Defs.lean`) is the symplectic form.  `normalForm` is the linear algebra of
Lemma 4.2, `loops_algebra` that of Lemma 4.1.  `gaussDet_ne_zero`: `det(A+iB) ≠ 0` for symplectic
maps.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ}

/-! ## linear symplectic algebra -/

lemma omega_smul_add (a b : ℝ) (u u' v : Phase d) :
    omega (a • u + b • u') v = a * omega u v + b * omega u' v := by
  simp [omega, inner_add_left, inner_smul_left]; ring
lemma omega_antisymm (u v : Phase d) : omega u v = - omega v u := by
  simp [omega, real_inner_comm]
lemma omega_self (u : Phase d) : omega u u = 0 := by have := omega_antisymm u u; linarith
lemma omega_add_left (u u' v : Phase d) : omega (u + u') v = omega u v + omega u' v := by
  simpa using omega_smul_add 1 1 u u' v
lemma omega_smul_left (a : ℝ) (u v : Phase d) : omega (a • u) v = a * omega u v := by
  simpa using omega_smul_add a 0 u 0 v
lemma omega_add_right (u v v' : Phase d) : omega u (v + v') = omega u v + omega u v' := by
  rw [omega_antisymm, omega_add_left, omega_antisymm v, omega_antisymm v']; ring
lemma omega_smul_right (a : ℝ) (u v : Phase d) : omega u (a • v) = a * omega u v := by
  rw [omega_antisymm, omega_smul_left, omega_antisymm v]; ring
lemma eq_zero_of_omega {u : Phase d} (h : ∀ v, omega u v = 0) : u = 0 := by
  have h1 := h (-u.2, u.1)
  simp only [omega, inner_neg_right, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖u.1‖ = 0 := by nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖]
  have h3 : ‖u.2‖ = 0 := by nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖]
  exact Prod.ext (norm_eq_zero.1 h2) (norm_eq_zero.1 h3)

/-- `M v = v + Ω(Y,v) X + Ω(X,v) Y`: normal form of the return map. `X` is the vector field,
    `m = dϑ`. -/
theorem normalForm {M : Phase d →L[ℝ] Phase d} (hM : IsSympl M) {X : Phase d} (hX : X ≠ 0) (hMX :
    M X = X)
    (m : Phase d →L[ℝ] ℝ) (h : ∀ v, omega X v = 0 → M v = v - m v • X) :
    ∃ Y, omega X Y = 0 ∧ ∀ v, M v = v + omega Y v • X + omega X v • Y := by
  obtain ⟨w, hw⟩ : ∃ w, omega X w = 1 := by
    by_contra hcon
    refine hX (eq_zero_of_omega fun v => ?_)
    by_contra hv
    exact hcon ⟨(omega X v)⁻¹ • v, by rw [omega_smul_right, inv_mul_cancel₀ hv]⟩
  set u := M w - w with hu
  have hMw : M w = w + u := by rw [hu]; abel
  have hXu : omega X u = 0 := by
    have h1 := hM X w
    rw [hMX, hMw, omega_add_right] at h1; linarith
  have huv : ∀ v, omega X v = 0 → omega u v = - m v := by
    intro v hv
    have h1 := hM w v
    rw [h v hv, hMw, sub_eq_add_neg, ← neg_smul, omega_add_right, omega_smul_right, omega_add_left,
        omega_add_left,
      omega_antisymm w X, hw, omega_antisymm u X, hXu] at h1
    linarith
  refine ⟨u - (omega u w / 2) • X, ?_, fun v => ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul, omega_add_right, omega_smul_right, omega_self, hXu]; ring
  · set a := omega X v with ha
    have hv' : omega X (v - a • w) = 0 := by
      rw [sub_eq_add_neg, ← neg_smul, omega_add_right, omega_smul_right, hw]; linarith
    have h1 := h _ hv'
    have h2 := huv _ hv'
    have h3 : M v = M (v - a • w) + a • M w := by rw [← map_smul, ← map_add]; congr 1; abel
    have h4 : omega u (v - a • w) = omega u v - a * omega u w := by
      rw [sub_eq_add_neg, ← neg_smul, omega_add_right, omega_smul_right]; ring
    have h5 : m (v - a • w) = - (omega u v - a * omega u w) := by linarith
    have h6 : omega (u - (omega u w / 2) • X) v = omega u v - omega u w / 2 * a := by
      rw [sub_eq_add_neg, ← neg_smul, omega_add_left, omega_smul_left]; ring
    rw [h3, h1, h5, hMw, h6]
    module

/-- the straight path from `1` to a unipotent symplectic map consists of symplectic maps -/
theorem isSympl_line {M : Phase d →L[ℝ] Phase d} (hM : IsSympl M) (hN : ∀ v, M (M v - v) = M v - v)
    (s : ℝ) :
    IsSympl (1 + s • (M - 1)) := by
  -- `N = M - 1`, `N² = 0`
  have h1 : ∀ u v, omega (M u - u) v + omega u (M v - v) + omega (M u - u) (M v - v) = 0 := by
    intro u v
    have := hM u v
    have e1 : M u = u + (M u - u) := by abel
    have e2 : M v = v + (M v - v) := by abel
    rw [e1, e2, omega_add_left, omega_add_right, omega_add_right] at this
    linarith
  have h2 : ∀ u v, omega (M u - u) (M v - v) = 0 := by
    intro u v
    have h3 := h1 (M u - u) v
    rw [hN u, sub_self] at h3
    have h0 : ∀ w : Phase d, omega 0 w = 0 := fun w => by simp [omega]
    rw [h0, h0] at h3; linarith
  intro u v
  have e : ∀ u, (1 + s • (M - 1)) u = u + s • (M u - u) := fun u => by simp
  rw [e, e, omega_add_left, omega_add_right, omega_add_right, omega_smul_left, omega_smul_left,
      omega_smul_right,
    omega_smul_right, h2]
  have := h1 u v
  rw [h2] at this
  linear_combination s * this

/-- `det(A+iB) ≠ 0` for a symplectic map `(A B; C D)`. -/
theorem gaussDet_ne_zero {M : Phase d →L[ℝ] Phase d} (hM : IsSympl M) : gaussDet M ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let a : Pos d := WithLp.toLp 2 fun j => (c j).re
  let b : Pos d := WithLp.toLp 2 fun j => (c j).im
  have hdecomp : ∀ x y : Pos d, (M (x, y)).1 = ∑ j, (x j • (M (EuclideanSpace.single j 1, 0)).1 + y
      j • (M (0, EuclideanSpace.single j 1)).1) := by
    intro x y
    have hx : ∀ x : Pos d, x = ∑ j, x j • (EuclideanSpace.single j (1 : ℝ) : Pos d) := fun x => by
      simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
    have h1 : ((x, y) : Phase d) = ∑ j, (x j • ((EuclideanSpace.single j (1 : ℝ) : Pos d),
        (0 : Pos d)) + y j • ((0 : Pos d), (EuclideanSpace.single j (1 : ℝ) : Pos d))) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]; exact hx x
      · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]; exact hx y
    rw [h1, map_sum, Prod.fst_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul]; rfl
  have key : (M (a, -b)).1 = 0 ∧ (M (b, a)).1 = 0 := by
    constructor <;> ext i <;> have h1 := congrFun hc0 i <;>
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    · have h2 := congrArg Complex.re h1
      rw [hdecomp]
      simp [Complex.re_sum] at h2
      simp [a, b]
      rw [← h2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    · have h2 := congrArg Complex.im h1
      rw [hdecomp]
      simp [Complex.im_sum] at h2
      simp [a, b]
      rw [← h2]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have h1 := hM (a, -b) (b, a)
  simp only [omega, key.1, key.2, inner_zero_left, inner_zero_right, inner_neg_left,
      real_inner_self_eq_norm_sq] at h1
  have h2 : ‖a‖ = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  have h3 : ‖b‖ = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  refine hc ?_
  ext j
  exact Complex.ext (by simpa [a] using congrArg (fun x : Pos d => x j) (norm_eq_zero.1 h2))
    (by simpa [b] using congrArg (fun x : Pos d => x j) (norm_eq_zero.1 h3))

/-- linear algebra of Lemma 4.1 -/
theorem loops_algebra {p Ξ G : Pos d} (hp : p ≠ 0) (P Q : Phase d →L[ℝ] Phase d)
    (hP1 : ∀ w, (P w).1 = w.1) (hPs : ∀ a : Phase d, omega ((2 : ℝ) • p, G) a = 0 → ∃ w, P w = a)
    (hQ : ∀ w w', omega (Q w) (Q w') = omega (P w) (P w')) (hQ1 : ∀ w, (Q w).1 = w.1)
    (hE : ∀ w, 2 * inner ℝ Ξ (Q w).2 = (inner ℝ G (Q w).1 : ℝ)) (hn : ‖Ξ‖ = ‖p‖) : Ξ = p ∨ Ξ = -p :=
        by
  have key : ∀ π : Pos d, inner ℝ p π = (0 : ℝ) → inner ℝ Ξ π = (0 : ℝ) := by
    intro π hπ
    obtain ⟨w, hw⟩ := hPs (0, π) (by simp [omega, inner_smul_left, hπ])
    have hw1 : w.1 = 0 := by rw [← hP1, hw]
    have h2 : (Q w).2 = π := by
      refine ext_inner_right ℝ fun ξ => ?_
      have h3 := hQ w (ξ, 0)
      rw [hw] at h3
      simp only [omega, hQ1, hw1, inner_zero_left, hP1] at h3
      linarith
    have h4 := hE w
    rw [h2, hQ1, hw1, inner_zero_right] at h4
    linarith
  have hp2 : (inner ℝ p p : ℝ) ≠ 0 := by simpa using hp
  set κ : ℝ := inner ℝ p Ξ / inner ℝ p p with hκ
  have h5 := key (Ξ - κ • p)
      (by rw [inner_sub_right, inner_smul_right, hκ, div_mul_cancel₀ _ hp2, sub_self])
  have h6 : Ξ = κ • p := by
    have h7 : (inner ℝ (Ξ - κ • p) (Ξ - κ • p) : ℝ) = 0 := by
      rw [inner_sub_left, h5, inner_smul_left, inner_sub_right, inner_smul_right, hκ]
      simp only [conj_trivial, zero_sub, neg_eq_zero, mul_eq_zero]
      right; rw [div_mul_cancel₀ _ hp2, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h7)
  have h8 : |κ| = 1 := by
    have h9 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
    rw [h6, norm_smul, Real.norm_eq_abs] at hn
    exact mul_right_cancel₀ h9 (by rw [hn, one_mul])
  rcases (abs_eq zero_le_one).1 h8 with h | h
  · left; rw [h6, h, one_smul]
  · right; rw [h6, h, neg_one_smul]

/-- A symplectic map has determinant `1`. -/
theorem det_eq_one_of_isSympl {M : Phase d →L[ℝ] Phase d} (hM : IsSympl M) : M.det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A := LinearMap.toMatrix (b.prod b) (b.prod b) (M : Phase d →ₗ[ℝ] Phase d)
  have hA : A ∈ Matrix.symplecticGroup (Fin d) ℝ := by
    rw [SymplecticGroup.mem_iff']
    have hJ : ∀ u v : Phase d, omega u v = - dotProduct ((b.prod b).repr u)
        (Matrix.mulVec (Matrix.J (Fin d) ℝ) ((b.prod b).repr v)) := by
      intro u v
      simp [omega, Matrix.J, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁, PiLp.inner_apply,
          b, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]
      ring
    have hcol : ∀ i, (fun k => A k i) = (b.prod b).repr (M ((b.prod b) i)) := by
      intro i; funext k; simp [A, LinearMap.toMatrix_apply]
    have hent : ∀ (B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) i j,
        (B.transpose * Matrix.J (Fin d) ℝ * B) i j =
        dotProduct (fun k => B k i) (Matrix.mulVec (Matrix.J (Fin d) ℝ) (fun k => B k j)) := by
      intro B i j
      rw [Matrix.mul_assoc]; rfl
    ext i j
    rw [hent, hcol, hcol]
    have h1 := hJ (M ((b.prod b) i)) (M ((b.prod b) j))
    have h2 := hJ ((b.prod b) i) ((b.prod b) j)
    rw [hM, h2] at h1
    have h3 := neg_injective h1
    rw [← h3]
    have hone : ∀ i, ((b.prod b).repr ((b.prod b) i) : (Fin d ⊕ Fin d) → ℝ) = fun k => (1 :
        Matrix _ _ ℝ) k i := by
      intro i; funext k
      rw [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    rw [hone, hone, ← hent]; simp
  have := SymplecticGroup.det_eq_one hA
  rw [← this]
  exact (LinearMap.det_toMatrix _ _).symm

end NextOrder.Dyn
