import Results.Exchange.SlabSize.Geometry

/-! (9.2) and the table of section 9.1 (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- (9.2), and one inequality per electron (the table of section 9.1).  `p ≠ q` move. -/
theorem slab_table {C : Fin n → E3} {a : ℝ} (ha : 8 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) (x : Pos n) :
    (|slab C a p q x| ≤ 2 → a - 2 ≤ ‖x p - C q‖ + ‖x q - C p‖) ∧
    -2 * (a + ‖x p - C q‖) + (‖x p - C p‖ - ‖x p - C q‖) ≤ -a - 2 * ‖x p - C q‖ ∧
    ∀ k, k ≠ p → k ≠ q → -2 * (a + ‖x p - C k‖) + (‖x p - C p‖ - ‖x p - C q‖)
      ≤ -(3 / 2) * a - ‖x p - C k‖ := by
  have a0 : 0 < a := by linarith
  have pq : ‖C p - C q‖ = a := hC p q hpq
  have t1 : ‖x p - C p‖ ≤ ‖x p - C q‖ + a := by
    have h := norm_sub_le_norm_sub_add_norm_sub (x p) (C q) (C p)
    rw [norm_sub_rev (C q), pq] at h
    exact h
  refine ⟨fun hs => ?_, by linarith, fun k kp kq => ?_⟩
  · rw [Slab.slab_eq] at hs
    have h1 := Slab.norm_Q a0 hC hpq (x p)
    have h2 := Slab.norm_P a0 hC hpq (x q)
    have b1 : a - Slab.lon C a p q (x p) ≤ ‖x p - C q‖ := by
      rw [h1]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have b2 : Slab.lon C a p q (x q) ≤ ‖x q - C p‖ := by
      rw [h2]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have := (abs_le.1 hs).1
    linarith
  · have pk : ‖C k - C p‖ = a := hC k p kp
    have qk : ‖C q - C k‖ = a := hC q k kq.symm
    have t2 : ‖x p - C p‖ ≤ ‖x p - C k‖ + a := by
      have h := norm_sub_le_norm_sub_add_norm_sub (x p) (C k) (C p)
      rwa [pk] at h
    have t3 : a ≤ ‖x p - C q‖ + ‖x p - C k‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (C q) (x p) (C k)
      rw [norm_sub_rev (C q) (x p), qk] at h
      exact h
    linarith

end Results.Exchange
