import Results.Wall.MakePair.Geom

/-! Package A39: the Coulomb potential in the pair coordinates. -/

set_option autoImplicit false

open MeasureTheory
open D69N (E3 Pos Molecule coulomb nuclearRepulsion)

noncomputable section

namespace Results.Wall.MakePairAux

/-- The sum over pairs, the pairs with the first index separately. -/
theorem sum_lt_succ {m : ℕ} (F : Fin (m + 1) → Fin (m + 1) → ℝ) :
    ∑ j, ∑ k with j < k, F j k
      = (∑ k : Fin m, F 0 k.succ) + ∑ j : Fin m, ∑ k with j < k, F j.succ k.succ := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [Fin.succ_pos]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_lt_succ_iff]

/-- `coulomb (n+2) = |x|⁻¹ + W(x; c, y) + coulomb n (y)`. -/
theorem coulomb_pair (mol : Molecule) {n : ℕ} (z : Pos (n + 2)) :
    coulomb mol (n + 2) (toPair z)
      = cou (z 0) + wpot mol (z 0) (z 1) (spec z) + coulomb mol n (spec z) := by
  have hnp : ∀ x : E3, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x - mol.pos m‖ = npot cou mol x :=
    fun x => Finset.sum_congr rfl fun m _ => by rw [cou, mul_one_div]
  have e0 : toPair z 0 = z 1 + (1 / 2 : ℝ) • z 0 := rfl
  have e1 : toPair z (Fin.succ 0) = z 1 - (1 / 2 : ℝ) • z 0 := rfl
  have e2 : ∀ a : Fin n, toPair z a.succ.succ = spec z a := fun _ => rfl
  have e01 : 1 / ‖(z 1 + (1 / 2 : ℝ) • z 0) - (z 1 - (1 / 2 : ℝ) • z 0)‖ = cou (z 0) := by
    have : (z 1 + (1 / 2 : ℝ) • z 0) - (z 1 - (1 / 2 : ℝ) • z 0) = z 0 := by module
    rw [this, cou]
  unfold coulomb wpot
  rw [sum_lt_succ (m := n + 1), sum_lt_succ (m := n)]
  rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
  rw [Fin.sum_univ_succ (n := n) (f := fun k => 1 / ‖toPair z 0 - toPair z k.succ‖)]
  simp only [e0, e1, e2, hnp, e01]
  have hc : ∀ (x : E3), ∑ a, 1 / ‖x - spec z a‖ = ∑ a, cou (x - spec z a) := fun _ => rfl
  simp only [hc, Finset.sum_add_distrib]
  ring

end Results.Wall.MakePairAux
