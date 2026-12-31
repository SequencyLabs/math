/-
D69N formalization, foundations: the energy is bounded below by an explicit constant (sanity
target `S2`).  Everything in this file is proved.
-/
module

public import D69N.Foundations.CoulombWeak
public import D69N.Foundations.StateOps

/-!
# Boundedness from below

For `κ > 0` and `g ≥ 0`, every `N` and every system of nuclei `(Y, Z)`, with `|Z|` the total
charge, every state `Φ` of the form domain satisfies

`⟨Φ, (κ ∑ⱼ (−Δⱼ) + g I_N(Y,Z)) Φ⟩ ≥ − N (g |Z|)² / (4κ) · ⟨Φ, Φ⟩`

(`energy_lower_bound`), hence the energies of the normalized states are bounded below
(`S2_holds : S2`).  The nuclei need not be distinct.

## Method

Summing the Coulomb uncertainty inequality of `D69N/Foundations/CoulombWeak.lean` over the spin
configurations (Cauchy–Schwarz) gives `⟨1/|x_j − y|⟩ ≤ ‖Φ‖ ‖∇_j Φ‖` for every centre `y`
(`H1State.attraction_le`).  The two repulsions are nonnegative
(`energy_ge_kinetic_sub_attraction`), so with `n = ⟨Φ,Φ⟩` and `t_j = ‖∇_j Φ‖`

`⟨Φ, H Φ⟩ ≥ ∑ⱼ (κ t_j² − g |Z| √n t_j) ≥ − ∑ⱼ (g |Z|)² n / (4κ)`,

by completing the square.  For `N = 1` and one nucleus the bound is attained
(`D69N/Foundations/Hydrogen.lean`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## Attraction and repulsion of a state -/

/-- Attraction of electron `j` to a point, for a state: `⟨1/|x_j - y|⟩ ≤ ‖Φ‖ ‖∇_j Φ‖`. -/
theorem H1State.attraction_le {N : ℕ} (Φ : H1State N) (j : Fin N) (y : E3) :
    Φ.attraction j y ≤ Real.sqrt Φ.normSq * Real.sqrt (Φ.kineticOf j) :=
  (Finset.sum_le_sum fun s _ => Φ.integral_norm_sq_div_le s j y).trans
    (Real.sum_sqrt_mul_sqrt_le _ (fun _ => integral_nonneg fun _ => sq_nonneg _)
      fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

/-- Repulsion of two distinct electrons, for a state: `⟨1/|x_j - x_k|⟩ ≤ ‖Φ‖ ‖∇_j Φ‖`. -/
theorem H1State.repulsion_le {N : ℕ} (Φ : H1State N) (j k : Fin N) (hjk : j ≠ k) :
    Φ.repulsion j k ≤ Real.sqrt Φ.normSq * Real.sqrt (Φ.kineticOf j) :=
  (Finset.sum_le_sum fun s _ => Φ.integral_norm_sq_div_pair_le s j k hjk).trans
    (Real.sum_sqrt_mul_sqrt_le _ (fun _ => integral_nonneg fun _ => sq_nonneg _)
      fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

/-- Attraction of electron `j` to all the nuclei: `⟨∑ₘ z_m/|x_j - y_m|⟩ ≤ |Z| ‖Φ‖ ‖∇_j Φ‖`, with
`|Z|` the total charge. -/
theorem H1State.sum_charge_mul_attraction_le {N : ℕ} (mol : Molecule) (Φ : H1State N)
    (j : Fin N) :
    ∑ m : Fin mol.M, (mol.charge m : ℝ) * Φ.attraction j (mol.pos m)
      ≤ (mol.totalCharge : ℝ) * (Real.sqrt Φ.normSq * Real.sqrt (Φ.kineticOf j)) := by
  rw [Molecule.totalCharge, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left (Φ.attraction_le j _) (Nat.cast_nonneg _)

/-! ## The lower bound -/

/-- Completing the square: `κ t² − b r t ≥ − b² r² / (4κ)` for `κ > 0`. -/
theorem neg_sq_div_mul_le {κ : ℝ} (hκ : 0 < κ) (b r t : ℝ) :
    -(b ^ 2 / (4 * κ)) * r ^ 2 ≤ κ * t ^ 2 - b * (r * t) := by
  have h : κ * t ^ 2 - b * (r * t) - -(b ^ 2 / (4 * κ)) * r ^ 2
      = κ * (t - b * r / (2 * κ)) ^ 2 := by
    field_simp
    ring
  linarith [mul_nonneg hκ.le (sq_nonneg (t - b * r / (2 * κ)))]

/-- Explicit lower bound: each electron costs at most `(g Z)² / (4 κ)`. -/
theorem energy_lower_bound {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {N : ℕ} (mol : Molecule)
    (Φ : H1State N) :
    -((N : ℝ) * (g * (mol.totalCharge : ℝ)) ^ 2 / (4 * κ)) * Φ.normSq ≤ energy κ g mol Φ := by
  refine le_trans ?_ (energy_ge_kinetic_sub_attraction hg mol Φ)
  have hj : ∀ j : Fin N, -((g * (mol.totalCharge : ℝ)) ^ 2 / (4 * κ)) * Φ.normSq
      ≤ κ * Φ.kineticOf j
        - g * ∑ m : Fin mol.M, (mol.charge m : ℝ) * Φ.attraction j (mol.pos m) := fun j => by
    have h1 := neg_sq_div_mul_le hκ (g * (mol.totalCharge : ℝ)) (Real.sqrt Φ.normSq)
      (Real.sqrt (Φ.kineticOf j))
    rw [Real.sq_sqrt Φ.normSq_nonneg, Real.sq_sqrt (Φ.kineticOf_nonneg j)] at h1
    linarith [mul_le_mul_of_nonneg_left (Φ.sum_charge_mul_attraction_le mol j) hg]
  calc -((N : ℝ) * (g * (mol.totalCharge : ℝ)) ^ 2 / (4 * κ)) * Φ.normSq
      = ∑ _j : Fin N, -((g * (mol.totalCharge : ℝ)) ^ 2 / (4 * κ)) * Φ.normSq := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ j : Fin N, (κ * Φ.kineticOf j
          - g * ∑ m : Fin mol.M, (mol.charge m : ℝ) * Φ.attraction j (mol.pos m)) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = κ * Φ.kinetic - g * ∑ j : Fin N, ∑ m : Fin mol.M,
          (mol.charge m : ℝ) * Φ.attraction j (mol.pos m) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Φ.kinetic_eq_sum]

/-- **Sanity target S2**: for `κ > 0` and `g ≥ 0` the energies of the normalized states are bounded
below, for every electron number and every system of nuclei. -/
theorem S2_holds : S2 := fun _ _ hκ hg _ mol =>
  bddBelow_energySet_of_forall fun Φ => energy_lower_bound hκ hg mol Φ

/-- Lower bound for the ground state energy, `E_N(Y,Z) ≥ − N (g |Z|)² / (4κ)`, provided that there
is a normalized `N`-electron state. -/
theorem groundEnergy_lower_bound {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) {N : ℕ} (mol : Molecule)
    (hne : (energySet κ g N mol).Nonempty) :
    -((N : ℝ) * (g * (mol.totalCharge : ℝ)) ^ 2 / (4 * κ)) ≤ groundEnergy κ g N mol :=
  le_groundEnergy hne fun Φ hΦ => by
    simpa only [hΦ, mul_one] using energy_lower_bound hκ hg mol Φ

end D69N
