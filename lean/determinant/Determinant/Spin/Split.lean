/-
A density `ρ` of mass `N`, distributed over `q` spin states.
-/
module

public import Determinant.Few.Scale
public import Determinant.Spin.Combine
public import Determinant.Spin.Count

/-!
# The spin step

Let `ρ` be admissible with mass `N` and let `n_j = spinCount q N j`.  The densities `(n_j/N) ρ` are
admissible with mass `n_j` (`integral_part`), and for `d ≥ 2`

`∑_j B 1 ((n_j/N) ρ) ≤ (1 + (2/d) (q/N)²) B q ρ` (`sum_B_part_le`).

`exists_slater_of_parts` puts determinants for these densities into the spin components; the
energies add up.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

variable {d q N : ℕ} {ρ : Rd d → ℝ}

/-- The mass of `(n/N) ρ` is `n`. -/
theorem integral_part (hN : 1 ≤ N) (hm : ∫ x, ρ x = N) (n : ℕ) :
    ∫ x, (n : ℝ) / N * ρ x = n := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [integral_const_mul, hm, div_mul_cancel₀ _ hN0]

/-- The fractions `n_j/N` add up to one. -/
theorem sum_spinCount_div (hq : 1 ≤ q) (hN : 1 ≤ N) : ∑ j, (spinCount q N j : ℝ) / N = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_div, div_eq_one_iff_eq hN0]
  exact_mod_cast sum_spinCount hq N

/-- **The semiclassical terms of the parts**, with an error of second order in `q/N`. -/
theorem sum_B_part_le (hd : 2 ≤ d) (hq : 1 ≤ q) (hN : 1 ≤ N) (h0 : ∀ x, 0 ≤ ρ x) :
    ∑ j, B 1 (fun x => (spinCount q N j : ℝ) / N * ρ x) ≤
      (1 + 2 / d * ((q : ℝ) / N) ^ 2) * B q ρ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : (1 : ℝ) ≤ 1 + 2 / d := by linarith [show (0 : ℝ) ≤ 2 / d by positivity]
  have hp2 : (1 : ℝ) + 2 / d ≤ 2 := by
    linarith [(div_le_one (by positivity : (0 : ℝ) < d)).2 hd2]
  have hB := B_nonneg 1 h0
  calc _ = (∑ j, ((spinCount q N j : ℝ) / N) ^ (1 + (2 : ℝ) / d)) * B 1 ρ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => B_const_mul 1 h0 (by positivity)
    _ ≤ ((q : ℝ) ^ (1 - (1 + (2 : ℝ) / d)) *
          (1 + (1 + (2 : ℝ) / d - 1) * ((q : ℝ) / N) ^ 2)) * B 1 ρ := by
        gcongr
        exact sum_spinCount_rpow_le hq hN hp1 hp2
    _ = _ := by
        rw [B_eq_rpow_mul q ρ, show 1 - (1 + (2 : ℝ) / d) = -(2 : ℝ) / d by ring]
        ring

/-- **The spin step.**  If every density `(n_j/N) ρ` with `n_j ≥ 1` belongs to a Slater determinant
with one spin state and energy at most `E j`, then `ρ` belongs to a Slater determinant with `q`
spin states and energy at most `∑ E j`. -/
theorem exists_slater_of_parts (hq : 1 ≤ q) (hN : 1 ≤ N) (E : Fin q → ℝ≥0∞)
    (h : ∀ j, 1 ≤ spinCount q N j →
      ∃ ψ : Fin (spinCount q N j) → Lp (Cq 1) 2 (volume : Measure (Rd d)),
        IsSlater ψ (fun x => (spinCount q N j : ℝ) / N * ρ x) ∧ slaterKinetic ψ ≤ E j) :
    ∃ Ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)),
      IsSlater Ψ ρ ∧ slaterKinetic Ψ ≤ ∑ j, E j := by
  have h1 (j : Fin q) : ∃ ψ : Fin (spinCount q N j) → Lp (Cq 1) 2 (volume : Measure (Rd d)),
      IsSlater ψ (fun x => (spinCount q N j : ℝ) / N * ρ x) ∧ slaterKinetic ψ ≤ E j := by
    rcases Nat.eq_zero_or_pos (spinCount q N j) with h2 | h2
    · rw [h2]
      have h3 := isSlater_zero (d := d) (q := 1) fun i => i.elim0
      exact ⟨fun i => i.elim0, by simpa using h3.1, h3.2.trans_le bot_le⟩
    · exact h j h2
  choose ψ h2 h3 using h1
  obtain ⟨Ψ, h4, h5⟩ := exists_slater_components ψ h2 (sum_spinCount hq N)
  refine ⟨Ψ, ⟨h4.orthonormal, ?_⟩, h5.trans_le (Finset.sum_le_sum fun j _ => h3 j)⟩
  filter_upwards [h4.density] with x hx
  rw [hx, ← Finset.sum_mul, sum_spinCount_div hq hN, one_mul]

end Determinant
