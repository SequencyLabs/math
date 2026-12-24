/-
The constants of the lower bound in the units of the statement.
-/
module

public import Determinant.Energy.Basic

/-!
# Units

The local Fermi energy `m = fermiMu d ρ = (ρ/|B₁|)^(2/d)` and the Lagrange function
`𝓛(m) = cLag d m` of `lean-kinetic` belong to `-Δ/(2π)²`.  In terms of the constant
`K = tfConst d 1`:

* `fermiMu_units`: `(1 + 2/d) K ρ^(2/d) = (2π)² m`;
* `fermiMu_mul_units`: `(1 + 2/d) K ρ^(1+2/d) = (2π)² m ρ`;
* `cLag_units`: `(2/d) K ρ^(1+2/d) = (2π)² 𝓛(m)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook
open Kinetic (Pos fermiMu cLag constK0)

namespace Determinant

variable {d : ℕ}

/-- `K = (2π)² K₀`. -/
theorem tfConst_one : tfConst d 1 = (2 * Real.pi) ^ 2 * constK0 d := by
  rw [Kinetic.Textbook.tfConst_eq, Nat.cast_one, Real.one_rpow, mul_one, Kinetic.tfConst_eq_constK0]

/-- `(1 + 2/d) K ρ^(2/d) = (2π)² m`. -/
theorem fermiMu_units (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (1 + (2 : ℝ) / d) * tfConst d 1 * t ^ ((2 : ℝ) / d) = (2 * Real.pi) ^ 2 * fermiMu d t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hv := Kinetic.ball_pos d
  rw [tfConst_one, constK0, fermiMu, Real.div_rpow ht hv.le, Real.rpow_neg hv.le]
  have h1 := Real.rpow_pos_of_pos hv (2 / d : ℝ)
  field_simp

/-- `(1 + 2/d) K ρ^(1+2/d) = (2π)² m ρ`. -/
theorem fermiMu_mul_units (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (1 + (2 : ℝ) / d) * tfConst d 1 * t ^ (1 + (2 : ℝ) / d) =
      (2 * Real.pi) ^ 2 * (fermiMu d t * t) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← mul_assoc, ← fermiMu_units hd ht, Real.rpow_one_add' ht (by positivity)]
  ring

/-- `(2/d) K ρ^(1+2/d) = (2π)² 𝓛(m)`. -/
theorem cLag_units (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ) / d * tfConst d 1 * t ^ (1 + (2 : ℝ) / d) =
      (2 * Real.pi) ^ 2 * cLag d (fermiMu d t) := by
  have h1 := fermiMu_mul_units hd ht
  have h2 := Kinetic.fermiMu_mul hd ht
  have h3 := tfConst_one (d := d)
  linear_combination h1 + (2 * Real.pi) ^ 2 * h2 - t ^ (1 + (2 : ℝ) / d) * h3

/-- `∫ |∇√ρ|²` in `[0, ∞]` is the number `∑_j ∫ G_j²`. -/
theorem dirichlet_sqrt_eq {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) :
    Kinetic.dirichlet (fun x => √(ρ x)) = ENNReal.ofReal (∑ j, ∫ x, G j x ^ 2) := by
  rw [← h.gradCost_eq, ENNReal.ofReal_toReal h.isH1Density.gradCost_lt_top.ne, Kinetic.gradCost]

/-- `ρ^(1+2/d)` is integrable. -/
theorem integrable_density_rpow (hd : 2 ≤ d) {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (h : Admissible ρ G) : Integrable fun x => ρ x ^ (1 + (2 : ℝ) / d) :=
  (Kinetic.Textbook.mainTheorem d hd).1 ρ G h

end Determinant
