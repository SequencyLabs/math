/-
Multiples `c ρ` of an admissible density.
-/
module

public import Determinant.Statement
public import Kinetic.Sanity.Scaling
public import Kinetic.Textbook.Main

/-!
# Multiples of a density

For an admissible density `ρ` with gradient `G = ∇√ρ` and `c ≥ 0`, the density `c ρ` is admissible
with gradient `√c G`.  The gradient term is multiplied by `c` and the semiclassical term by
`c^(1+2/d)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}

/-- `c ρ` is admissible, with gradient `√c ∇√ρ`. -/
theorem admissible_const_mul (h : Admissible ρ G) {c : ℝ} (hc : 0 ≤ c) :
    Admissible (fun x => c * ρ x) (fun j x => √c * G j x) := by
  have h0 : (fun x => √(c * ρ x)) = fun x => √c * √(ρ x) := funext fun x => Real.sqrt_mul hc _
  have hw := ((isWeakGradient_iff h.sqrt_memLp).2 ⟨h.grad_memLp, h.isWeakGradient⟩).const_smul √c
  refine ⟨fun x => mul_nonneg hc (h.nonneg x), ?_, hw.memLp_grad, ?_⟩
  · rw [h0]
    exact hw.memLp
  · rw [h0]
    exact hw.integral_eq

/-- The gradient term of `c ρ`. -/
theorem sum_integral_sq_const_mul (G : Fin d → Rd d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j, ∫ x, (√c * G j x) ^ 2 = c * ∑ j, ∫ x, G j x ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_pow, Real.sq_sqrt hc]
  exact integral_const_mul _ _

/-- The gradient term is not negative. -/
theorem sum_integral_sq_nonneg (G : Fin d → Rd d → ℝ) : 0 ≤ ∑ j, ∫ x, G j x ^ 2 :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The semiclassical term of `c ρ`. -/
theorem B_const_mul (q : ℕ) (h : ∀ x, 0 ≤ ρ x) {c : ℝ} (hc : 0 ≤ c) :
    B q (fun x => c * ρ x) = c ^ (1 + (2 : ℝ) / d) * B q ρ := by
  unfold B
  simp_rw [Real.mul_rpow hc (h _)]
  rw [integral_const_mul]
  ring

/-- The semiclassical term is not negative. -/
theorem B_nonneg (q : ℕ) (h : ∀ x, 0 ≤ ρ x) : 0 ≤ B q ρ :=
  mul_nonneg tfConst_nonneg (integral_nonneg fun x => Real.rpow_nonneg (h x) _)

/-- `B` for `q` spin states is `q^(-2/d)` times `B` for one spin state. -/
theorem B_eq_rpow_mul (q : ℕ) (ρ : Rd d → ℝ) : B q ρ = (q : ℝ) ^ (-(2 : ℝ) / d) * B 1 ρ := by
  simp only [B, tfConst, Nat.cast_one, Real.one_rpow]
  ring

/-- The project's gradient term as a number in `[0,∞]`. -/
theorem gradCost_eq_ofReal (h : Admissible ρ G) :
    Kinetic.gradCost ρ = ENNReal.ofReal (∑ j, ∫ x, G j x ^ 2) := by
  rw [← h.gradCost_eq, ENNReal.ofReal_toReal h.isH1Density.gradCost_lt_top.ne]

end Determinant
