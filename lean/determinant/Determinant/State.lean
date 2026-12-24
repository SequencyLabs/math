/-
States: real fields with a prescribed length and a diagonal Gram matrix between zero and one.
-/
module

public import Determinant.Energy.Basic

/-!
# States

A state for the density `ρ` is a field `W : ℝ^d → ℝⁿ` with `|W| = √ρ` whose Gram matrix is diagonal
with entries `lam i ∈ [0, 1]`.  It stands for the operator `γ` with kernel `W(x)·W(y)`, `0 ≤ γ ≤ 1`.
The slack field `(√(1 - lam i) W_i)` stands for `γ - γ²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n : ℕ}

/-- `W` is a field of length `√ρ` with the diagonal Gram matrix `lam`, `0 ≤ lam ≤ 1`. -/
structure IsState (ρ : Rd d → ℝ) (W : Rd d → Vec n) (lam : Fin n → ℝ) : Prop where
  measurable : Measurable W
  norm_eq : ∀ x, ‖W x‖ = √(ρ x)
  gram : ∀ i j, ∫ x, W x i * W x j = if i = j then lam i else 0
  nonneg : ∀ i, 0 ≤ lam i
  le_one : ∀ i, lam i ≤ 1

/-- The slack field, with the components `√(1 - lam i) W_i`. -/
def slack (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) : Vec n :=
  WithLp.toLp 2 fun i => √(1 - lam i) * W x i

theorem slack_apply (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) (i : Fin n) :
    slack lam W x i = √(1 - lam i) * W x i := rfl

end Determinant
