/-
Test functionals for the rounding of matrices: definitions.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Test functionals

A test is given by two vector functions `y`, `y'`, a weight `c ≥ 0` and an exponent `r`.  Its value
on a matrix `M` is `∫ c (y · M y')^(2r)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Determinant.Rounding

/-- The data of a test functional. -/
structure Test (Ω : Type) (n : ℕ) where
  /-- the weight -/
  c : Ω → ℝ
  /-- the first vector -/
  y : Ω → Fin n → ℝ
  /-- the second vector -/
  y' : Ω → Fin n → ℝ
  /-- half of the exponent -/
  r : ℕ

variable {Ω : Type} {n : ℕ}

/-- The matrix element `y · M y'`. -/
def Test.val (T : Test Ω n) (M : Matrix (Fin n) (Fin n) ℝ) (x : Ω) : ℝ :=
  T.y x ⬝ᵥ M *ᵥ T.y' x

/-- `(y · (M - M²) y) (y' · (M - M²) y')`. -/
def Test.slackVal (T : Test Ω n) (M : Matrix (Fin n) (Fin n) ℝ) (x : Ω) : ℝ :=
  (T.y x ⬝ᵥ (M - M * M) *ᵥ T.y x) * (T.y' x ⬝ᵥ (M - M * M) *ᵥ T.y' x)

/-- The conditions on a test: measurable data, a nonnegative weight, an exponent between one and
six, and a finite moment. -/
structure Test.Adm [MeasurableSpace Ω] (T : Test Ω n) (μ : Measure Ω) : Prop where
  c_meas : Measurable T.c
  y_meas : Measurable T.y
  y'_meas : Measurable T.y'
  c_nonneg : ∀ x, 0 ≤ T.c x
  one_le : 1 ≤ T.r
  le_six : T.r ≤ 6
  moment : Integrable (fun x => T.c x * ((T.y x ⬝ᵥ T.y x) * (T.y' x ⬝ᵥ T.y' x)) ^ T.r) μ

end Determinant.Rounding
