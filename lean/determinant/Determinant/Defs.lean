/-
Slater determinants with a prescribed density: definitions used in the proof.
-/
module

public import Determinant.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Definitions used in the proof

* `Vec n` is `ℝⁿ` with the Euclidean norm.
* `renorm L y = (‖y‖ / ‖L y‖) • L y`: apply `L`, then restore the length of `y`.
* `energy V = ∑_k ∫ |∇V_k|²` for a vector valued function `V`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

/-- `ℝⁿ` with the Euclidean norm. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Apply `L` and restore the length: `(‖y‖ / ‖L y‖) L y`, and `0` if `L y = 0`. -/
def renorm {n N : ℕ} (L : Vec n →L[ℝ] Vec N) (y : Vec n) : Vec N := (‖y‖ / ‖L y‖) • L y

/-- `∑_k ∫ |∇V_k|²` in `[0, ∞]` for `V : ℝ^d → ℝⁿ`. -/
def energy {d n : ℕ} (V : Rd d → Vec n) : ℝ≥0∞ := ∑ k, dirichlet fun x => V x k

theorem renorm_smul {n N : ℕ} (L : Vec n →L[ℝ] Vec N) {c : ℝ} (hc : 0 ≤ c) (y : Vec n) :
    renorm L (c • y) = c • renorm L y := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp [renorm]
  · simp only [renorm, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc', smul_smul]
    congr 1
    field_simp

theorem norm_renorm {n N : ℕ} (L : Vec n →L[ℝ] Vec N) {y : Vec n} (h : L y ≠ 0) :
    ‖renorm L y‖ = ‖y‖ := by
  have h1 : ‖L y‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [renorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem norm_renorm_le {n N : ℕ} (L : Vec n →L[ℝ] Vec N) (y : Vec n) : ‖renorm L y‖ ≤ ‖y‖ := by
  by_cases h : L y = 0
  · simp [renorm, h]
  · exact (norm_renorm L h).le

end Determinant
