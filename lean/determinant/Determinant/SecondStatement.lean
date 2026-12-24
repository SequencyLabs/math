/-
Second statements of the two bounds for Slater determinants, written with Mathlib only.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The two bounds, stated a second time

This file imports Mathlib only and no file of the project.  It contains definitions and two
propositions, no proofs.  Both are proved elsewhere: `statement_holds` in
`Determinant/Sanity/PC5584.lean` and `sharpStatement_holds` in `Determinant/Sanity/SharpSecond.lean`.

**Informal problem.**  Let `d ≥ 2` and `q ≥ 1`.  For `ρ ≥ 0` on `ℝ^d` with `√ρ ∈ H¹(ℝ^d)` and
`∫ ρ = N ≥ 1` an integer, `T_S[ρ]` is the infimum of `∑_i ½ ∫ |∇φ_i|²` over all `N` orthonormal
functions `φ_1, …, φ_N` in `L²(ℝ^d; ℂ^q)` with `∑_i |φ_i(x)|² = ρ(x)` almost everywhere.  Let
`c_TF(d) = ½ d/(d+2) (2π)² |B₁|^(-2/d)`.

* `Statement`: for every `ε > 0` there is a constant `B`, depending on `d`, `q`, `ε` only, with
  `T_S[ρ] ≤ (1+ε) q^(-2/d) c_TF(d) ∫ ρ^(1+2/d) + B ∫ |∇√ρ|²` for all `N ≥ 1` and all such `ρ`.
* `SharpStatement`: there is a constant `C`, depending on `d` only, with
  `T_S[ρ] ≤ (1 + C (q/N)^(2/3)) q^(-2/d) c_TF(d) ∫ ρ^(1+2/d) + C ∫ |∇√ρ|²` for all `q ≥ 1`, all
  `N ≥ 1` and all such `ρ`; for `d ≥ 3` this holds without the term with `(q/N)^(2/3)`.

Both sides are elements of `[0, ∞]`, and no integral on the right side can have a conventional
value: `∫⁻` is the integral of a nonnegative function in `[0, ∞]`.  (In Lean the body of an integral
extends over a following `+`, hence the brackets around the first integral.)
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant.PC5584

open MeasureTheory
open scoped ENNReal NNReal

/-- `v = ∂_j u` in the weak sense: `∫ (∂_j η) u = - ∫ η v` for every real `η ∈ C_c^∞(ℝ^d)`. -/
def IsWeakPartial {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin d)
    (u v : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ η : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
    ∫ x, lineDeriv ℝ η x (EuclideanSpace.single j 1) • u x = -∫ x, η x • v x

/-- `c_TF(d) = ½ d/(d+2) (2π)² |B₁|^(-2/d)`, with `|B₁|` the volume of the unit ball. -/
def cTF (d : ℕ) : ℝ :=
  1 / 2 * ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 *
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ^ (-(2 : ℝ) / d)

/-- `T_S[ρ]`: the infimum in `[0, ∞]` of `∑_i ½ ∫ |∇φ_i|²` over all `N` orthonormal functions
`φ_i ∈ L²(ℝ^d; ℂ^q)` with `∑_i |φ_i|² = ρ` almost everywhere which have weak partial derivatives
`g i j = ∂_j φ_i` in `L²`. -/
def TS {d : ℕ} (q N : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (φ : Fin N → Lp (EuclideanSpace ℂ (Fin q)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (_ : Orthonormal ℂ φ) (_ : ∀ᵐ x, ∑ i, ‖φ i x‖ ^ 2 = ρ x)
    (g : Fin N → Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin q))
    (_ : ∀ i j, MemLp (g i j) 2 volume) (_ : ∀ i j, IsWeakPartial j (φ i) (g i j)),
    ∑ i, 1 / 2 * ∫⁻ x, ∑ j, ‖g i j x‖ₑ ^ 2

/-- The problem: for all `d ≥ 2`, `q ≥ 1` and `ε > 0` there is `B` such that for all `N ≥ 1` and
all `ρ ≥ 0` with `√ρ ∈ H¹(ℝ^d)` (that is `√ρ ∈ L²` with weak gradient `g ∈ L²`) and `∫ ρ = N`,
`T_S[ρ] ≤ (1+ε) q^(-2/d) c_TF(d) ∫ ρ^(1+2/d) + B ∫ |∇√ρ|²`. -/
def Statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ≥0,
    ∀ N : ℕ, 1 ≤ N → ∀ ρ : EuclideanSpace ℝ (Fin d) → ℝ, (∀ᵐ x, 0 ≤ ρ x) →
      MemLp (fun x => √(ρ x)) 2 volume →
      ∀ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), MemLp g 2 volume →
      (∀ j, IsWeakPartial j (fun x => √(ρ x)) fun x => g x j) →
      ∫ x, ρ x = N →
        TS q N ρ ≤
          ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d) *
              (∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + (2 : ℝ) / d)) +
            B * ∫⁻ x, ‖g x‖ₑ ^ 2

/-- `ρ ≥ 0`, `√ρ ∈ L²` has the weak gradient `g ∈ L²`, and `∫ ρ = N`. -/
def IsDensity {d : ℕ} (N : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ᵐ x, 0 ≤ ρ x) ∧ MemLp (fun x => √(ρ x)) 2 volume ∧ MemLp g 2 volume ∧
    (∀ j, IsWeakPartial j (fun x => √(ρ x)) fun x => g x j) ∧ ∫ x, ρ x = N

/-- The sharp bound: the constant `C` depends on the dimension only. -/
def SharpStatement : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsDensity N ρ g →
        TS q N ρ ≤
          ENNReal.ofReal ((1 + C * ((q : ℝ) / N) ^ ((2 : ℝ) / 3)) * (q : ℝ) ^ (-(2 : ℝ) / d) *
              cTF d) * (∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + (2 : ℝ) / d)) +
            C * ∫⁻ x, ‖g x‖ₑ ^ 2) ∧
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsDensity N ρ g →
        TS q N ρ ≤
          ENNReal.ofReal ((q : ℝ) ^ (-(2 : ℝ) / d) * cTF d) *
              (∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + (2 : ℝ) / d)) +
            C * ∫⁻ x, ‖g x‖ₑ ^ 2

end Determinant.PC5584
