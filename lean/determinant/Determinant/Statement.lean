/-
Kinetic energy of Slater determinants with a prescribed density: statements.
Definitions and propositions only.
-/
module

public import Kinetic.Textbook.Statement

/-!
# The kinetic energy bounds for Slater determinants

`Rd d`, `Cq q`, `dirichlet`, `Admissible` and the semiclassical energy
`B q ρ = d/(d+2) (2π)² |B₁|^(-2/d) q^(-2/d) ∫ ρ^(1+2/d)` are those of
`Kinetic/Textbook/Statement.lean`.  The kinetic operator is `-Δ`.

A Slater determinant of `N` particles with `q` spin states is given by `N` orthonormal functions
in `L²(ℝ^d; ℂ^q)`.  Its density is the sum of their squares and its kinetic energy is the sum of
their Dirichlet integrals.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

/-- `N` orthonormal functions `ψ_i ∈ L²(ℝ^d; ℂ^q)` with `∑ |ψ_i(x)|² = ρ(x)` for almost every
`x`: the orbitals of a Slater determinant with density `ρ`. -/
structure IsSlater {d q N : ℕ} (ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)))
    (ρ : Rd d → ℝ) : Prop where
  orthonormal : Orthonormal ℂ ψ
  density : ∀ᵐ x, ∑ i, ‖ψ i x‖ ^ 2 = ρ x

/-- The kinetic energy `∑ ∫ |∇ψ_i|²` in `[0, ∞]`. -/
def slaterKinetic {d q N : ℕ} (ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d))) : ℝ≥0∞ :=
  ∑ i, dirichlet (ψ i)

/-- `T_S(ρ)`: the infimum of the kinetic energy of the Slater determinants of `N` particles with
density `ρ`, in `[0, ∞]`. -/
def slaterInf {d : ℕ} (q N : ℕ) (ρ : Rd d → ℝ) : ℝ≥0∞ :=
  ⨅ (ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d))) (_ : IsSlater ψ ρ), slaterKinetic ψ

/-- The bound with a tolerance: for every `ε > 0` there is `C`, depending on `d` and `ε` only,
such that every admissible density of integer mass `N ≥ 1` belongs to a Slater determinant with
kinetic energy at most `(1 + ε) B q ρ + C ∫ |∇√ρ|²`. -/
def ToleranceBound (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≠ ⊤ ∧
        (slaterKinetic ψ).toReal ≤ (1 + ε) * B q ρ + C * ∑ j, ∫ x, G j x ^ 2

/-- The sharp bound: the excess over `B q ρ` is at most
`C (∫ |∇√ρ|² + (q/N)^(2/3) B q ρ)` with `C` depending on `d` only. -/
def SharpBound (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≠ ⊤ ∧
        (slaterKinetic ψ).toReal ≤
          B q ρ + C * ((∑ j, ∫ x, G j x ^ 2) + ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q ρ)

/-- The sharp bound without the second error term, for `d ≥ 3`. -/
def SharpBoundThree (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≠ ⊤ ∧
        (slaterKinetic ψ).toReal ≤ B q ρ + C * ∑ j, ∫ x, G j x ^ 2

/-- First headline: the bound with a tolerance in every dimension `d ≥ 2`. -/
def ToleranceHeadline : Prop := ∀ d : ℕ, 2 ≤ d → ToleranceBound d

/-- Second headline: the sharp bound. -/
def SharpHeadline : Prop :=
  (∀ d : ℕ, 2 ≤ d → SharpBound d) ∧ ∀ d : ℕ, 3 ≤ d → SharpBoundThree d

end Determinant
