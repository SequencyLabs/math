/-
Kinetic energy at prescribed density: a second statement of the theorem, in textbook form.
Definitions and propositions only.  This file imports no file of the project.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The kinetic energy theorem, stated a second time and independently

This statement was written from the informal text only, before any file of the project was opened.
A density matrix is given by its eigenfunctions and occupation numbers, derivatives are weak
derivatives, and all bounds between numbers are bounds between real numbers.

`MainTheorem` is a proposition, not a proof of it.  It is proved in `Kinetic/Textbook/Main.lean`
(`Kinetic.Textbook.mainTheorem`) from the headlines of `Kinetic/Statement.lean`.  That file defines
`γ` as an operator and its density by the masses of measurable sets; here `γ` is a sum
`∑ λ_i |ψ_i⟩⟨ψ_i|` and its density is a pointwise sum.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal ContDiff

namespace Kinetic.Textbook

/-- `R^d` with the Euclidean norm. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `C^q` with the Euclidean norm. -/
abbrev Cq (q : ℕ) := EuclideanSpace ℂ (Fin q)

/-- `G j` is the weak partial derivative of `u` in direction `j`, for every `j`:
`∫ (∂_j φ) u = - ∫ φ G_j` for all real smooth compactly supported `φ`. -/
def IsWeakGradient {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Rd d → F) (G : Fin d → Rd d → F) : Prop :=
  ∀ j : Fin d, ∀ φ : Rd d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1)) • u x = - ∫ x, φ x • G j x

/-- `∫ |∇ u|^2` in `[0, ∞]` for `u ∈ L^2`; it is `∞` when `u` has no weak gradient in `L^2`.
(The weak gradient is unique a.e., so the infimum is over at most one class.) -/
def dirichlet {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Rd d → F) : ℝ≥0∞ :=
  ⨅ (G : Fin d → Rd d → F) (_ : ∀ j, MemLp (G j) 2 volume) (_ : IsWeakGradient u G),
    ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2

/-- A trace-class operator `γ = ∑ λ_i |ψ_i⟩⟨ψ_i|` on `L^2(R^d; C^q)` with `0 ≤ γ ≤ 1`, given by an
orthonormal sequence and occupation numbers (operators of finite rank have `λ_i = 0` from some
point on). -/
structure DensityMatrix (d q : ℕ) where
  /-- eigenfunctions -/
  ψ : ℕ → Lp (Cq q) 2 (volume : Measure (Rd d))
  /-- occupation numbers -/
  occ : ℕ → ℝ
  orthonormal : Orthonormal ℂ ψ
  occ_nonneg : ∀ i, 0 ≤ occ i
  occ_le_one : ∀ i, occ i ≤ 1
  summable_occ : Summable occ

/-- The spin-summed density `∑ λ_i |ψ_i(x)|^2` is `ρ(x)` for almost every `x`. -/
def DensityMatrix.HasDensity {d q : ℕ} (γ : DensityMatrix d q) (ρ : Rd d → ℝ) : Prop :=
  ∀ᵐ x, HasSum (fun i => γ.occ i * ‖γ.ψ i x‖ ^ 2) (ρ x)

/-- `Tr (-Δ) γ = ∑ λ_i ∫ |∇ψ_i|^2` in `[0, ∞]` (with `0 · ∞ = 0`). -/
def DensityMatrix.kinetic {d q : ℕ} (γ : DensityMatrix d q) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (γ.occ i) * dirichlet (γ.ψ i)

/-- `T(ρ)`, the infimum of the kinetic energy at density `ρ`, in `[0, ∞]`. -/
def T {d : ℕ} (q : ℕ) (ρ : Rd d → ℝ) : ℝ≥0∞ :=
  ⨅ (γ : DensityMatrix d q) (_ : γ.HasDensity ρ), γ.kinetic

/-- `d/(d+2) (2π)^2 |B_1|^(-2/d) q^(-2/d)`. -/
def tfConst (d q : ℕ) : ℝ :=
  (d : ℝ) / (d + 2) * (2 * Real.pi) ^ 2
    * (volume (Metric.ball (0 : Rd d) 1)).toReal ^ (-(2 : ℝ) / d) * (q : ℝ) ^ (-(2 : ℝ) / d)

/-- `B(ρ) = d/(d+2) (2π)^2 |B_1|^(-2/d) q^(-2/d) ∫ ρ^(1+2/d)`. -/
def B {d : ℕ} (q : ℕ) (ρ : Rd d → ℝ) : ℝ :=
  tfConst d q * ∫ x, ρ x ^ (1 + (2 : ℝ) / d)

/-- `ρ ≥ 0`, `√ρ ∈ H^1`, and `G = ∇√ρ`. -/
structure Admissible {d : ℕ} (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  sqrt_memLp : MemLp (fun x => √(ρ x)) 2 volume
  grad_memLp : ∀ j, MemLp (G j) 2 volume
  isWeakGradient : IsWeakGradient (fun x => √(ρ x)) G

/-- The integral in `B(ρ)` is a true integral.
This is part of the claim: the Bochner integral of a non-integrable function would be `0`. -/
def SemiclassicalFinite (d : ℕ) : Prop :=
  ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G →
    Integrable (fun x => ρ x ^ (1 + (2 : ℝ) / d))

/-- Lower bound, for every `γ` with density `ρ`; `C` depends on `d` only. -/
def LowerBound (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G →
    ∀ γ : DensityMatrix d q, γ.HasDensity ρ → γ.kinetic ≠ ⊤ →
      B q ρ - C * ∑ j, ∫ x, G j x ^ 2 ≤ γ.kinetic.toReal

/-- Upper bound, for one `γ` with density `ρ`; `C` depends on `d` only. -/
def UpperBound (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G →
    ∃ γ : DensityMatrix d q, γ.HasDensity ρ ∧ γ.kinetic ≠ ⊤ ∧
      γ.kinetic.toReal ≤ B q ρ + C * ∑ j, ∫ x, G j x ^ 2

/-- `|T(ρ) - B(ρ)| ≤ C ∫ |∇√ρ|^2`, `C` depending on `d` only, with every number finite. -/
def TwoSidedBound (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G →
    T q ρ ≠ ⊤ ∧ Integrable (fun x => ρ x ^ (1 + (2 : ℝ) / d)) ∧
      |(T q ρ).toReal - B q ρ| ≤ C * ∑ j, ∫ x, G j x ^ 2

/-- The full theorem. -/
def MainTheorem : Prop :=
  ∀ d : ℕ, 2 ≤ d → SemiclassicalFinite d ∧ LowerBound d ∧ UpperBound d ∧ TwoSidedBound d

end Kinetic.Textbook
