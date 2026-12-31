import D69N.Statement
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# The first quantum correction to the energy of the dilute electron gas: definitions and theorems

`N` electrons with `q` spin states move in the ball `Ω` of volume `N/ρ`, which carries the uniform
positive charge density `ρ` (Jellium).  The wavefunctions vanish at the boundary of `Ω`, the
kinetic operator is `-Δ` (without the factor `1/2`) and the interaction is `1/|x|`.  The energy per
volume in the limit `N → ∞` is `e_q(ρ)`.  The claim is

`e_q(ρ) = e_cl ρ^(4/3) + σ ρ^(3/2) + o(ρ^(3/2))`  as `ρ → 0`.

Here `e_cl` is the limit of the classical energy per particle at density one, and `W` is the classical
energy of a configuration of points up to a constant (`confined`).  `σ` is the least possible limit of
`N⁻¹ Tr √((D²W)₊/2)` along sequences of classical configurations whose energy is minimal up to `o(N)`
and whose mutual distances are at least `a`, for any small fixed `a > 0`.  The limit `N → ∞` is taken
first, at fixed `ρ`.  `FiniteTarget` is the estimate at finite `N` behind it.

Not covered: containers other than balls, periodic boxes, the electron gas with prescribed constant
density and no background, crystallization, and the numerical value of `σ`.

This file has definitions and the two propositions `Target` and `FiniteTarget`, and no proofs.  Both
are proved in `Main.lean`.  Names in brackets are checks of the definitions, proved in
`Statement.lean`.  From the project `D69N` only the following definitions of `D69N/Statement.lean` are
used: `D69N.E3` is `ℝ³` with the Euclidean norm, `D69N.Pos N` is `(ℝ³)^N`, `D69N.IsTestFunction` means
smooth with compact support, and `D69N.partialDeriv f j a` is the derivative of `f` in the `a`-th
coordinate of particle `j`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-! ## Jellium in a ball -/

/-- The radius of the ball of volume `N/ρ`, that is `(4π/3) R³ ρ = N`. -/
def radius (N : ℕ) (ρ : ℝ) : ℝ := (3 * N / (4 * Real.pi * ρ)) ^ (1 / 3 : ℝ)

/-- The open ball `Ω` of volume `N/ρ` centred at the origin (`volume_droplet` in `Statement.lean`). -/
def droplet (N : ℕ) (ρ : ℝ) : Set E3 := Metric.ball 0 (radius N ρ)

/-- The Coulomb energy of `N` electrons at `x₁, …, x_N` and the background `ρ 1_Ω`:
`∑_{i<j} 1/|x_i - x_j| - ρ ∑_i ∫_Ω dy/|x_i - y| + (ρ²/2) ∫_Ω ∫_Ω dy dz/|y - z|`. -/
def potential (N : ℕ) (ρ : ℝ) (x : Pos N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N with i < j, 1 / ‖x i - x j‖)
    - ρ * (∑ i : Fin N, ∫ y in droplet N ρ, 1 / ‖x i - y‖)
    + ρ ^ 2 / 2 * (∫ y in droplet N ρ, ∫ z in droplet N ρ, 1 / ‖y - z‖)

/-- A normalized antisymmetric wavefunction `ψ s x` of `N` electrons with spins
`s₁, …, s_N ∈ {1, …, q}`, smooth and with compact support in `Ω^N`. -/
structure Trial (q N : ℕ) (ρ : ℝ) where
  /-- The wavefunction. -/
  ψ : (Fin N → Fin q) → Pos N → ℂ
  /-- Smooth with compact support. -/
  smooth : ∀ s, IsTestFunction (ψ s)
  /-- The support lies in the open set `Ω^N`. -/
  support : ∀ s, tsupport (ψ s) ⊆ {x | ∀ j, x j ∈ droplet N ρ}
  /-- Exchange of electrons, position and spin together, gives the sign of the permutation. -/
  antisymm : ∀ (π : Equiv.Perm (Fin N)) (s : Fin N → Fin q) (x : Pos N),
    ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x
  /-- `‖ψ‖² = 1`, summed over the spins. -/
  normalized : ∑ s, ∫ x, ‖ψ s x‖ ^ 2 = 1

/-- The energy `⟨ψ, (-∑_j Δ_j + U) ψ⟩`, where `U` is `potential N ρ`. -/
def Trial.energy {q N : ℕ} {ρ : ℝ} (Ψ : Trial q N ρ) : ℝ :=
  ∑ s, ((∑ j : Fin N, ∑ a : Fin 3, ∫ x, ‖partialDeriv (Ψ.ψ s) j a x‖ ^ 2)
    + ∫ x, potential N ρ x * ‖Ψ.ψ s x‖ ^ 2)

/-- The ground state energy of neutral Jellium in the ball with Dirichlet boundary condition: the
infimum of the energy over the core `C_c^∞(Ω^N)`.  It is a true infimum
(`isGLB_groundEnergy`). -/
def groundEnergy (q N : ℕ) (ρ : ℝ) : ℝ := sInf (Set.range (Trial.energy (q := q) (N := N) (ρ := ρ)))

/-! ## The classical problem at density one -/

/-- The configurations of `N` distinct points in the closed ball of volume `N`. -/
def configurations (N : ℕ) : Set (Pos N) :=
  {x | Function.Injective x ∧ ∀ i, ‖x i‖ ≤ radius N 1}

/-- The classical ground state energy of `N` electrons at density one.  It is a true infimum
(`isGLB_classicalEnergy`). -/
def classicalEnergy (N : ℕ) : ℝ := sInf (potential N 1 '' configurations N)

/-- The function `W(x) = ∑_{i<j} 1/|x_i - x_j| + (2π/3) ∑_i |x_i|²`.  On the closed ball it
differs from `potential N 1` by a constant (`potential_eq_confined`).  The quadratic formula is
used in all of space, so that second derivatives exist also at the boundary of the ball. -/
def confined (N : ℕ) (x : Pos N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N with i < j, 1 / ‖x i - x j‖) + 2 * Real.pi / 3 * ∑ i, ‖x i‖ ^ 2

/-- The unit vector of `(ℝ³)^N` in the direction of the `a`-th coordinate of particle `j`. -/
def unit {N : ℕ} (p : Fin N × Fin 3) : Pos N := Pi.single p.1 (EuclideanSpace.single p.2 1)

/-- The `3N × 3N` matrix `D²W(x)` of second partial derivatives of `confined N` at `x`. -/
def hessian (N : ℕ) (x : Pos N) : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun p r => fderiv ℝ (fun y => fderiv ℝ (confined N) y (unit r)) x (unit p)

/-- `Tr √((D²W(x))₊ / 2)`, the zero-point energy of the harmonic approximation at `x` for the
kinetic operator `-Δ`.  `cfc f A` is the matrix `f(A)` for a symmetric matrix `A`; the Hessian is
symmetric at every configuration (`hessian_isHermitian`). -/
def zeroPoint (N : ℕ) (x : Pos N) : ℝ :=
  (cfc (fun t : ℝ => √(max t 0 / 2)) (hessian N x)).trace

/-- `x_k` is a configuration of `n_k` points with mutual distances at least `a`, `n_k → ∞`, and
its energy exceeds the minimum by `o(n_k)`. -/
structure NearMinimizing (a : ℝ) (n : ℕ → ℕ) (x : ∀ k, Pos (n k)) : Prop where
  size : Tendsto n atTop atTop
  mem : ∀ k, x k ∈ configurations (n k)
  separated : ∀ k i j, i ≠ j → a ≤ ‖x k i - x k j‖
  excess : Tendsto (fun k => (potential (n k) 1 (x k) - classicalEnergy (n k)) / n k) atTop (𝓝 0)

/-- All limits of the zero-point energy per particle along near-minimizing sequences. -/
def zeroPointLimits (a : ℝ) : Set ℝ :=
  {s | ∃ (n : ℕ → ℕ) (x : ∀ k, Pos (n k)), NearMinimizing a n x ∧
    Tendsto (fun k => zeroPoint (n k) (x k) / n k) atTop (𝓝 s)}

/-! ## The statement -/

/-- **The first quantum correction of the dilute electron gas**.

There are real numbers `e_cl` and `σ ≥ √(2π)`, and functions `e_1, e_2, …` of the density, such that
* `e_cl` is the limit of the classical energy per particle at density one;
* `σ` is the least limit of `N⁻¹ Tr √((D²W)₊/2)` along near-minimizing classical configurations
  with mutual distances at least `a`, for every sufficiently small `a > 0`;
* for every number `q ≥ 1` of spin states and every density `ρ > 0` the energy per volume of
  Jellium in balls converges to `e_q ρ` as `N → ∞`;
* `e_q ρ = e_cl ρ^(4/3) + σ ρ^(3/2) + o(ρ^(3/2))` as `ρ ↓ 0`, uniformly in `q`.

`e_cl` and `σ` are chosen before `q`. The limit `N → ∞` is taken first.  The kinetic operator is `-Δ`.
(By scaling, not part of the statement: for `-Δ/2` the coefficient of `ρ^(3/2)` is `σ/√2`.) -/
def Target : Prop :=
  ∃ (eCl σ : ℝ) (e : ℕ → ℝ → ℝ), √(2 * Real.pi) ≤ σ ∧
    Tendsto (fun N : ℕ => classicalEnergy N / N) atTop (𝓝 eCl) ∧
    (∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → IsLeast (zeroPointLimits a) σ) ∧
    (∀ q : ℕ, 1 ≤ q → ∀ ρ, 0 < ρ →
      Tendsto (fun N : ℕ => groundEnergy q N ρ / (N / ρ)) atTop (𝓝 (e q ρ))) ∧
    ∀ ε > 0, ∃ ρ₀ > 0, ∀ q : ℕ, 1 ≤ q → ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      |e q ρ - (eCl * ρ ^ (4 / 3 : ℝ) + σ * ρ ^ (3 / 2 : ℝ))| ≤ ε * ρ ^ (3 / 2 : ℝ)

/-- The least value of `U + h Tr √((D²W)₊/2)` over the configurations at density one whose mutual
distances are at least `a`: the energy of the harmonic approximation at the best configuration. -/
def envelope (a : ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  sInf ((fun x => potential N 1 x + h * zeroPoint N x) ''
    {x ∈ configurations N | ∀ i j, i ≠ j → a ≤ ‖x i - x j‖})

/-- **The finite-volume theorem**: for every number of particles and of
spin states, and every density `ρ = h⁶` with `h` small, the energy of Jellium differs from the
harmonic envelope by at most `C (N h^(6/5) + N^(2/3) h)`, in units of `ρ^(1/3)`.
The constants `C` and `h₀` depend on `a` only, not on `q`, `N` or `h`. -/
def FiniteTarget : Prop :=
  ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∃ C h₀ : ℝ, 0 < h₀ ∧
    ∀ q N : ℕ, 1 ≤ q → 1 ≤ N → ∀ h, 0 < h → h ≤ h₀ →
      |groundEnergy q N (h ^ 6) / h ^ 2 - envelope a N h|
        ≤ C * (N * h ^ (6 / 5 : ℝ) + N ^ (2 / 3 : ℝ) * h)

end Results.DiluteGas
