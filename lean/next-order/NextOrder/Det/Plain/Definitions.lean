module

public import NextOrder.Fourth.Plain.Definitions

/-!
# Slater determinants in the whole space: the results, stated with Mathlib only

This file and `NextOrder/Fourth/Plain/Definitions.lean`, from which it takes `E`, `WeakGrad`,
`Small`, `Large`, `ints`, `gaussN` and `electrons`, import nothing but Mathlib.  They can be read
without the rest of the project.  Nothing is proved here.  The proofs are in
`NextOrder/Det/Plain/Theorems.lean`: the theorem `NextOrder.Det.Plain.name` proves
`NextOrder.Det.Plain.Name`.

| Statement | Content |
|---|---|
| `DetFinite` | which densities belong to determinants of finite energy |
| `DetPowerFails` | the second term is wrong for `(1+|x|²)^{-d}` |
| `DetGaussian` | Gaussian densities: no coefficient of the fourth order is right |
| `DetElectrons` | the same for electrons with spin in atomic units |

The statements and proofs were written by the reviewer of `NextOrder/Det/FourthStatement.lean`
(`reviews/DET-LINKS.md`, appendix), as a test of the statement files.  They are derived from
`detWholeTargets` and `fourthDetTargets` only.

**Not stated here:** that the first two terms are right for determinants with a Gaussian density,
and what the correct second term for `n` orbitals is.  Both are proved, and stated with Mathlib only
in `NextOrder/OneTheorem/Plain/Definitions.lean` (`Gaussians`, `ExpansionWhole`).

Conventions of Lean: the infimum `sInf` of the empty set is `0`.  This does not happen for the
densities in `DetPowerFails`, `DetGaussian` and `DetElectrons`: they contain the existence of
determinants with finite energy.  An integral that does not converge has the value `0`; the
integrals of the results converge, because `√ρ_N ∈ H¹`, and `ρ_N` is bounded.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Real

namespace NextOrder.Det.Plain

open NextOrder.Fourth.Plain (E WeakGrad Small Large ints gaussN electrons)

variable {d : ℕ}

/-- `t = κ ∑ ∫|∇ψ_i|²` for `n` orthonormal orbitals `ψ_i` with `q` spin components such that
`∑ |ψ_i(x)|² = ρ(x)`: the kinetic energy of a Slater determinant with the density `ρ`, for the
kinetic operator `-κΔ`. -/
def IsDetEnergy (q : ℕ) (κ : ℝ) (n : ℕ) (ρ : E d → ℝ) (t : ℝ) : Prop :=
  ∃ (ψ : Fin n → E d → EuclideanSpace ℂ (Fin q))
    (D : Fin n → Fin d → E d → EuclideanSpace ℂ (Fin q)),
    (∀ i, MemLp (ψ i) 2) ∧
    (∀ i j, ∫ x, ∑ s, (starRingEnd ℂ) (ψ i x s) * ψ j x s = if i = j then 1 else 0) ∧
    (∀ i, WeakGrad (ψ i) (D i)) ∧
    (∀ᵐ x, ∑ i, ∑ s, ‖ψ i x s‖ ^ 2 = ρ x) ∧
    t = κ * ∑ i, ∑ k, ∫ x, ∑ s, ‖D i k x s‖ ^ 2

/-- `T_S(ρ)`, the lowest kinetic energy of determinants with the density `ρ`. -/
def TD (q : ℕ) (κ : ℝ) (ρ : E d → ℝ) : ℝ := sInf {t | ∃ n, IsDetEnergy q κ n ρ t}

/-- **When there are determinants of finite energy**, every `d ≥ 1`, no spin.

1. There is one with the density `ρ` if and only if `ρ ≥ 0`, `√ρ ∈ H¹(ℝ^d)` and `∫ρ` is an integer.
2. All energies are `≥ 0`, and the number of orbitals is `n = ∫ρ`.
3. `T_S(ρ) ≤ (1 + 4πn)² ∫|∇√ρ|²`, a crude bound. -/
def DetFinite : Prop := ∀ d : ℕ, 1 ≤ d → ∀ ρ : E d → ℝ,
  ((∃ n t, IsDetEnergy 1 1 n ρ t) ↔ (∀ᵐ x, 0 ≤ ρ x) ∧
    (MemLp (fun x => √(ρ x)) 2 ∧ ∃ G, WeakGrad (fun x => √(ρ x)) G) ∧
      ∃ n : ℕ, ∫⁻ x, ENNReal.ofReal (ρ x) = n) ∧
  (∀ n t, IsDetEnergy 1 1 n ρ t → 0 ≤ t ∧ ∫ x, ρ x = n) ∧
  ∀ (n : ℕ) (G : Fin d → E d → ℝ), (∀ᵐ x, 0 ≤ ρ x) → MemLp (fun x => √(ρ x)) 2 →
    WeakGrad (fun x => √(ρ x)) G → ∫ x, ρ x = n →
      TD 1 1 ρ ≤ (1 + 4 * π * n) ^ 2 * ∑ k, ∫ x, G k x ^ 2

/-- The density `(1 + |x|²/N^{2/d})^{-d}`. -/
def powN (d : ℕ) (N : ℝ) : E d → ℝ := fun x => (1 + ‖x‖ ^ 2 / N ^ (2 / d : ℝ)) ^ (-(d : ℝ))

/-- **The second term fails for determinants** (Theorem 1.1 of the paper, first density), `d ≥ 2`.
Let `ρ_N = (1 + |x|²/N^{2/d})^{-d}` with `∫ρ_N = n`.  There is `ε > 0` such that for infinitely
many `n` there are determinants of finite energy with the density `ρ_N`, all of them have `n`
orbitals, and the energy of each is at least
`c_TF ∫ρ_N^{1+2/d} + ((d-2)/(3d) + ε) ∫|∇ρ_N|²/(4ρ_N)`; expected was the same with `ε = 0`. -/
def DetPowerFails : Prop := ∀ d : ℕ, 2 ≤ d →
  0 < ∫ x, powN d 1 x ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ N : ℝ, N = n / ∫ x, powN d 1 x →
    (∃ t, IsDetEnergy 1 1 n (powN d N) t) ∧
    ∀ (m : ℕ) (t : ℝ), IsDetEnergy 1 1 m (powN d N) t → m = n ∧
      4 * π * d / (d + 2) * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) *
          (∫ x, powN d N x ^ (1 + 2 / d : ℝ)) +
        ((d - 2) / (3 * d) + ε) * ∫ x, ‖fderiv ℝ (powN d N) x‖ ^ 2 / (4 * powN d N x) ≤ t

/-- `T_S(ρ_N)` minus the first two terms, for `ρ_N(x) = e^{-π|x|²/N^{2/d}}`, which has the mass `N`.
The two terms are those of `errG` for `a = π`. -/
def errS (d : ℕ) (N : ℝ) : ℝ := TD 1 1 (gaussN d π N) -
  (4 * π * (d / (d + 2)) ^ (1 + d / 2 : ℝ) * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) * N +
    (d - 2) / 6 * π * N ^ (1 - 2 / d : ℝ))

/-- **Theorem G for determinants**, `d ≥ 2`, density `e^{-π|x|²/n^{2/d}}`, `n = 1, 2, 3, …`
orbitals.
There are determinants of finite energy for every `n ≥ 1`; the error `errS` after two terms is at
least `c n^{1-5/(2d)}` for some `c > 0` and infinitely many `n`; and it is not
`C n^{1-4/d} + o(n^{1-4/d})` for any real number `C`.

It is **not** said here that the first two terms are right, that is `errS = o(n^{1-2/d})`.  For
mixed states this is a part of `GaussianDensities`, and for determinants it is the statement
`Gaussians` in `NextOrder/OneTheorem/Plain/Definitions.lean`. -/
def DetGaussian : Prop := ∀ d : ℕ, 2 ≤ d →
  (∀ n : ℕ, 1 ≤ n → ∃ t, IsDetEnergy 1 1 n (gaussN d π n) t) ∧
  Large ints (errS d) (1 - 5 / (2 * d)) ∧
  ∀ C : ℝ, ¬ Small ints (fun N => errS d N - C * N ^ (1 - 4 / d : ℝ)) (1 - 4 / d)

/-- `T_S` minus the first two terms for `N` electrons, two spin states, kinetic operator `-½Δ`.  The
two terms are those of `errA`. -/
def errAS (a N : ℝ) : ℝ := TD 2 (1 / 2) (electrons a N) -
  (3 / 10 * (3 * π ^ 2) ^ (2 / 3 : ℝ) * (3 / 5) ^ (3 / 2 : ℝ) * (a / π) * N +
    a / 12 * N ^ (1 / 3 : ℝ))

/-- **Theorem G for determinants of `N` electrons** with spin, `N = 1, 2, 3, …`: the same for the
error `errAS`, with the orders `N^{1/6}` and `N^{-1/3}`.  Again it is **not** said here that the
first two terms are right; this is `OneTheorem.Atomic.GaussianAtomicNat`. -/
def DetElectrons : Prop := ∀ a : ℝ, 0 < a →
  (∀ n : ℕ, 1 ≤ n → ∃ t, IsDetEnergy 2 (1 / 2) n (electrons a n) t) ∧
  Large ints (errAS a) (1 / 6) ∧
  ∀ C : ℝ, ¬ Small ints (fun N => errAS a N - C * N ^ (-(1 / 3) : ℝ)) (-(1 / 3))

end NextOrder.Det.Plain
