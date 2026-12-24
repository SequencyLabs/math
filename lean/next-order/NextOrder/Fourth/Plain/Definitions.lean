module

public import Mathlib

/-!
# The results of the fourth-order part, stated with Mathlib only

This file can be read without the rest of the project.  It imports Mathlib and nothing else.  It
contains definitions in the language of textbooks and, in Section 2, the results as closed
propositions `def Name : Prop`.  Nothing is proved here.  The proofs are in
`NextOrder/Fourth/Plain/Theorems.lean`: the theorem `NextOrder.Fourth.Plain.name` proves
`NextOrder.Fourth.Plain.Name`.

| Theorem | Statement | Proof |
|---|---|---|
| G, every `d ≥ 2`, real and integer particle numbers | `GaussianDensities` | `gaussianDensities` |
| G, electrons in atomic units | `GaussianElectrons` | `gaussianElectrons` |
| R, parallel rods, `d = 3` | `ParallelRods` | `parallelRods` |
| R, discs in the plane | `Discs` | `discs` |
| E, periodic densities of one variable | `OneCoordinate` | `oneCoordinate` |

The definitions and propositions were written by a reviewer who had no part in the project
(`reviews/FOURTH-MEANING.md`), as a test of the statement file `NextOrder/Fourth/Statement.lean`.
They differ from that file: orbitals in place of operators; closed numbers in place of the first two
terms for Gaussian densities; statements with `ε`, `N₀` and `h₀` in place of `limsup` and `=o`.  A
second reader compared them with the text of the paper, and derived the statements of that file from
them (`reviews/FOURTH-PLAIN.md`).  There is one difference in content: `GaussianElectrons` is about
whole numbers `N` only.  For its first part the theorem for real `N` is `electrons_real`; the other
two parts for whole numbers imply those for real `N`.

## The question

For a density `ρ ≥ 0` on `ℝ^d` let `T(ρ)` be the lowest kinetic energy of fermions with the
density `ρ`, that is the infimum over mixed states (not only over Slater determinants).  For slowly
varying densities, `ρ(h x)` or equivalently `ρ(x)/h^d` with `h ↓ 0`, the formal gradient expansion
begins with three terms: the one of Thomas and Fermi, the gradient correction, which is smaller by
the factor `h²`, and a term that is smaller by the factor `h⁴`.  For Gaussian densities and for the
rods the second term is right, and there is **no** right third term, because the error after two
terms is too large.  For periodic densities of one variable the third term is right; for `d = 3` it
is the one of Hodges.

## Conventions of Lean

* A Bochner integral `∫` that does not converge has the value `0`.  This does not happen here: the
  integrands of the results are Gaussian or continuous on a bounded cell, and those of Section 1 are
  products of two functions in `L²`.  (Where the occupation number `n_i` is `0`, nothing is assumed
  about `D_i`, and the integral is multiplied by `0`.)
* The infimum `sInf` of the empty set, or of a set without a lower bound, is `0`.  This does not
  happen either: the sets of energies are not empty (`isEnergy_nonempty`,
  `isEnergyPerCell_nonempty`) and contain only numbers `≥ 0`.  `T_eq` and `Tcell_eq` say that the
  infima are those over all operators `0 ≤ γ ≤ 1` with the density `ρ`.
* `ContDiff ℝ ∞` means `C^∞`.  `x ^ (s : ℝ)` is the usual power for `x > 0`.
* `2 / d`, `1 / d` and so on are quotients of real numbers.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Real

namespace NextOrder.Fourth.Plain

variable {d : ℕ}

/-! ## 1. The energies, in terms of orbitals -/

/-- The Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `D = ∇ψ` in the sense of distributions, with `D ∈ L²`: `∫ (∂_k φ) ψ = - ∫ φ D_k` for every
`φ ∈ C_c^∞(ℝ^d)`.  The values are complex numbers or vectors with several spin components. -/
def WeakGrad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : E d → F) (D : Fin d → E d → F) : Prop :=
  ∀ k, MemLp (D k) 2 ∧ ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (fderiv ℝ φ x (EuclideanSpace.single k 1)) • ψ x = -∫ x, φ x • D k x

/-- `t = ∑ n_i κ ∫ |∇ψ_i|²` for occupation numbers `0 ≤ n_i ≤ 1` and orthonormal orbitals `ψ_i` with
`q` spin components such that `∑ n_i |ψ_i(x)|² = ρ(x)`: the kinetic energy of a mixed state with the
density `ρ`, for `q` spin states and the kinetic operator `-κΔ`. -/
def IsEnergy (q : ℕ) (κ : ℝ) (ρ : E d → ℝ) (t : ℝ) : Prop :=
  ∃ (n : ℕ → ℝ) (ψ : ℕ → E d → EuclideanSpace ℂ (Fin q))
    (D : ℕ → Fin d → E d → EuclideanSpace ℂ (Fin q)),
    (∀ i, 0 ≤ n i ∧ n i ≤ 1) ∧ (∀ i, MemLp (ψ i) 2) ∧
    (∀ i j, ∫ x, ∑ s, (starRingEnd ℂ) (ψ i x s) * ψ j x s = if i = j then 1 else 0) ∧
    (∀ i, 0 < n i → WeakGrad (ψ i) (D i)) ∧
    (∀ᵐ x, HasSum (fun i => n i * ∑ s, ‖ψ i x s‖ ^ 2) (ρ x)) ∧
    HasSum (fun i => n i * (κ * ∑ k, ∫ x, ∑ s, ‖D i k x s‖ ^ 2)) t

/-- `T(ρ)`, the lowest kinetic energy with the density `ρ`: `q` spin states, kinetic operator
`-κΔ`. -/
def T (q : ℕ) (κ : ℝ) (ρ : E d → ℝ) : ℝ := sInf {t | IsEnergy q κ ρ t}

/-- The cell `[0,Λ)^d`. -/
def cell (d : ℕ) (Λ : ℝ) : Set (E d) := {x | ∀ i, 0 ≤ x i ∧ x i < Λ}

/-- The lattice vector `Λk`, `k ∈ ℤ^d`. -/
def lat (Λ : ℝ) (k : Fin d → ℤ) : E d := WithLp.toLp 2 fun i => Λ * k i

/-- `t` is the kinetic energy per cell of the periodic state
`γ = ∑_{k,n} |g_n(·-Λk)⟩⟨g_n(·-Λk)| ≤ 1` with the density `ρ` (no spin, kinetic operator `-Δ`).
The second condition says `γ ≤ 1` (Bessel's inequality).

This form of `γ` is no restriction: the infimum is the same as over all operators `0 ≤ γ ≤ 1` that
commute with the translations by `Λℤ^d` (`Tcell_eq`). -/
def IsEnergyPerCell (Λ : ℝ) (ρ : E d → ℝ) (t : ℝ) : Prop :=
  ∃ (g : ℕ → E d → ℂ) (D : ℕ → Fin d → E d → ℂ),
    (∀ n, MemLp (g n) 2 ∧ WeakGrad (g n) (D n)) ∧
    (∀ f : E d → ℂ, MemLp f 2 → ∀ s : Finset ((Fin d → ℤ) × ℕ),
      ∑ p ∈ s, ‖∫ x, (starRingEnd ℂ) (g p.2 (x - lat Λ p.1)) * f x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2) ∧
    (∀ᵐ x, HasSum (fun p : (Fin d → ℤ) × ℕ => ‖g p.2 (x - lat Λ p.1)‖ ^ 2) (ρ x)) ∧
    HasSum (fun n => ∑ k, ∫ x, ‖D n k x‖ ^ 2) t

/-- `T(ρ)` per cell, for a `Λℤ^d`-periodic density. -/
def Tcell (Λ : ℝ) (ρ : E d → ℝ) : ℝ := sInf {t | IsEnergyPerCell Λ ρ t}

/-! ## 2. The results -/

/-- `f(N) = o(N^s)` for `N → ∞` in the set `l`, literally. -/
def Small (l : Set ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ N ∈ l, N₀ ≤ N → |f N| ≤ ε * N ^ s

/-- `f(N) ≥ c N^s` for one `c > 0` and arbitrarily large `N` in the set `l`. -/
def Large (l : Set ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℝ, ∃ N ∈ l, N₀ ≤ N ∧ c * N ^ s ≤ f N

/-- The integers `0, 1, 2, …` as real numbers. -/
def ints : Set ℝ := range fun n : ℕ => (n : ℝ)

/-- The Gaussian density `ρ_N(x) = e^{-a|x|²/N^{2/d}}`.  Its integral is `N (π/a)^{d/2}`. -/
def gaussN (d : ℕ) (a N : ℝ) : E d → ℝ := fun x => Real.exp (-(a * ‖x‖ ^ 2 / N ^ (2 / d : ℝ)))

/-- The error after two terms, `T(ρ_N)` minus the sum
`4π (d/(d+2))^{1+d/2} Γ(1+d/2)^{2/d} (π/a)^{d/2} N + ((d-2)/6) a (π/a)^{d/2} N^{1-2/d}`,
without spin, kinetic operator `-Δ`. -/
def errG (d : ℕ) (a N : ℝ) : ℝ :=
  T 1 1 (gaussN d a N) -
    (4 * π * (d / (d + 2)) ^ (1 + d / 2 : ℝ) * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) *
        (π / a) ^ (d / 2 : ℝ) * N +
      (d - 2) / 6 * a * (π / a) ^ (d / 2 : ℝ) * N ^ (1 - 2 / d : ℝ))

/-- **Theorem G.**  For every `d ≥ 2` and `a > 0` the error `errG` after two terms

* is `o(N^{1-2/d})`: the first two terms are right;
* is at least `c N^{1-5/(2d)}`, for some `c > 0` and arbitrarily large `N`;
* is not `C N^{1-4/d} + o(N^{1-4/d})`, for any real number `C`: no coefficient of the fourth order
  is right.

For `a = π` the integral of `ρ_N` is `N`, the number of particles, and the last two statements are
true for `N → ∞` through the integers.  This is no restriction to a special `a`: for every `a` the
function `ρ_N` is the one for `a = π` with `N (π/a)^{d/2}`, the number of particles, in place of
`N`. -/
def GaussianDensities : Prop := ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a →
  (∀ N : ℝ, 0 < N → ∫ x, gaussN d a N x = N * (π / a) ^ (d / 2 : ℝ)) ∧
  Small univ (errG d a) (1 - 2 / d) ∧
  Large univ (errG d a) (1 - 5 / (2 * d)) ∧
  (∀ C : ℝ, ¬ Small univ (fun N => errG d a N - C * N ^ (1 - 4 / d : ℝ)) (1 - 4 / d)) ∧
  (a = π → Large ints (errG d a) (1 - 5 / (2 * d)) ∧
    ∀ C : ℝ, ¬ Small ints (fun N => errG d a N - C * N ^ (1 - 4 / d : ℝ)) (1 - 4 / d))

/-- The density of `N` electrons `(a/π)^{3/2} e^{-a|x|²/N^{2/3}}` on `ℝ³`. -/
def electrons (a N : ℝ) : E 3 → ℝ :=
  fun x => (a / π) ^ (3 / 2 : ℝ) * Real.exp (-(a * ‖x‖ ^ 2 / N ^ (2 / 3 : ℝ)))

/-- The error after two terms in atomic units (two spin states, kinetic operator `-½Δ`): the energy
minus the sum `(3/10)(3π²)^{2/3} (3/5)^{3/2} (a/π) N + (a/12) N^{1/3}`. -/
def errA (a N : ℝ) : ℝ :=
  T 2 (1 / 2) (electrons a N) -
    (3 / 10 * (3 * π ^ 2) ^ (2 / 3 : ℝ) * (3 / 5) ^ (3 / 2 : ℝ) * (a / π) * N +
      a / 12 * N ^ (1 / 3 : ℝ))

/-- **Theorem G for `N` electrons**, `N ∈ ℕ`.  The error `errA` is `o(N^{1/3})`; it is at least
`c N^{1/6}` for some `c > 0` and arbitrarily large `N`; and it is not `C N^{-1/3} + o(N^{-1/3})` for
any real number `C`.

The last two statements for integers imply those for real `N → ∞`.  For real `N` the first one is
the theorem `electrons_real`. -/
def GaussianElectrons : Prop := ∀ a : ℝ, 0 < a →
  (∀ N : ℕ, 0 < N → ∫ x, electrons a N x = N) ∧
  Small ints (errA a) (1 / 3) ∧ Large ints (errA a) (1 / 6) ∧
  ∀ C : ℝ, ¬ Small ints (fun N => errA a N - C * N ^ (-(1 / 3) : ℝ)) (-(1 / 3))

/-- `w = 1 + 5 e^{-1/(1-r)}` in the discs of radius `1` about the points of `6ℤ²`, where `r` is the
square of the distance to the centre; and `w = 1` elsewhere.  There is exactly one such function,
because the discs do not overlap: `NextOrder.Fourth.rodWell` is one (`Checks.rodsExplicit`), and
there is no other one (`existsUnique_isWell`). -/
def IsWell (w : ℝ → ℝ → ℝ) : Prop :=
  (∀ (m n : ℤ) (s t : ℝ), (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2 < 1 →
    w s t = 1 + 5 * Real.exp (-(1 / (1 - ((s - 6 * m) ^ 2 + (t - 6 * n) ^ 2))))) ∧
  ∀ s t : ℝ, (∀ m n : ℤ, 1 ≤ (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2) → w s t = 1

/-- The error after two terms for a `6ℤ³`-periodic density, per cell:
`h⁵ T(ρ/h³) - (3/5)(6π²)^{2/3} ∫ρ^{5/3} - (h²/36) ∫|∇ρ|²/ρ`. -/
def errR (ρ : E 3 → ℝ) (h : ℝ) : ℝ :=
  h ^ 5 * Tcell 6 (fun x => ρ x / h ^ 3) -
    (3 / 5 * (6 * π ^ 2) ^ (2 / 3 : ℝ) * ∫ x in cell 3 6, ρ x ^ (5 / 3 : ℝ)) -
      h ^ 2 * (1 / 36 * ∫ x in cell 3 6, ‖gradient ρ x‖ ^ 2 / ρ x)

/-- **Theorem R, parallel rods.**  Let `ρ(x) = α w(x₁,x₂)^{3/2}` on `ℝ³` with `α > 0`.  The error
`errR` after two terms is `o(h²)`; it is at least `c h^{7/2}` for some `c > 0` and arbitrarily small
`h`; and it is not `C h⁴ + o(h⁴)` for any real number `C`. -/
def ParallelRods : Prop := ∀ w : ℝ → ℝ → ℝ, IsWell w → ∀ α : ℝ, 0 < α → ∀ ρ : E 3 → ℝ,
  (∀ x, ρ x = α * w (x 0) (x 1) ^ (3 / 2 : ℝ)) →
    (∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → |errR ρ h| ≤ ε * h ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ h, 0 < h ∧ h < h₀ ∧ c * h ^ (7 / 2 : ℝ) ≤ errR ρ h) ∧
    ∀ C : ℝ, ¬ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ →
      |errR ρ h - C * h ^ 4| ≤ ε * h ^ 4

/-- **Theorem R, discs in the plane.**  Let `ρ(x) = α w(x₁,x₂)` on `ℝ²` with `α > 0`.  Then
`h⁴ T(ρ/h²) ≥ 2π ∫ρ² + c h³` per cell, for some `c > 0` and arbitrarily small `h`.  (In the plane
the second term of the expansion is `0`.  It is not known, and not claimed, that this is right for
these densities.) -/
def Discs : Prop := ∀ w : ℝ → ℝ → ℝ, IsWell w → ∀ α : ℝ, 0 < α → ∀ ρ : E 2 → ℝ,
  (∀ x, ρ x = α * w (x 0) (x 1)) →
    ∃ c : ℝ, 0 < c ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ h, 0 < h ∧ h < h₀ ∧
      2 * π * (∫ x in cell 2 6, ρ x ^ 2) + c * h ^ 3 ≤ h ^ 4 * Tcell 6 fun x => ρ x / h ^ 2

/-- **Theorem E.**  Let `d ≥ 2`, and let `r > 0` be a smooth function of one real variable with the
period `Λ`.  For the density `ρ(x) = r(x_i)` on `ℝ^d` the energy per cell satisfies
`h^{d+2} T(ρ/h^d) = Λ^{d-1} (b₀ + h² b₂ + h⁴ b₄) + O(h⁵)` with

* `b₀ = (4π d/(d+2)) Γ(1+d/2)^{2/d} ∫ r^{1+2/d}`,
* `b₂ = ((d-2)/(12d)) ∫ r'²/r`,
* `b₄ = (d-2)(d+1)/(360 d) · 1/(4π Γ(1+d/2)^{2/d}) ·`
  `∫ r^{1-2/d} { (r''/r)² - ((d+6)/(2(d+1))) r'' r'²/r³ + (1/d) r'⁴/r⁴ }`,

all integrals over one period.  `Λ^{d-1} b₄` is the coefficient `T₄(ρ)` of the text.  For `d = 3` it
is the one of Hodges, and it is positive if `r` is not constant
(`NextOrder.Fourth.hodgesCoeff_pos`).  For `d = 2` both `b₂` and `b₄` are `0`. -/
def OneCoordinate : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (Λ : ℝ) (r : ℝ → ℝ) (i : Fin d), 0 < Λ →
  ContDiff ℝ ∞ r → (∀ s, 0 < r s) → (∀ s, r (s + Λ) = r s) →
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ →
      |h ^ (d + 2) * Tcell Λ (fun x : E d => r (x i) / h ^ d) - Λ ^ (d - 1) *
        (4 * π * d / (d + 2) * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) *
            (∫ s in (0 : ℝ)..Λ, r s ^ (1 + 2 / d : ℝ)) +
          h ^ 2 * ((d - 2) / (12 * d) * ∫ s in (0 : ℝ)..Λ, deriv r s ^ 2 / r s) +
          h ^ 4 * ((d - 2) * (d + 1) / (360 * d) / (4 * π * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ)) *
            ∫ s in (0 : ℝ)..Λ, r s ^ (1 - 2 / d : ℝ) * ((deriv (deriv r) s / r s) ^ 2 -
              (d + 6) / (2 * (d + 1)) * (deriv (deriv r) s * deriv r s ^ 2 / r s ^ 3) +
              1 / d * (deriv r s ^ 4 / r s ^ 4))))| ≤ C * h ^ 5

end NextOrder.Fourth.Plain
