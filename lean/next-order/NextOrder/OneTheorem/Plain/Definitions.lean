module

public import NextOrder.Plain.Definitions

/-!
# One theorem for mixed states and determinants, stated with Mathlib only

This file and `NextOrder/Plain/Definitions.lean` import nothing but Mathlib.  They can be read
without the rest of the project.  Sections 1 to 3, with the main theorem, do not use the second file
at all.  Nothing is proved here.  The proofs are in `NextOrder/OneTheorem/Plain/Theorems.lean` and
`NextOrder/OneTheorem/Plain/Periodic.lean`: the theorem `NextOrder.OneTheorem.Plain.name` proves
`NextOrder.OneTheorem.Plain.Name`.  **A reader should start with `MainWhole` and `Better`.**

| Printed (`writeup/one-theorem/main.pdf`) | Statement | Proof |
|---|---|---|
| Theorem 1.3(b), Corollary 1.4 | `MainWhole` | `mainWhole` |
| Theorem 1.3(b), without infima | `Better` | `better` |
| every number of particles is possible | `AlwaysOrbitals` | `alwaysOrbitals` |
| Proposition 1.2(i), three examples | `Members` | `members` |
| Corollary 1.7(i), Gaussians, with numbers | `Gaussians` | `gaussians` |
| Corollary 1.7(ii), `d = 3`, with numbers | `FishEye3` | `fishEye3` |
| Theorem 1.3(a), smooth positive densities | `MainPeriodic` | `mainPeriodic` |
| Theorem 1.3(c), whole space | `ExpansionWhole` | `expansionWhole` |
| Corollary 1.8 | `Electrons` | `electrons` |
| Corollary 1.7(ii) for electrons with spin | `FishElectrons` | `fishElectrons` |

The definitions, statements and proofs were written by a reviewer who had no part in the project
(`reviews/ONE-MEANING.md`, appendix), as a test of the statement file
`NextOrder/OneTheorem/Statement.lean`.  They differ from that file: orbitals as functions in place
of elements of `L²`, real numbers in place of `[0,∞]`, partial derivatives in the definition of the
class, and "for every `ε` there is `n₀`" in place of limits along filters.

## The question

For a density `ρ ≥ 0` on `ℝ^d` let `T(ρ)` be the lowest kinetic energy of fermions (no spin, kinetic
operator `-Δ`) with the density `ρ`, where mixed states are allowed, and `T_S(ρ)` the lowest kinetic
energy of Slater determinants with this density.  Always `T(ρ) ≤ T_S(ρ)`.  For slowly varying
densities `σ(x) = ρ(x/L)` with `n = ∫σ` particles `T(σ)` grows like `L^d`, and the gradient
correction to the leading term is of the order `L^{d-2}`.  **The theorem: for a large class of
densities the difference `T_S(σ) - T(σ)` is of smaller order than `L^{d-2}`.**  So both energies
have the same expansion up to and including the gradient correction.  There is no rate, and `n₀`
depends on `ρ`.

## Conventions of Lean

* A Bochner integral `∫` that does not converge has the value `0`.  The integrals in the definitions
  of energies are integrals of squares of functions in `L²`, or of products of two of them.
* The infimum `sInf` of the empty set is `0`.  It does not occur in the theorems: `MainWhole`,
  `Gaussians` and `Electrons` say that the sets of energies are not empty.  All energies are `≥ 0`.
* `ContDiff ℝ ∞` means `C^∞`.  `x ^ (s : ℝ)` is the usual power for `x > 0`.  `2 / d` in an exponent
  is a quotient of real numbers; `d - 2` in `L ^ (d - 2)` is a natural number, for `d ≥ 2`.
* `∀ᵐ x, p x` means that `p x` is true for almost every `x`.
* `EuclideanSpace.single k 1` is the unit vector `e_k`, `fderiv ℝ φ x v` the derivative of `φ` at
  `x` in the direction `v`, and `iteratedFDeriv ℝ n ρ x ![v₁, …, v_n]` the derivative of order `n`
  in these directions.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff Real

namespace NextOrder.OneTheorem.Plain

/-! ## 1. Determinants, mixed states and pure states -/

/-- `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- `g = ∂_k f` in the sense of distributions, and `g ∈ L²`. -/
def WeakDeriv (k : Fin d) (f g : E d → ℂ) : Prop :=
  MemLp g 2 ∧ ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single k 1) : ℝ) : ℂ) * f x = -∫ x, (φ x : ℂ) * g x

/-- The functions `u_i` are orthonormal in `L²(ℝ^d)`. -/
def ON {ι : Type} (u : ι → E d → ℂ) : Prop :=
  (∀ i, MemLp (u i) 2) ∧ (∀ i, ∫ x, ‖u i x‖ ^ 2 = 1) ∧
    ∀ i j, i ≠ j → ∫ x, (starRingEnd ℂ) (u i x) * u j x = 0

/-- `s = ∑ ∫|∇u_i|²` for `n` orthonormal functions `u_i ∈ H¹(ℝ^d)` with `∑ |u_i|² = ρ`: the kinetic
energy of a Slater determinant with the density `ρ`. -/
def Slater (n : ℕ) (ρ : E d → ℝ) (s : ℝ) : Prop :=
  ∃ (u : Fin n → E d → ℂ) (D : Fin n → Fin d → E d → ℂ),
    ON u ∧ (∀ i k, WeakDeriv k (u i) (D i k)) ∧ (∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x) ∧
      s = ∑ i, ∑ k, ∫ x, ‖D i k x‖ ^ 2

/-- `t = ∑ c_i ∫|∇u_i|²` for `u_1, u_2, …` orthonormal, `0 ≤ c_i ≤ 1`, `∑ c_i|u_i|² = ρ`: the
kinetic energy of a mixed state `γ = ∑ c_i |u_i⟩⟨u_i|` with the density `ρ`. -/
def Mixed (ρ : E d → ℝ) (t : ℝ) : Prop :=
  ∃ (c : ℕ → ℝ) (u : ℕ → E d → ℂ) (D : ℕ → Fin d → E d → ℂ),
    (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ON u ∧ (∀ i, 0 < c i → ∀ k, WeakDeriv k (u i) (D i k)) ∧
    (∀ᵐ x, HasSum (fun i => c i * ‖u i x‖ ^ 2) (ρ x)) ∧
      HasSum (fun i => c i * ∑ k, ∫ x, ‖D i k x‖ ^ 2) t

/-- `t = ∑_i ∫|∇_iΨ|²` for a normalised `Ψ ∈ H¹(ℝ^{dn})` that changes its sign if two particles are
exchanged and has the density `ρ`, that is `∑_i ∫_{x_i ∈ A} |Ψ|² = ∫_A ρ` for every Borel set `A`:
the kinetic energy of a pure state of `n` fermions with the density `ρ`. -/
def PureWave (n : ℕ) (ρ : E d → ℝ) (t : ℝ) : Prop :=
  ∃ (Ψ : (Fin n → E d) → ℂ) (G : Fin n → Fin d → (Fin n → E d) → ℂ),
    MemLp Ψ 2 ∧ ∫ x, ‖Ψ x‖ ^ 2 = 1 ∧
    (∀ i j, i ≠ j → ∀ᵐ x : Fin n → E d, Ψ (fun l => x (Equiv.swap i j l)) = -Ψ x) ∧
    (∀ A : Set (E d), MeasurableSet A →
      ∑ i, ∫ x in {x : Fin n → E d | x i ∈ A}, ‖Ψ x‖ ^ 2 = ∫ x in A, ρ x) ∧
    (∀ i k, MemLp (G i k) 2 ∧ ∀ φ : (Fin n → E d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x (Pi.single i (EuclideanSpace.single k 1)) : ℝ) : ℂ) * Ψ x =
        -∫ x, (φ x : ℂ) * G i k x) ∧
    t = ∑ i, ∑ k, ∫ x, ‖G i k x‖ ^ 2

/-- `T_S(ρ)`, the lowest kinetic energy of determinants of `n` orbitals with the density `ρ`. -/
def TS (n : ℕ) (ρ : E d → ℝ) : ℝ := sInf {s | Slater n ρ s}

/-- `T_pure(ρ)`, the lowest kinetic energy of pure states of `n` particles with the density `ρ`. -/
def TP (n : ℕ) (ρ : E d → ℝ) : ℝ := sInf {s | PureWave n ρ s}

/-- `T(ρ)`, the lowest kinetic energy of mixed states with the density `ρ`. -/
def TM (ρ : E d → ℝ) : ℝ := sInf {t | Mixed ρ t}

/-! ## 2. The main theorem -/

/-- **The class of densities**: `ρ ∈ C^∞`, `ρ > 0`;
`⟨x⟩^n |∂_{r_1}⋯∂_{r_n}ρ(x)| ≤ C ρ(x)^{1-δ}` for all `n`, all `r_1, …, r_n` and all `δ > 0`, with
`⟨x⟩ = (1+|x|²)^{1/2}` and `C` independent of `x`; and `∑ x_i ∂_iρ ≤ -(d+κ)ρ` far out, for some
`κ > 0`. -/
def ClassD (ρ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
  (∀ (n : ℕ) (r : Fin n → Fin d) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ x,
    √(1 + ‖x‖ ^ 2) ^ n * |iteratedFDeriv ℝ n ρ x fun i => EuclideanSpace.single (r i) 1| ≤
      C * ρ x ^ (1 - δ)) ∧
  ∃ κ r₀ : ℝ, 0 < κ ∧ ∀ x, r₀ ≤ ‖x‖ →
    ∑ i, x i * fderiv ℝ ρ x (EuclideanSpace.single i 1) ≤ -(d + κ) * ρ x

/-- **The main theorem in the whole space** (Theorem 1.3(b) and Corollary 1.4).  Let `d ≥ 2`, `ρ` in
the class, and `ε > 0`.  There is `n₀` such that for every integer `n ≥ n₀`, with the length `L` for
which `σ(x) = ρ(x/L)` has the integral `n`, that is `L^d ∫ρ = n`:

* there are determinants, pure states and mixed states with the density `σ` and with finite energy;
* `T(σ) ≤ T_pure(σ) ≤ T_S(σ) ≤ T(σ) + ε L^{d-2}`. -/
def MainWhole : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ρ : E d → ℝ, ClassD ρ →
  Integrable ρ ∧ 0 < ∫ x, ρ x ∧
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : ℝ, 0 < L → L ^ d * ∫ x, ρ x = n →
    ∀ σ : E d → ℝ, (∀ x, σ x = ρ (L⁻¹ • x)) →
      ((∃ s, Slater n σ s) ∧ (∃ s, PureWave n σ s) ∧ ∃ t, Mixed σ t) ∧
      TM σ ≤ TP n σ ∧ TP n σ ≤ TS n σ ∧ TS n σ ≤ TM σ + ε * L ^ (d - 2)

/-- **The upper bound without infima**: for every `n ≥ n₀` there are `n` orthonormal orbitals with
the density `ρ(·/L)`, `L^d ∫ρ = n`, whose kinetic energy is at most `ε L^{d-2}` above the energy of
**every** mixed state with this density. -/
def Better : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ρ : E d → ℝ, ClassD ρ → ∀ ε : ℝ, 0 < ε →
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : ℝ, 0 < L → L ^ d * ∫ x, ρ x = n →
    ∃ s, Slater n (fun x => ρ (L⁻¹ • x)) s ∧
      ∀ t, Mixed (fun x => ρ (L⁻¹ • x)) t → s ≤ t + ε * L ^ (d - 2)

/-- **Every number of particles**: for every density of the class and every `n ≥ 1` there are `n`
orthonormal functions in `H¹` with the density `ρ(·/L)`, `L^d ∫ρ = n`. -/
def AlwaysOrbitals : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ρ : E d → ℝ, ClassD ρ → ∀ n : ℕ, 1 ≤ n →
  ∃ L : ℝ, 0 < L ∧ L ^ d * ∫ x, ρ x = n ∧ ∃ s, Slater n (fun x => ρ (L⁻¹ • x)) s

/-- **What is in the class**: the Gaussians `e^{-a|x|²}`, `a > 0`; the powers `(1+|x|²)^{-s}`
exactly for `s > d/2`; in particular `(1+|x|²)^{-d}`.  (More examples:
`NextOrder.OneTheorem.ClassDExamples` and `ClassDClosed`.) -/
def Members : Prop := ∀ d : ℕ, 2 ≤ d →
  (∀ a : ℝ, 0 < a → ClassD fun x : E d => Real.exp (-(a * ‖x‖ ^ 2))) ∧
  (∀ s : ℝ, (ClassD fun x : E d => (1 + ‖x‖ ^ 2) ^ (-s)) ↔ (d : ℝ) / 2 < s) ∧
  ClassD (fun x : E d => ((1 + ‖x‖ ^ 2) ^ d)⁻¹)

/-! ## 3. Two examples with numbers -/

/-- **Gaussians**, `n = 1, 2, 3, …` particles with the density `e^{-π|x|²/n^{2/d}}`, whose integral
is `n`.  The lowest energies of determinants and of pure states are
`4π (d/(d+2))^{1+d/2} Γ(1+d/2)^{2/d} n + ((d-2)π/6) n^{1-2/d} + o(n^{1-2/d})`.  These are the
Thomas-Fermi energy and the expected gradient correction. -/
def Gaussians : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  ∀ σ : E d → ℝ, (∀ x, σ x = Real.exp (-(π * ‖x‖ ^ 2 / (n : ℝ) ^ (2 / d : ℝ)))) →
    ∀ e : ℝ,
      e = 4 * π * (d / (d + 2)) ^ (1 + d / 2 : ℝ) * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) * n +
        (d - 2) * π / 6 * (n : ℝ) ^ (1 - 2 / d : ℝ) →
    ∫ x, σ x = n ∧ (∃ s, Slater n σ s) ∧
      |TS n σ - e| ≤ ε * (n : ℝ) ^ (1 - 2 / d : ℝ) ∧ |TP n σ - e| ≤ ε * (n : ℝ) ^ (1 - 2 / d : ℝ)

/-- `(T_S - B)/P` for `n` orbitals with the density `σ = (1+|x|²/L²)^{-3}` on `ℝ³`, where `L` is
such that `∫σ = n`: `B = (3/5)(6π²)^{2/3} ∫σ^{5/3}` is the Thomas-Fermi energy, and
`P = ∫|∇σ|²/(4σ)`. -/
def quot3 (n : ℕ) : ℝ :=
  let L : ℝ := (4 * n / π ^ 2) ^ (1 / 3 : ℝ)
  let σ : E 3 → ℝ := fun x => ((1 + ‖x‖ ^ 2 / L ^ 2) ^ 3)⁻¹
  (TS n σ - 3 / 5 * (6 * π ^ 2) ^ (2 / 3 : ℝ) * ∫ x, σ x ^ (5 / 3 : ℝ)) /
    ∫ x, ‖fderiv ℝ σ x‖ ^ 2 / (4 * σ x)

/-- **The density `(1+|x|²)^{-3}` on `ℝ³`.**  As `n → ∞`, the quotient `(T_S - B)/P` is bounded, and
the limits of its subsequences are exactly the numbers in `[7/135, 31/135]`.  Expected was the one
limit `(d-2)/(3d) = 15/135`. -/
def FishEye3 : Prop :=
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |quot3 n| ≤ C) ∧
  ∀ l : ℝ, (∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (fun j => quot3 (v j)) atTop (𝓝 l)) ↔
    7 / 135 ≤ l ∧ l ≤ 31 / 135

/-! ## 4. Periodic densities: determinants with infinitely many orbitals -/

/-- `s` is the energy per cell of a determinant with finitely or countably many orbitals `u_i`,
orthonormal in `L²(ℝ^d)`, whose closed span is invariant under the translations by `Λℤ^d`, and with
`∑|u_i|² = ρ`; that is `s = ∑_i ∫_{[0,Λ)^d} |∇u_i|²`.

The invariance is written with Parseval's identity: `u_i(· - Λm)` has the norm `1`, and it lies in
the closed span of the `u_j` if and only if `∑_j |⟨u_j, u_i(· - Λm)⟩|² = 1`. -/
def CellSlater (Λ : ℝ) (ρ : E d → ℝ) (s : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (u : ι → E d → ℂ) (D : ι → Fin d → E d → ℂ),
    ON u ∧
    (∀ i (m : Fin d → ℤ), HasSum (fun j =>
      ‖∫ x, (starRingEnd ℂ) (u j x) * u i (x - NextOrder.Plain.latticeVector Λ m)‖ ^ 2) 1) ∧
    (∀ i k, (∀ K : Set (E d), IsCompact K → MemLp (D i k) 2 (volume.restrict K)) ∧
      ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single k 1) : ℝ) : ℂ) * u i x =
          -∫ x, (φ x : ℂ) * D i k x) ∧
    (∀ᵐ x, HasSum (fun i => ‖u i x‖ ^ 2) (ρ x)) ∧
    HasSum (fun i => ∑ k, ∫ x in NextOrder.Plain.cell d Λ, ‖D i k x‖ ^ 2) s

/-- **Periodic densities** (Theorem 1.3(a)).  Let `d ≥ 2` and `ρ` smooth, positive and
`Λℤ^d`-periodic.  Every energy per cell of a mixed periodic state is reached by determinants with
infinitely many orbitals, up to any `ε > 0`.  This holds for every such `ρ`, not only for slowly
varying ones.

`NextOrder.Plain.IsEnergyPerCell` are the energies per cell of mixed states.  The opposite
inequality is trivial in mathematics, because a determinant is a mixed state.  In the project it is
proved for projections (`mixedLeDet`); that the projection onto the closed span of the `u_i` has the
energy per cell of `CellSlater` is not proved in Lean.

Nothing is said here about `n` orbitals on a torus. -/
def MainPeriodic : Prop := ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 0 < Λ → ∀ ρ : E d → ℝ,
  NextOrder.Plain.RegularPeriodic Λ ρ → (∃ t, NextOrder.Plain.IsEnergyPerCell Λ ρ t) ∧
    ∀ t, NextOrder.Plain.IsEnergyPerCell Λ ρ t → ∀ ε : ℝ, 0 < ε → ∃ s, CellSlater Λ ρ s ∧ s ≤ t + ε

/-! ## 5. The common expansion

`NextOrder.Plain.potential`, `IsFlow`, `IsSignExponent`, `J`, `trial`, `B`, `P`, `β` are the
definitions of `NextOrder/Plain/Definitions.lean`: `W = (ρ/L₀)^{2/d}`, the flow of the classical
Hamiltonian `|p|² - W(x)`, the sign exponent of its closed orbits, the functional `J_h`, which
contains only these closed orbits and `W`, and its trial functions. -/

/-- **The expansion of all three energies** (Theorem 1.3(c) and Corollary 1.4, whole space).  Let
`Φ` be the flow of `|p|² - W`, `μ` the sign exponent, `h = 1/L`.  The maximum of `J_h` exists for
every `h > 0`.  For `L → ∞` with `L^d ∫ρ = n ∈ ℕ` the numbers `T_S(σ)`, `T_pure(σ)` and `T(σ)`,
`σ = ρ(·/L)`, are all equal to
`L^d B(ρ) + L^{d-2} { β_d P(ρ) + max_V J_h(V) } + o(L^{d-2})`. -/
def ExpansionWhole : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ρ : E d → ℝ, ClassD ρ →
  ∀ W, W = NextOrder.Plain.potential ρ →
  ∀ Φ, NextOrder.Plain.IsFlow W Φ → ∀ μ, NextOrder.Plain.IsSignExponent univ W Φ μ →
  (∀ h : ℝ, 0 < h → ∃ V ∈ NextOrder.Plain.trial univ W,
    IsMaxOn (NextOrder.Plain.J univ W Φ μ h) (NextOrder.Plain.trial univ W) V) ∧
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : ℝ, 0 < L → L ^ d * ∫ x, ρ x = n →
    ∀ V ∈ NextOrder.Plain.trial univ W,
      IsMaxOn (NextOrder.Plain.J univ W Φ μ L⁻¹) (NextOrder.Plain.trial univ W) V →
      ∀ e : ℝ, e = L ^ d * NextOrder.Plain.B univ ρ + L ^ (d - 2) *
          (NextOrder.Plain.β d * NextOrder.Plain.P univ ρ + NextOrder.Plain.J univ W Φ μ L⁻¹ V) →
        |TS n (fun x => ρ (L⁻¹ • x)) - e| ≤ ε * L ^ (d - 2) ∧
        |TP n (fun x => ρ (L⁻¹ • x)) - e| ≤ ε * L ^ (d - 2) ∧
        |TM (fun x => ρ (L⁻¹ • x)) - e| ≤ ε * L ^ (d - 2)

/-! ## 6. Electrons: `d = 3`, kinetic operator `-½Δ`, two spin states -/

/-- `s = ½ ∑ ∫|∇u_i|²` for `n` orthonormal spin orbitals `u_i ∈ H¹(ℝ³; ℂ²)` with `∑ |u_i|² = ρ`,
summed over the spin. -/
def SpinSlater (n : ℕ) (ρ : E 3 → ℝ) (s : ℝ) : Prop :=
  ∃ (u : Fin n → E 3 → EuclideanSpace ℂ (Fin 2))
    (D : Fin n → Fin 3 → E 3 → EuclideanSpace ℂ (Fin 2)),
    (∀ i, MemLp (u i) 2) ∧
    (∀ i j, ∫ x, inner ℂ (u i x) (u j x) = if i = j then (1 : ℂ) else 0) ∧
    (∀ i k, MemLp (D i k) 2 ∧ ∀ φ : E 3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (fderiv ℝ φ x (EuclideanSpace.single k 1)) • u i x = -∫ x, φ x • D i k x) ∧
    (∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x) ∧ s = 1 / 2 * ∑ i, ∑ k, ∫ x, ‖D i k x‖ ^ 2

/-- The Kohn-Sham kinetic energy of `n` electrons, as an infimum over determinants. -/
def TKS (n : ℕ) (ρ : E 3 → ℝ) : ℝ := sInf {s | SpinSlater n ρ s}

/-- **Atomic units** (Corollary 1.8), every large number `n` of electrons, even or odd: there are
determinants of finite energy with the density `ρ(·/L)`, `L³ ∫ρ = n`, and
`T_S = L³ (3/10)(3π²)^{2/3} ∫ρ^{5/3} + L { (1/72) ∫|∇ρ|²/ρ + max_V J_h(V) } + o(L)`, where `J_h` is
the functional for the density `ρ/2`, and `h = 1/L`. -/
def Electrons : Prop := ∀ ρ : E 3 → ℝ, ClassD ρ →
  ∀ W, W = NextOrder.Plain.potential (fun x => 1 / 2 * ρ x) →
  ∀ Φ, NextOrder.Plain.IsFlow W Φ → ∀ μ, NextOrder.Plain.IsSignExponent univ W Φ μ →
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : ℝ, 0 < L → L ^ 3 * ∫ x, ρ x = n →
    (∃ s, SpinSlater n (fun x => ρ (L⁻¹ • x)) s) ∧
    ∀ V ∈ NextOrder.Plain.trial univ W,
      IsMaxOn (NextOrder.Plain.J univ W Φ μ L⁻¹) (NextOrder.Plain.trial univ W) V →
      |TKS n (fun x => ρ (L⁻¹ • x)) -
          (L ^ 3 * (3 / 10 * (3 * π ^ 2) ^ (2 / 3 : ℝ)) * ∫ x, ρ x ^ (5 / 3 : ℝ)) -
        L * (1 / 72 * (∫ x, ‖gradient ρ x‖ ^ 2 / ρ x) + NextOrder.Plain.J univ W Φ μ L⁻¹ V)| ≤ ε * L

/-- The coefficient of the gradient term `n^{1/3} ∫|∇ρ|²/ρ` for `n` electrons with the density
`ρ(x/n^{1/3})`, `ρ = (4/π²)(1+|x|²)^{-3}`, `∫ρ = 1`.  Expected: `1/72 = 15/1080`. -/
def coeffE (n : ℕ) : ℝ :=
  let ρ : E 3 → ℝ := fun x => 4 / π ^ 2 * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹
  (TKS n (fun x => ρ (((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ • x)) -
      n * (3 / 10 * (3 * π ^ 2) ^ (2 / 3 : ℝ)) * ∫ x, ρ x ^ (5 / 3 : ℝ)) /
    ((n : ℝ) ^ (1 / 3 : ℝ) * ∫ x, ‖gradient ρ x‖ ^ 2 / ρ x)

/-- **The same density for electrons with spin**: the coefficient is bounded, and the limits of its
subsequences are exactly the numbers in `[7/1080, 31/1080]`. -/
def FishElectrons : Prop :=
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |coeffE n| ≤ C) ∧
  ∀ l : ℝ, (∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (fun j => coeffE (v j)) atTop (𝓝 l)) ↔
    7 / 1080 ≤ l ∧ l ≤ 31 / 1080

end NextOrder.OneTheorem.Plain
