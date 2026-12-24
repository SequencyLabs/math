/-
Slater determinants: the statement file.  Definitions and `Prop`s only.  Nothing is proved here and
nothing is assumed.
-/
module

public import NextOrder.Statement

/-!
# Slater determinants: definitions and statements

`NextOrder/Statement.lean` treats the lowest kinetic energy `T(ρ)` of mixed states: `0 ≤ γ ≤ 1`
with the density `ρ`.  This file defines the lowest kinetic energy `T_S(ρ)` of **determinants** and
states the results about it.

| Object | Here | For mixed states (`Statement.lean`) |
|---|---|---|
| `T_S(ρ) ∈ [0,∞]` | `kineticDetE` | `kineticE` |
| `T_S(ρ)`, `T_{S,h}(ρ)` as real numbers | `energyTDet`, `semiTDet` | `energyT`, `semiT` |
| `(T_S(ρ_N) - B(ρ_N)) / P(ρ_N)` | `ratioDet` | `ratio` |
| the expected term is right | `ExpectedTermDet` | `ExpectedTerm` |
| limit points, limit superior | `LimitPointsDet`, `limsupRatioDet` | `LimitPoints`, `limsupRatio` |
| the expansion for one `ρ` | `ExpansionDet`, `ExpansionDetInN` | `Expansion`, `ExpansionInN` |
| the expected term fails, without `T_S` | `DeterminantsFail` | |

`B`, `P`, `m_h`, `𝒵`, `σ`, `ν` do not depend on the kind of the states; they are those of
`Statement.lean`.

## The two settings

* **Whole space.**  `n` orthonormal functions `u_1, …, u_n` in `L²(ℝ^d)` with `∑ |u_i|² = ρ` almost
  everywhere (`IsDeterminant`), and the energy `∑ ∫ |∇u_i|²`.  The number `n` is determined by `ρ`:
  it is `∫ ρ`.  So `∫ ρ` has to be an integer; otherwise `T_S(ρ) = ∞`.  By `Harriman` every `ρ ≥ 0`
  with an integer `∫ ρ` is the density of a determinant, and by `FiniteDet` it is the density of one
  with a finite energy if and only if `√ρ ∈ H¹`.
* **Periodic densities.**  Orthogonal projections on `L²(ℝ^d)` that commute with the translations by
  `Λℤ^d` and have the density `ρ`, and the energy per cell.  This is the setting of
  `Statement.lean`, with `γ² = γ` in addition: determinants with infinitely many orbitals.  There is
  no condition on the mass per cell.  Nothing is said about `n` orbitals on a torus.

The limits `N → ∞` and `h ↓ 0` run through the values for which `∫ ρ_N`, or `∫ h^{-d} ρ`, is an
integer in the whole space, and through all values in the periodic case (`detAtTop`, `detNhdsZero`).

## The results stated here

`DetPeriodicTargets` is the conjunction of the results for periodic densities: `PeriodicEquality`
says that `T_S(ρ) = T(ρ)`, and the others follow from it and from the theorems on `T`.
`DetAuxiliary` contains the facts that show what the definitions mean, among them the existence of
determinants (`Harriman`).

`DetWholeTargets` contains facts for `n` orbitals in the whole space: `T_S` is finite, it scales
like `T`, the expected term is wrong for two examples of the paper, and it can be right only if it
is right for `T` (this last fact for actions that are bounded from below).  All this follows from
`T ≤ T_S`, from the theorems on `T`, and from the existence of determinants with finite energy.

**Not stated here, but proved in `NextOrder/OneTheorem/`**: the expansion `ExpansionDet .whole ρ`
for determinants in the whole space, with the same second term as for `T`.  It holds for every
density `ρ` of a class that contains the Gaussians and the powers `(1+|x|²)^{-s}`, `s > d/2`, and it
needs an upper bound for `T_S`: `OneTheorem.mainUpperBound`.  The list of the results is
`OneTheorem.oneTargets`.

The fourth-order term is in `NextOrder/Det/FourthStatement.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet)
open scoped ENNReal ContDiff

namespace NextOrder

/-! ## 1. The functionals -/

section Functionals

variable {d : ℕ}

/-- `u_1, …, u_n` are orthonormal in `L²(ℝ^d)` and `∑ |u_i|² = ρ` almost everywhere: the orbitals
of a Slater determinant with density `ρ`. -/
def IsDeterminant {n : ℕ} (u : Fin n → OneBody d 1) (ρ : Pos d → ℝ) : Prop :=
  Orthonormal ℂ u ∧ ∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x

/-- **The lowest kinetic energy of determinants** `T_S(ρ) ∈ [0,∞]`.

Whole space: the infimum of `∑_{i ≤ n} ∫ |∇u_i|²` over all `n` and all orthonormal
`u_1, …, u_n ∈ L²(ℝ^d)` with `∑ |u_i|² = ρ` almost everywhere.

Periodic case: the infimum of the kinetic energy per cell over the orthogonal projections
`P = P* = P²` on `L²(ℝ^d)` that commute with the translations by `Λℤ^d` and have the density `ρ`.
(`AdmissiblePeriodic` contains `P ≥ 0`, so `P` is self-adjoint.)

If there is no such family or projection, the value is `∞`.  `∫ |∇u|²` is `∞` if `u` is not in
`H¹`.  It is not said that the infimum is attained. -/
noncomputable def kineticDetE : Geom → (Pos d → ℝ) → ℝ≥0∞
  | .whole, ρ => ⨅ (n : ℕ) (u : Fin n → OneBody d 1) (_ : IsDeterminant u ρ), ∑ i, dirichlet (u i)
  | .periodic Λ, ρ =>
      ⨅ (P : OneBody d 1 →L[ℂ] OneBody d 1) (_ : AdmissiblePeriodic Λ P ρ) (_ : P * P = P),
        kineticPerCell Λ P

/-- `T_S(ρ)` as a real number, `0` if it is infinite.

For periodic densities `PeriodicExpansionDet` says that it is finite, for the whole space
`FiniteDet`: for `ρ` in the class it is finite for all `N` and `h` of the limits `detAtTop` and
`detNhdsZero`.  So the value `0` plays no role in the statements about these limits. -/
noncomputable def energyTDet (g : Geom) (ρ : Pos d → ℝ) : ℝ := (kineticDetE g ρ).toReal

/-- `T_{S,h}(ρ) = h^{d+2} T_S(h^{-d} ρ)`, as `semiT`. -/
noncomputable def semiTDet (g : Geom) (h : ℝ) (ρ : Pos d → ℝ) : ℝ :=
  h ^ (d + 2) * energyTDet g (mult (h ^ d)⁻¹ ρ)

/-- `(T_S(ρ_N) - B(ρ_N)) / P(ρ_N)`, with all energies per cell of `ρ_N` in the periodic case, as
`ratio`. -/
noncomputable def ratioDet (g : Geom) (ρ : Pos d → ℝ) (N : ℝ) : ℝ :=
  (energyTDet (slowGeom d g N) (slow ρ N) - energyB (slowGeom d g N) (slow ρ N)) /
    energyP (slowGeom d g N) (slow ρ N)

/-! ## 2. The limits -/

/-- The condition on the mass for the existence of a determinant: `∫ ρ` is an integer in the whole
space.  In the periodic case there is no condition. -/
def Geom.IntegerMass : Geom → (Pos d → ℝ) → Prop
  | .whole, ρ => ∃ n : ℕ, ∫⁻ x, ENNReal.ofReal (ρ x) = n
  | .periodic _, _ => True

/-- `N → ∞` through the real numbers for which there are determinants with the density `ρ_N`: those
with `∫ ρ_N ∈ ℕ` in the whole space, all real numbers in the periodic case.

(`l ⊓ 𝓟 s` is the filter `l`, restricted to the set `s`.)  As `∫ ρ_N = N ∫ ρ`, these are the numbers
`N = n / ∫ ρ` in the whole space (`ParticleNumbers`).  If `∫ ρ = ∞`, there are no such numbers, and
a statement about this limit is empty; the class `InClass .whole` excludes this. -/
def detAtTop (g : Geom) (ρ : Pos d → ℝ) : Filter ℝ :=
  atTop ⊓ 𝓟 {N : ℝ | (slowGeom d g N).IntegerMass (slow ρ N)}

/-- `h ↓ 0` through the numbers for which there are determinants with the density `h^{-d} ρ`. -/
def detNhdsZero (g : Geom) (ρ : Pos d → ℝ) : Filter ℝ :=
  𝓝[>] 0 ⊓ 𝓟 {h : ℝ | g.IntegerMass (mult (h ^ d)⁻¹ ρ)}

/-- **The expected term is right for determinants**:
`T_S(ρ_N) = B(ρ_N) + β_d P(ρ_N) + o(P(ρ_N))` as `N → ∞`, as `ExpectedTerm`. -/
def ExpectedTermDet (g : Geom) (ρ : Pos d → ℝ) : Prop :=
  (fun N : ℝ => energyTDet (slowGeom d g N) (slow ρ N) - energyB (slowGeom d g N) (slow ρ N)
      - expectedCoeff d * energyP (slowGeom d g N) (slow ρ N))
    =o[detAtTop g ρ] fun N : ℝ => energyP (slowGeom d g N) (slow ρ N)

/-- **The expected term fails for determinants**, whole space: there is `c > β_d` such that, for
infinitely many particle numbers `n`, every determinant with density `ρ_N`, `N = n/∫ρ`, has kinetic
energy above `B(ρ_N) + c P(ρ_N)`.

This does not use the infimum `T_S`.  For the relation to `ExpectedTermDet` see
`DeterminantsFailMeans`.  It is used only for densities `ρ` in the class `InClass .whole`.  Outside
of the class it can be true for an empty reason: if `∫ ρ = ∞`, there is no determinant. -/
def DeterminantsFail (ρ : Pos d → ℝ) : Prop :=
  ∃ c : ℝ, expectedCoeff d < c ∧ ∃ᶠ n : ℕ in atTop, ∀ u : Fin n → OneBody d 1,
    IsDeterminant u (slow ρ (n / ∫ x, ρ x)) →
      ENNReal.ofReal (energyB .whole (slow ρ (n / ∫ x, ρ x)) +
        c * energyP .whole (slow ρ (n / ∫ x, ρ x))) < ∑ i, dirichlet (u i)

/-- The set of the limit points of `(T_S(ρ_N) - B(ρ_N)) / P(ρ_N)` as `N → ∞`, as `LimitPoints`.

Only real limit points are considered.  For periodic densities nothing is lost: the quotient is that
for `T`, which is bounded.  For the whole space this file does not say that it is bounded. -/
def LimitPointsDet (g : Geom) (ρ : Pos d → ℝ) : Set ℝ :=
  {L | MapClusterPt L (detAtTop g ρ) (ratioDet g ρ)}

/-- `limsup_{N → ∞} (T_S(ρ_N) - B(ρ_N)) / P(ρ_N)` in `[-∞,∞]`, as `limsupRatio`. -/
noncomputable def limsupRatioDet (g : Geom) (ρ : Pos d → ℝ) : EReal :=
  limsup (fun N : ℝ => ((ratioDet g ρ N : ℝ) : EReal)) (detAtTop g ρ)

/-- **The expansion for determinants**, for one density `ρ`, as `h ↓ 0`:
`T_{S,h}(ρ) = B(ρ) + h² { β_d P(ρ) + m_h(ρ) } + o(h²)`.  The right side is that of `Expansion`. -/
def ExpansionDet (g : Geom) (ρ : Pos d → ℝ) : Prop :=
  (fun h : ℝ => semiTDet g h ρ -
      (energyB g ρ + h ^ 2 * (expectedCoeff d * energyP g ρ + mh g (potential ρ) h)))
    =o[detNhdsZero g ρ] fun h : ℝ => h ^ 2

/-- The same in terms of `N`, with `h = N^{-1/d}`: as `N → ∞`,
`T_S(ρ_N) = B(ρ_N) + N^{1-2/d} { β_d P(ρ) + m_h(ρ) } + o(N^{1-2/d})`.  The right side is that of
`ExpansionInN`. -/
def ExpansionDetInN (g : Geom) (ρ : Pos d → ℝ) : Prop :=
  (fun N : ℝ => energyTDet (slowGeom d g N) (slow ρ N) - (energyB (slowGeom d g N) (slow ρ N) +
      N ^ (1 - 2 / d : ℝ) *
        (expectedCoeff d * energyP g ρ + mh g (potential ρ) (N ^ (-(1 / d) : ℝ)))))
    =o[detAtTop g ρ] fun N : ℝ => N ^ (1 - 2 / d : ℝ)

end Functionals

/-! ## 3. Facts that show that the definitions have the intended meaning -/

/-- **Harriman's theorem.**  Let `d ≥ 1`.  A function `ρ` on `ℝ^d` is the density of a determinant
of `n` orbitals if and only if it is measurable (up to a null set), `ρ ≥ 0` almost everywhere, and
`∫ ρ = n`.

Nothing is said about the kinetic energy: it may be infinite for these orbitals.

Sanity check: for `d = 0` it is false, as `L²(ℝ⁰)` has dimension one.  For `n = 0` it says that
`ρ = 0` almost everywhere. -/
def Harriman : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (ρ : Pos d → ℝ) (n : ℕ),
    (∃ u : Fin n → OneBody d 1, IsDeterminant u ρ) ↔
      AEMeasurable ρ ∧ (∀ᵐ x, 0 ≤ ρ x) ∧ ∫⁻ x, ENNReal.ofReal (ρ x) = n

/-- A determinant is a mixed state: `T(ρ) ≤ T_S(ρ)`, in both settings and for every `ρ`. -/
def MixedLeDet : Prop :=
  ∀ (d : ℕ) (g : Geom) (ρ : Pos d → ℝ), kineticE g ρ ≤ kineticDetE g ρ

/-- **The two cases of `kineticDetE` are the same notion.**  In the whole space, too, `T_S(ρ)` is
the infimum over the orthogonal projections with the density `ρ`: the orbitals `u_1, …, u_n` of a
determinant correspond to the projection `∑ |u_i⟩⟨u_i|` onto their span.

`Kinetic.Admissible P ρ` says that `0 ≤ P ≤ 1`, that `P` is of trace class, and that its density is
`ρ`; `Kinetic.kineticInf` is the infimum of `Kinetic.kinetic P` over all such `P`, without the
condition `P² = P`. -/
def DeterminantsAreProjections : Prop :=
  ∀ (d : ℕ) (ρ : Pos d → ℝ), AEMeasurable ρ → (∀ᵐ x, 0 ≤ ρ x) →
    kineticDetE .whole ρ = ⨅ (P : OneBody d 1 →L[ℂ] OneBody d 1) (_ : Kinetic.Admissible P ρ)
      (_ : P * P = P), Kinetic.kinetic P

/-- **The limit `N → ∞` for `n` orbitals.**  For the densities of the paper on `ℝ^d` the filter
`detAtTop` is the limit along the numbers `N = n / ∫ ρ`, `n = 1, 2, 3, …`; and there are
determinants with the density `ρ_N` for these `N`. -/
def ParticleNumbers : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ρ : Pos d → ℝ, InClass .whole ρ →
    detAtTop .whole ρ = map (fun n : ℕ => (n : ℝ) / ∫ x, ρ x) atTop ∧
    ∀ n : ℕ, 1 ≤ n → ∃ u : Fin n → OneBody d 1, IsDeterminant u (slow ρ (n / ∫ x, ρ x))

/-- The facts about the definitions. -/
def DetAuxiliary : Prop :=
  Harriman ∧ MixedLeDet ∧ DeterminantsAreProjections ∧ ParticleNumbers

/-! ## 4. Periodic densities -/

/-- **Per cell, determinants have exactly the energy of mixed states.**  Let `d ≥ 1` and `Λ > 0`.
For **every** function `ρ` on `ℝ^d` the infimum of the kinetic energy per cell over the projections
that commute with `Λℤ^d` and have the density `ρ` is equal to the infimum over all `0 ≤ γ ≤ 1` that
commute with `Λℤ^d` and have the density `ρ`.  Both may be infinite.

There is no condition on `ρ` (smooth, positive, periodic, …): if no operator has the density `ρ`,
both sides are `∞`.  (By `AdmissiblePeriodic` negative values of `ρ` count as `0`.)  There is no
error term.

Sanity check: for a constant density a minimiser for `T` is `1(-Δ ≤ μ)`, a projection.  For `d = 0`
the statement is false: `L²(ℝ⁰) = ℂ`, and `γ = 1/2` is not a projection. -/
def PeriodicEquality : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Λ : ℝ, 0 < Λ → ∀ ρ : Pos d → ℝ,
    kineticDetE (.periodic Λ) ρ = kineticE (.periodic Λ) ρ

/-- **The expansion for determinants, periodic densities** (Theorems 1.2 and 6.1 of the paper for
projections).  For every `d ≥ 2` and every smooth, positive, periodic `ρ` the energies are finite,
and `T_{S,h}(ρ) = B(ρ) + h² { β_d P(ρ) + m_h(ρ) } + o(h²)` as `h ↓ 0`, with the same `m_h` as for
`T`; the second form is that for `ρ_N`, per cell of `ρ_N`.  For the bounds of `m_h` see
`Expansion`. -/
def PeriodicExpansionDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (Λ : ℝ) (ρ : Pos d → ℝ), InClass (.periodic Λ) ρ →
    (∀ h : ℝ, 0 < h → kineticDetE (.periodic Λ) (mult (h ^ d)⁻¹ ρ) ≠ ⊤) ∧
    (∀ N : ℝ, 0 < N → kineticDetE (slowGeom d (.periodic Λ) N) (slow ρ N) ≠ ⊤) ∧
    ExpansionDet (.periodic Λ) ρ ∧ ExpansionDetInN (.periodic Λ) ρ

/-- **Limit points for determinants, periodic densities** (Corollaries 8.1 and 8.3 of the paper for
projections).  Let `ρ` be smooth, positive and periodic.

1. The limit points of `(T_S(ρ_N) - B(ρ_N))/P(ρ_N)` are those of `(T(ρ_N) - B(ρ_N))/P(ρ_N)`.
2. If `ρ` is not constant, they lie in `[β_d - 𝒜/(24P), β_d + 𝒜/(12P)]`.
3. If `σ(𝒵) = 0`, the expected term is right for determinants.
4. If `σ(𝒵) > 0` and the functions `S`, `μ` are constant almost everywhere on `𝒵`, the set of the
   limit points is the whole interval. -/
def PeriodicLimitPointsDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (Λ : ℝ) (ρ : Pos d → ℝ), InClass (.periodic Λ) ρ →
    LimitPointsDet (.periodic Λ) ρ = LimitPoints (.periodic Λ) ρ ∧
    ((∃ x y, ρ x ≠ ρ y) → LimitPointsDet (.periodic Λ) ρ ⊆
      Icc (expectedCoeff d -
          orbitWeight (.periodic Λ) (potential ρ) / (24 * energyP (.periodic Λ) ρ))
        (expectedCoeff d +
          orbitWeight (.periodic Λ) (potential ρ) / (12 * energyP (.periodic Λ) ρ))) ∧
    (liouville (.periodic Λ) (potential ρ) (closedPts (potential ρ)) = 0 →
      ExpectedTermDet (.periodic Λ) ρ) ∧
    (0 < liouville (.periodic Λ) (potential ρ) (closedPts (potential ρ)) →
      (∃ (S₀ : ℝ) (μ₀ : ℕ), ∀ᵐ z ∂liouville (.periodic Λ) (potential ρ),
        z ∈ closedPts (potential ρ) →
          action (potential ρ) z = S₀ ∧ signExp (potential ρ) z = μ₀) →
      LimitPointsDet (.periodic Λ) ρ =
        Icc (expectedCoeff d -
            orbitWeight (.periodic Λ) (potential ρ) / (24 * energyP (.periodic Λ) ρ))
          (expectedCoeff d +
            orbitWeight (.periodic Λ) (potential ρ) / (12 * energyP (.periodic Λ) ρ)))

/-- **The criterion for determinants, periodic densities** (Theorem 9.1 and Corollary 9.3 of the
paper for projections).  Let `ρ` be smooth, positive and periodic, and `ν` the distribution of the
actions of the closed orbits.

1. The expected term is right for determinants if and only if `ν` is a Rajchman measure.
2. If it is not right, then `limsup_N (T_S(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`.
3. If the closed orbits of one value of the action have positive measure, it is not right.
4. If `ρ` is real analytic, it is right. -/
def PeriodicCriterionDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (Λ : ℝ) (ρ : Pos d → ℝ), InClass (.periodic Λ) ρ →
    (ExpectedTermDet (.periodic Λ) ρ ↔
      IsRajchman (actionMeasure (.periodic Λ) (potential ρ))) ∧
    (¬ ExpectedTermDet (.periodic Λ) ρ →
      ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet (.periodic Λ) ρ) ∧
    ((∃ a : ℝ, 0 < liouville (.periodic Λ) (potential ρ)
        {z | z ∈ closedPts (potential ρ) ∧ action (potential ρ) z = a}) →
      ¬ ExpectedTermDet (.periodic Λ) ρ) ∧
    (RealAnalytic ρ → ExpectedTermDet (.periodic Λ) ρ)

/-- **Generic periodic densities, for determinants** (Corollary 9.4 of the paper for projections).
In the space of all smooth positive `Λℤ^d`-periodic functions with the `C^∞` topology the set of all
`ρ` with `σ(𝒵) = 0`, for which the expected term is right for determinants, contains a dense `G_δ`
set. -/
def GenericPeriodicDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 0 < Λ → ∃ G : Set (PeriodicDensity d Λ), IsGδ G ∧ Dense G ∧
    ∀ ρ ∈ G, liouville (.periodic Λ) (potential ρ.1) (closedPts (potential ρ.1)) = 0 ∧
      ExpectedTermDet (.periodic Λ) ρ.1

/-- **Not all periodic densities.**  For every `d ≥ 2` and `Λ > 2` there is a smooth, positive,
`Λℤ^d`-periodic density for which the expected term is wrong for determinants, with
`limsup_N (T_S(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`. -/
def PeriodicDetFails : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 2 < Λ → ∃ ρ : Pos d → ℝ, InClass (.periodic Λ) ρ ∧
    ¬ ExpectedTermDet (.periodic Λ) ρ ∧
      ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet (.periodic Λ) ρ

/-- The results on determinants with periodic densities. -/
def DetPeriodicTargets : Prop :=
  PeriodicEquality ∧ PeriodicExpansionDet ∧ PeriodicLimitPointsDet ∧ PeriodicCriterionDet ∧
    GenericPeriodicDet ∧ PeriodicDetFails

/-! ## 5. The whole space: `n` orbitals -/

/-- **A bound for the energy.**  Let `d ≥ 1` and let `ρ ≥ 0` be measurable with `∫ ρ = n`.  Then
`T_S(ρ) ≤ (1 + 4πn)² ∫ |∇√ρ|²`.  The right side may be infinite.

The orbitals are those of the proof of `Harriman`, `√(ρ/n) e^{2πi k F(x_1)}`, `k = 0, …, n-1`.  This
is a crude bound: for `ρ = nσ` and `n → ∞` the factor is of the order `n²`, while `B(ρ)/P(ρ)` is of
the order `n^{2/d}`.  It is used only to show that `T_S` is finite.

Sanity check: for `n = 0` it says `T_S(0) = 0`. -/
def HarrimanEnergy : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (ρ : Pos d → ℝ) (n : ℕ), AEMeasurable ρ → (∀ᵐ x, 0 ≤ ρ x) →
    ∫⁻ x, ENNReal.ofReal (ρ x) = n →
      kineticDetE .whole ρ ≤ ENNReal.ofReal ((1 + 4 * Real.pi * n) ^ 2) * gradE .whole ρ

/-- **When `T_S` is finite**, whole space, `d ≥ 1`.

1. For every function `ρ`: `T_S(ρ) < ∞` if and only if `ρ ≥ 0` almost everywhere, `√ρ ∈ H¹(ℝ^d)`,
   and `∫ ρ` is an integer.
2. For a density of the paper: `T_S(ρ_N) < ∞` for all `N > 0`, and `T_S(h^{-d}ρ) < ∞` for all
   `h > 0`, for which the number of particles is an integer.
3. For a density of the paper the limits `N → ∞` and `h ↓ 0` for determinants are not limits over
   the empty set.  (If `∫ ρ = ∞`, they are.) -/
def FiniteDet : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ρ : Pos d → ℝ,
    (kineticDetE .whole ρ ≠ ⊤ ↔ Kinetic.IsH1Density ρ ∧ Geom.whole.IntegerMass ρ) ∧
    (InClass .whole ρ →
      (∀ N : ℝ, 0 < N → Geom.whole.IntegerMass (slow ρ N) → kineticDetE .whole (slow ρ N) ≠ ⊤) ∧
      (∀ h : ℝ, 0 < h → Geom.whole.IntegerMass (mult (h ^ d)⁻¹ ρ) →
        kineticDetE .whole (mult (h ^ d)⁻¹ ρ) ≠ ⊤) ∧
      (detAtTop .whole ρ).NeBot ∧ (detNhdsZero .whole ρ).NeBot)

/-- **Scaling**: `T_S(ρ_N) = N T_{S,h}(ρ)` with `h = N^{-1/d}`, as for `T` (`ScalingRelations`).  In
the whole space this holds for every function `ρ` and every `N > 0`; if `∫ ρ_N` is not an integer,
both sides are `0`, because `T_S = ∞` has the real value `0`. -/
def ScalingDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), (g = .whole ∨ InClass g ρ) → ∀ N : ℝ, 0 < N →
    energyTDet (slowGeom d g N) (slow ρ N) = N * semiTDet g (N ^ (-(1 / d) : ℝ)) ρ

/-- **The two forms of the expansion for determinants are equivalent**: `h ↓ 0` through the `h` for
which `∫ h^{-d}ρ` is an integer, and `N → ∞` through the `N` for which `∫ ρ_N` is an integer.  In
the whole space this holds for every function `ρ`.

This does not say that one of them is true.  For periodic densities both are true
(`PeriodicExpansionDet`).  For the whole space both are true for the densities of the class
`OneTheorem.ClassD` (`OneTheorem.PartC`, a part of `OneTheorem.oneTargets`).  If `∫ ρ = ∞` in the
whole space, both are true for an empty reason (`detAtTop`). -/
def ExpansionDetForms : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), (g = .whole ∨ InClass g ρ) →
    (ExpansionDet g ρ ↔ ExpansionDetInN g ρ)

/-- **What `DeterminantsFail` means**, for the densities of the paper on `ℝ^d`.

1. It says that `limsup_N (T_S(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`.
2. So it implies that the expected term is wrong for determinants, in the form `ExpectedTermDet`.
3. If the actions of the closed orbits are bounded from below, then the converse of 2 is true too:
   the expected term can be wrong for determinants only because `T_S` is too large. -/
def DeterminantsFailMeans : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, InClass .whole ρ →
    (DeterminantsFail ρ ↔ ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet .whole ρ) ∧
    (DeterminantsFail ρ → ¬ ExpectedTermDet .whole ρ) ∧
    (ActionGap .whole (potential ρ) → (DeterminantsFail ρ ↔ ¬ ExpectedTermDet .whole ρ))

/-- **What follows from `T ≤ T_S`**, for the densities of the paper on `ℝ^d`.

1. `limsup_N (T(ρ_N) - B(ρ_N))/P(ρ_N) ≤ limsup_N (T_S(ρ_N) - B(ρ_N))/P(ρ_N)`.  On the left `N` runs
   through all real numbers, on the right through those for which `∫ ρ_N` is an integer.
2. Let the actions of the closed orbits be bounded from below.  If the expected term is right for
   determinants, then it is right for `T`, and `ν` is a Rajchman measure.

The converse of 2 is not stated here: it needs an upper bound for `T_S`.  For the densities of the
class `OneTheorem.ClassD` it is proved, also without the condition on the actions
(`OneTheorem.CriterionWholeDet`).  So there are densities on `ℝ^d` for which the expected term is
right for determinants, for example all Gaussians (`OneTheorem.GaussianAndPowerDet`). -/
def WholeNecessaryDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, InClass .whole ρ →
    limsupRatio .whole ρ ≤ limsupRatioDet .whole ρ ∧
    (ActionGap .whole (potential ρ) → ExpectedTermDet .whole ρ →
      ExpectedTerm .whole ρ ∧ IsRajchman (actionMeasure .whole (potential ρ)))

/-- **Theorem 1.1 of the paper for determinants**, in terms of `T_S`.  For every `d ≥ 2` the
expected term is wrong for determinants with the density `(1+|x|²)^{-d}`, and for those with some
smooth, strictly positive density with Gaussian decay; in both cases
`limsup_N (T_S(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`.  All values are finite here: `T_S(ρ_N)` by `FiniteDet`,
`B(ρ_N)` and `P(ρ_N)` by `ExpansionInN`. -/
def WholeDetFails : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (InClass .whole (powerDensity d d) ∧ ¬ ExpectedTermDet .whole (powerDensity d d) ∧
      ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet .whole (powerDensity d d)) ∧
    ∃ ρ : Pos d → ℝ, InClass .whole ρ ∧ GaussianDecay ρ ∧ ¬ ExpectedTermDet .whole ρ ∧
      ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet .whole ρ

/-- What follows on determinants in the whole space from `T ≤ T_S` and from the existence of
determinants with finite energy.  The list does not contain an upper bound of `T_S(ρ_N)` that is
good enough for the second term; this is `OneTheorem.mainUpperBound`. -/
def DetWholeTargets : Prop :=
  HarrimanEnergy ∧ FiniteDet ∧ ScalingDet ∧ ExpansionDetForms ∧ DeterminantsFailMeans ∧
    WholeNecessaryDet ∧ WholeDetFails

end NextOrder
