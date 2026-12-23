/-
The next-order term of the kinetic energy at prescribed density: the statement file.
Definitions and `Prop`s only.  Nothing is proved here and nothing is assumed.
-/
module

public import Mathlib
public import Kinetic.Statement

/-!
# The next-order term of the kinetic energy: definitions and statements

Paper: `lean-mathlib/paper-next-order/sections/*.tex`.  This file states its results.  It contains
definitions and closed propositions `def NAME : Prop`, and no theorem.

## Where is what

The numbers are those of the compiled paper (`main.pdf`).  The reasons for the choices are in
`notes/statement/DECISIONS.md`.

| Paper | Here |
|---|---|
| Theorem 1.1 | `ExpectedTermFails` |
| Theorem 1.2 | `ExpansionInN` |
| Theorem 1.3 | `FishEyeLimitPoints` |
| Theorem 1.4 | `CriterionIntro` |
| Theorem 2.1 | `ElementaryCounterexample` |
| Theorem 3.1 | `TwoSidedWith` (proved in the first project, `Kinetic.TwoSidedHeadline`) |
| Theorem 3.3 (`thm:locality`; 3.4 in `PROMPT.md`) | `Locality` |
| Lemma 3.4 | `CutDensityDecay`, `CutDensityTails` |
| Corollary 3.5 (`cor:gauss`; 3.6 in `PROMPT.md`) | `GaussianCounterexample` |
| Lemma 4.1 | `LoopsAreClosedOrbits` |
| Lemma 4.2 | `ReturnMap` |
| (4.6), text of Section 4.3 | `SignExponentWellDefined`, `SignExponentMetaplectic` |
| Lemma 4.3 | `ClosedOrbitWeight` |
| Lemma 4.4 | `FunctionalJ` (well defined: `FunctionalWellDefined`) |
| Theorem 6.1 | `Expansion` |
| Lemma 6.2 | `PerCellBound` |
| Proposition 7.1 | `LocalityPeriodic` |
| Corollary 8.1 | `LimitPointsBounds` |
| Corollary 8.3 | `OnePhase` |
| Theorem 8.5 | `GaussianAndPower` |
| Theorem 8.6 | `FishEyeFamilies` |
| Theorem 9.1 | `Criterion` |
| Corollary 9.3 | `CriterionConsequences` |
| Corollary 9.4 | `GenericPeriodic` |
| Theorem 10.1 | `ConverseFails` |

`Targets` is the conjunction of the results of the paper (the table in `PROMPT.md`, and Lemma 3.4 and
Proposition 7.1).  `Auxiliary` is the conjunction of the facts that show that the definitions mean
what they should (the flow exists and is unique, the sets are Borel, the energies are finite,
scaling).  **The project is complete only when both lists are proved**: `Targets` alone does not
exclude default values such as `toReal ⊤ = 0`.

## What else has to be read

The energies of the whole space are those of the first project, in `Kinetic/Statement.lean`: `Pos`,
`OneBody`, `IsWeakGradient`, `MemH1`, `dirichlet`, `IsH1Density`, `gradCost`, `tfConst`, `bulk`,
`opSqrt`, `formTrace`, `massIn`, `trace`, `kinetic`, `Admissible`, `kineticInf`.  Here `q = 1`.

## Not stated here

Lemmas 2.2, 3.2 and 4.6, Propositions 5.1 and 5.2, Appendix A (tools of the paper's proofs, partly
replaced by others in the Lean proof), the lemmas of Sections 10.1 to 10.3, the claims in the remarks,
and two claims in the running text (after Theorem 1.2: the benchmark class; after Corollary 9.4:
periodic densities for which the expected term is wrong).

## Lean conventions a reader must know

* **Real and extended values.**  `kineticE`, `bulkE`, `gradE`, `orbitWeightE` have values in
  `ℝ≥0∞ = [0,∞]`.  A divergent integral is `⊤`, an infimum over the empty set is `⊤`.  `energyT`,
  `energyB`, `energyP`, `orbitWeight` are their real values, and `ENNReal.toReal ⊤ = 0`.  So a
  statement about real values is meaningful only because the values are finite.  `FiniteEnergies`
  says this, and the two main theorems (`ExpansionInN`, `Expansion`) repeat it.
* **Bochner integral.**  `∫` is `0` if the integrand is not integrable.  `∫⁻` is the integral of a
  function with values in `[0,∞]` and may be `⊤`.
* **Division by zero** gives `0`.  This occurs in `frequency` and `orbitMean` for points with
  `period = 0` (not on a closed orbit), and in `ratio` for densities with `P = 0` (constant periodic
  ones).
* **`ENNReal.ofReal`** maps negative numbers to `0`.  The arguments here are nonnegative (densities:
  almost everywhere), except for `K < 0` in `GaussianCounterexample`, where the hypothesis then
  cannot be satisfied.
* **Real powers.**  `x ^ (s : ℝ)` is the usual power for `x > 0`.  The bases here are positive where it
  matters (`N > 0` along `N → ∞`; smooth densities are strictly positive).
* **`sSup`** of a set of real numbers that is empty or unbounded is `0`.  See `FunctionalJ`.
* **`Measure.map f μ`** has a value without meaning (a Dirac mass, if `μ ≠ 0`) if `f` is not almost
  everywhere measurable.  See `OrbitMeasurable`.
* **`fderiv`, `gradient`** are `0` at points where the function is not differentiable.  All functions
  to which they are applied are smooth (`FlowWellPosed` for the flow).
* **`ContDiff ℝ ∞`** means `C^∞`.  Real analytic is `AnalyticOnNhd ℝ ρ univ`.
* **`limsup`** is taken in the extended real numbers `EReal`, where it always exists.
* **`𝓝[>] 0`** is the filter `h ↓ 0`.  `atTop` on `ℝ` is `N → ∞` through all real numbers.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder

open Kinetic (Pos OneBody IsH1Density MemH1 opSqrt formTrace massIn)

/-! ## 1. The two geometries -/

/-- The two cases of Section 4.1 of the paper: the whole space `ℝ^d`, or functions that are periodic
with respect to `Λℤ^d`.  Only `Λ > 0` is used (`InClass`). -/
inductive Geom where
  /-- Integrals over `ℝ^d`. -/
  | whole
  /-- Everything per cell of the lattice `Λℤ^d`. -/
  | periodic (Λ : ℝ)

/-- The vector `Λk` of the lattice `Λℤ^d`, `k ∈ ℤ^d`. -/
noncomputable def latticeVec {d : ℕ} (Λ : ℝ) (k : Fin d → ℤ) : Pos d :=
  WithLp.toLp 2 fun i => Λ * (k i : ℝ)

/-- The domain of integration over `x`: `ℝ^d`, or the half-open cube `[0,Λ)^d`.  For periodic
integrands the choice of the cell plays no role. -/
def Geom.cell (d : ℕ) : Geom → Set (Pos d)
  | .whole => univ
  | .periodic Λ => {x | ∀ i, 0 ≤ x i ∧ x i < Λ}

/-- `f` is `Λℤ^d`-periodic.  In the whole space this is no condition. -/
def Geom.Invariant {d : ℕ} {α : Type*} (f : Pos d → α) : Geom → Prop
  | .whole => True
  | .periodic Λ => ∀ (k : Fin d → ℤ) (x : Pos d), f (x + latticeVec Λ k) = f x

/-- The geometry of `x ↦ f (x / c)` if `f` belongs to the geometry `g`: the side of the cell is
multiplied by `c`. -/
def Geom.dilate (c : ℝ) : Geom → Geom
  | .whole => .whole
  | .periodic Λ => .periodic (c * Λ)

/-! ## 2. Functions that are locally in `H¹`, and the energy on a set -/

section LocalDirichlet

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f ∈ H¹_loc(ℝ^d; F)` with the weak gradient `G`: both are square integrable on compact sets, and
`∫ (∂_j φ) f = - ∫ φ G_j` for every `φ ∈ C_c^∞(ℝ^d)`.  It is `Kinetic.IsWeakGradient` with `L²`
replaced by `L²_loc`.  All integrals converge absolutely.  It is used for `F = ℝ` and `F = ℂ¹` only
(complete spaces). -/
structure IsLocalWeakGradient (f : Pos d → F) (G : Fin d → Pos d → F) : Prop where
  /-- `f ∈ L²_loc`. -/
  memLp : ∀ K : Set (Pos d), IsCompact K → MemLp f 2 (volume.restrict K)
  /-- `∂_j f ∈ L²_loc`. -/
  memLp_grad : ∀ (j : Fin d) (K : Set (Pos d)), IsCompact K → MemLp (G j) 2 (volume.restrict K)
  /-- Integration by parts against every test function. -/
  integral_eq : ∀ (j : Fin d) (φ : Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1)) • f x = - ∫ x, φ x • G j x

/-- `∫_A |∇f|²` for a function `f` that is locally in `H¹` on all of `ℝ^d`, and `∞` if `f` is not.

The weak gradient is unique almost everywhere, so the infimum is over one value or over the empty
set.  The condition is on `ℝ^d` and not on `A`.  This matters for `A = [0,Λ)^d`: a function with
jumps at the faces of the cells has the value `∞`. -/
noncomputable def dirichletOn (A : Set (Pos d)) (f : Pos d → F) : ℝ≥0∞ :=
  ⨅ (G : Fin d → Pos d → F) (_ : IsLocalWeakGradient f G), ∑ j, ∫⁻ x in A, ‖G j x‖ₑ ^ 2

/-- `f ∈ H¹_loc(ℝ^d; F)`. -/
def MemH1Loc (f : Pos d → F) : Prop := ∃ G, IsLocalWeakGradient f G

end LocalDirichlet

/-! ## 3. The energies `T`, `B`, `P` -/

section Energies

variable {d : ℕ}

/-- The translation `(τ_a f)(x) = f(x - a)` on `L²(ℝ^d)`.  (`OneBody d 1` is `L²(ℝ^d; ℂ¹)`: the
paper has no spin, `q = 1`.) -/
noncomputable def shift (a : Pos d) : OneBody d 1 →ₗᵢ[ℂ] OneBody d 1 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x - a) (measurePreserving_sub_right volume a)

/-- The operators of the periodic problem (Section 4.1): `0 ≤ γ ≤ 1` on `L²(ℝ^d)`, `γ` commutes with
the translations by `Λℤ^d`, and `γ` has the density `ρ`.

The density is expressed by `Tr 1_A γ = ∫_A ρ` for every bounded Borel set `A`, as in the first
project (`Kinetic.Admissible`).  `γ` is not trace class, but `massIn γ A = Tr γ^{1/2} 1_A γ^{1/2}`
has a meaning in `[0,∞]` for every `γ ≥ 0`, and it is finite for bounded `A` if `ρ` is locally
integrable. -/
structure AdmissiblePeriodic (Λ : ℝ) (γ : OneBody d 1 →L[ℂ] OneBody d 1) (ρ : Pos d → ℝ) :
    Prop where
  /-- `γ ≥ 0`, which includes that `γ` is self-adjoint. -/
  nonneg : 0 ≤ γ
  /-- `γ ≤ 1`. -/
  le_one : γ ≤ 1
  /-- `γ` commutes with the translations by lattice vectors. -/
  comm_shift : ∀ (k : Fin d → ℤ) (f : OneBody d 1),
    γ (shift (latticeVec Λ k) f) = shift (latticeVec Λ k) (γ f)
  /-- The density of `γ` is `ρ`. -/
  density : ∀ A : Set (Pos d), MeasurableSet A → Bornology.IsBounded A →
    massIn γ A = ∫⁻ x in A, ENNReal.ofReal (ρ x)

/-- The kinetic energy per cell of a `Λℤ^d`-periodic `γ ≥ 0`, in the form sense:
`∑_n ∫_{cell} |∇ (γ^{1/2} u_n)|²` for an orthonormal basis `(u_n)` of `L²(ℝ^d)`, as a supremum over
finite orthonormal families.

This is the Hilbert-Schmidt norm squared of `1_{cell} ∇ γ^{1/2}`, so it does not depend on the basis.
If it is finite, then `γ^{1/2} u` is in `H¹_loc` for every `u ∈ L²`, but in general not in `H¹(ℝ^d)`
(the energy of a Bloch fibre may be unbounded in the quasi-momentum and still be integrable).  This
is why `dirichletOn` asks only for `H¹_loc`; `Kinetic.dirichlet` would give a wrong value `∞`. -/
noncomputable def kineticPerCell (Λ : ℝ) (γ : OneBody d 1 →L[ℂ] OneBody d 1) : ℝ≥0∞ :=
  formTrace γ fun f => dirichletOn (Geom.cell d (.periodic Λ)) (f : Pos d → EuclideanSpace ℂ (Fin 1))

/-- `T(ρ) ∈ [0,∞]`.  Whole space: (1.1) of the paper, the functional of the first project with
`q = 1`.  Periodic case: the infimum of the kinetic energy per cell (Section 4.1). -/
noncomputable def kineticE : Geom → (Pos d → ℝ) → ℝ≥0∞
  | .whole, ρ => Kinetic.kineticInf 1 ρ
  | .periodic Λ, ρ =>
      ⨅ (γ : OneBody d 1 →L[ℂ] OneBody d 1) (_ : AdmissiblePeriodic Λ γ ρ), kineticPerCell Λ γ

/-- `B(ρ) = c_TF ∫ ρ^{1+2/d} ∈ [0,∞]`, over `ℝ^d` or over one cell. -/
noncomputable def bulkE : Geom → (Pos d → ℝ) → ℝ≥0∞
  | .whole, ρ => Kinetic.bulk 1 ρ
  | .periodic Λ, ρ => ENNReal.ofReal (Kinetic.tfConst d) *
      ∫⁻ x in Geom.cell d (.periodic Λ), ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ)

/-- `P(ρ) = ∫ |∇√ρ|² ∈ [0,∞]`, over `ℝ^d` or over one cell. -/
noncomputable def gradE : Geom → (Pos d → ℝ) → ℝ≥0∞
  | .whole, ρ => Kinetic.gradCost ρ
  | .periodic Λ, ρ => dirichletOn (Geom.cell d (.periodic Λ)) fun x => √(ρ x)

/-- `T(ρ)` as a real number (`0` if it is infinite, which does not happen: `FiniteEnergies`). -/
noncomputable def energyT (g : Geom) (ρ : Pos d → ℝ) : ℝ := (kineticE g ρ).toReal

/-- `B(ρ)` as a real number. -/
noncomputable def energyB (g : Geom) (ρ : Pos d → ℝ) : ℝ := (bulkE g ρ).toReal

/-- `P(ρ)` as a real number. -/
noncomputable def energyP (g : Geom) (ρ : Pos d → ℝ) : ℝ := (gradE g ρ).toReal

/-- The three energies are finite. -/
def Finite3 (g : Geom) (ρ : Pos d → ℝ) : Prop :=
  kineticE g ρ ≠ ⊤ ∧ bulkE g ρ ≠ ⊤ ∧ gradE g ρ ≠ ⊤

/-- `ℰ(ρ) = T(ρ) - B(ρ)`, a real number (Section 1.1). -/
noncomputable def excess (g : Geom) (ρ : Pos d → ℝ) : ℝ := energyT g ρ - energyB g ρ

/-- The expected coefficient `β_d = (d-2)/(3d)`. -/
noncomputable def expectedCoeff (d : ℕ) : ℝ := ((d : ℝ) - 2) / (3 * d)

/-- `ρ_N(x) = ρ(N^{-1/d} x)`, for a real number `N > 0`.  If `ρ` is `Λℤ^d`-periodic, then `ρ_N` is
periodic with respect to `N^{1/d}Λℤ^d`; its geometry is `g.dilate (N^{1/d})`. -/
noncomputable def slow (ρ : Pos d → ℝ) (N : ℝ) : Pos d → ℝ :=
  fun x => ρ (N ^ (-(1 / d) : ℝ) • x)

/-- The geometry of `ρ_N`. -/
noncomputable def slowGeom (d : ℕ) (g : Geom) (N : ℝ) : Geom := g.dilate (N ^ (1 / d : ℝ))

/-- The density `cρ`. -/
def mult (c : ℝ) (ρ : Pos d → ℝ) : Pos d → ℝ := fun x => c * ρ x

/-- `ℰ(ρ_N)/P(ρ_N)`, with all energies per cell of `ρ_N` in the periodic case. -/
noncomputable def ratio (g : Geom) (ρ : Pos d → ℝ) (N : ℝ) : ℝ :=
  excess (slowGeom d g N) (slow ρ N) / energyP (slowGeom d g N) (slow ρ N)

/-- `ℰ(Nρ)/P(Nρ)`.  It is equal to `ratio g ρ N` for `N > 0`: (2.2), (4.1), `ScalingRelations`. -/
noncomputable def ratioMult (g : Geom) (ρ : Pos d → ℝ) (N : ℝ) : ℝ :=
  excess g (mult N ρ) / energyP g (mult N ρ)

/-- **The expected term is right**, (1.2) of the paper:
`T(ρ_N) = B(ρ_N) + β_d P(ρ_N) + o(P(ρ_N))` as `N → ∞` through real numbers.

`f =o[l] g` means `|f| ≤ ε|g|` eventually, for every `ε > 0`.  For a constant periodic density
`P = 0`, and the statement says that `T(ρ_N) = B(ρ_N)` for large `N`; this is true
(`ConstantDensity`). -/
def ExpectedTerm (g : Geom) (ρ : Pos d → ℝ) : Prop :=
  (fun N : ℝ => energyT (slowGeom d g N) (slow ρ N) - energyB (slowGeom d g N) (slow ρ N)
      - expectedCoeff d * energyP (slowGeom d g N) (slow ρ N))
    =o[atTop] fun N : ℝ => energyP (slowGeom d g N) (slow ρ N)

/-- The set of the limit points of `ℰ(ρ_N)/P(ρ_N)` as `N → ∞` through real numbers: all `L ∈ ℝ` such
that every neighbourhood of `L` contains values for arbitrarily large `N`.

Only real `L` are considered.  Nothing is lost: the quotient is bounded, by the two-sided bound
(`Kinetic.TwoSidedHeadline`, `PerCellBound`). -/
def LimitPoints (g : Geom) (ρ : Pos d → ℝ) : Set ℝ := {L | MapClusterPt L atTop (ratio g ρ)}

/-- `limsup_{N → ∞} ℰ(ρ_N)/P(ρ_N)` in `[-∞,∞]`. -/
noncomputable def limsupRatio (g : Geom) (ρ : Pos d → ℝ) : EReal :=
  limsup (fun N : ℝ => ((ratio g ρ N : ℝ) : EReal)) atTop

/-- `limsup_{N → ∞} ℰ(Nρ)/P(Nρ)` in `[-∞,∞]`. -/
noncomputable def limsupRatioMult (g : Geom) (ρ : Pos d → ℝ) : EReal :=
  limsup (fun N : ℝ => ((ratioMult g ρ N : ℝ) : EReal)) atTop

end Energies

/-! ## 4. The densities -/

section Densities

variable {d : ℕ}

/-- The standing assumption of Part II (Section 4.1): `ρ` is smooth and strictly positive, and
either bounded with `√ρ ∈ H¹(ℝ^d)`, or `Λℤ^d`-periodic for some `Λ > 0`. -/
structure InClass (g : Geom) (ρ : Pos d → ℝ) : Prop where
  /-- `ρ ∈ C^∞`. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- `ρ > 0` everywhere. -/
  pos : ∀ x, 0 < ρ x
  /-- The condition of the case at hand. -/
  geom : match g with
    | .whole => (∃ M : ℝ, ∀ x, ρ x ≤ M) ∧ MemH1 fun x => √(ρ x)
    | .periodic Λ => 0 < Λ ∧ Geom.Invariant ρ (.periodic Λ)

/-- `ρ` is real analytic on `ℝ^d`. -/
def RealAnalytic (ρ : Pos d → ℝ) : Prop := AnalyticOnNhd ℝ ρ univ

/-- `ρ` is a radial function. -/
def Radial (ρ : Pos d → ℝ) : Prop := ∃ f : ℝ → ℝ, ∀ x, ρ x = f ‖x‖

/-- **Gaussian decay**, in the strong sense of Lemma 3.4: `ρ` lies between two Gaussians, and
`|∂^α ρ(x)| ≤ C_α (1+|x|)^{|α|} ρ(x)` for all multi-indices.  So all derivatives have Gaussian decay.

The norm of `iteratedFDeriv ℝ k ρ x` (a `k`-linear form) is comparable to the maximum of
`|∂^α ρ(x)|` over `|α| = k`, with constants that depend on `d` and `k`. -/
def GaussianDecay (ρ : Pos d → ℝ) : Prop :=
  (∃ c₁ c₂ a b : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < a ∧ 0 < b ∧
    ∀ x, c₁ * Real.exp (-a * ‖x‖ ^ 2) ≤ ρ x ∧ ρ x ≤ c₂ * Real.exp (-b * ‖x‖ ^ 2)) ∧
  ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k ρ x‖ ≤ C * (1 + ‖x‖) ^ k * ρ x

/-- `L₀ = |B₁|/(2π)^d`, where `|B₁|` is the volume of the unit ball of `ℝ^d`. -/
noncomputable def L0 (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : Pos d) 1) / (2 * Real.pi) ^ d

/-- The densities `(1+|x|²)^{-s}`. -/
noncomputable def powerDensity (d : ℕ) (s : ℝ) : Pos d → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (-s)

/-- The densities `e^{-a|x|²}`. -/
noncomputable def gaussDensity (d : ℕ) (a : ℝ) : Pos d → ℝ := fun x => Real.exp (-a * ‖x‖ ^ 2)

/-- The fish-eye density `ρ_∞ = 2^d L₀ (1+|x|²)^{-d}`, (2.1). -/
noncomputable def fishEye (d : ℕ) : Pos d → ℝ := fun x => 2 ^ d * L0 d * powerDensity d d x

/-- The function `g` of Section 3.3: `g(s) = 0` for `s ≤ 1` and `g(s) = s e^{-1/(s-1)}` for
`s > 1`. -/
noncomputable def cutExponent (s : ℝ) : ℝ := if s ≤ 1 then 0 else s * Real.exp (-1 / (s - 1))

/-- The densities `ρ_R(x) = ρ_∞(x) exp(-g(|x|²/R²))`, (3.2).  Used for `R ≥ 1`. -/
noncomputable def cutFishEye (d : ℕ) (R : ℝ) : Pos d → ℝ :=
  fun x => fishEye d x * Real.exp (-cutExponent (‖x‖ ^ 2 / R ^ 2))

/-- `tail_R(ρ) = ∫_{|x| > R/2} (|∇√ρ|² + R^{-2} ρ) dx` (Section 3.2), in `[0,∞]`. -/
noncomputable def tailE (R : ℝ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  dirichletOn {x : Pos d | R / 2 < ‖x‖} (fun x => √(ρ x)) +
    ∫⁻ x in {x : Pos d | R / 2 < ‖x‖}, ENNReal.ofReal (ρ x / R ^ 2)

end Densities

/-! ## 5. The classical flow on the energy surface -/

section Classical

variable {d : ℕ}

/-- Phase space `ℝ^{2d}`, with points `z = (x,p)`.  Lean gives it the maximum norm of the two
Euclidean norms.  Only the topology, the notion of derivative and, in `HasReturnTime`, balls are used;
a norm that is comparable to the Euclidean one gives the same notion of density `1`.  `volume` is
`dx dp`. -/
abbrev Phase (d : ℕ) := Pos d × Pos d

/-- `W = (ρ/L₀)^{2/d}`, so that `ρ = L₀ W^{d/2}` (Section 4.1). -/
noncomputable def potential (ρ : Pos d → ℝ) : Pos d → ℝ := fun x => (ρ x / L0 d) ^ (2 / d : ℝ)

/-- `γ : ℝ → ℝ^{2d}` solves Hamilton's equations of `H(x,p) = |p|² - W(x)`: `x' = 2p`,
`p' = ∇W(x)`, for all times. -/
def IsTrajectory (W : Pos d → ℝ) (γ : ℝ → Phase d) : Prop :=
  ∀ t : ℝ, HasDerivAt γ ((2 : ℝ) • (γ t).2, gradient W (γ t).1) t

open Classical in
/-- The flow `Φ^t(z)`: the value at the time `t` of the trajectory that starts at `z`.

It is defined by the differential equation.  If there is a trajectory for all times with `γ 0 = z`,
one is chosen; otherwise the value is `z`.  By `FlowWellPosed` there is exactly one trajectory for
the potentials of the paper, so neither the choice nor the second case plays a role. -/
noncomputable def flow (W : Pos d → ℝ) (t : ℝ) (z : Phase d) : Phase d :=
  if h : ∃ γ : ℝ → Phase d, IsTrajectory W γ ∧ γ 0 = z then h.choose t else z

/-- The energy surface `Σ = {(x,p) : |p|² = W(x)}`, in `ℝ^{2d}` (not divided by the lattice). -/
def shell (W : Pos d → ℝ) : Set (Phase d) := {z | ‖z.2‖ ^ 2 = W z.1}

/-- The measure `dσ = δ(H) dx dp` on `Σ`, restricted to positions `x ∈ A`.

With `p = r ζ`, `ζ` in the unit sphere, `δ(r² - W) r^{d-1} dr` gives `½ W^{d/2-1}`.  So `σ` is the
image of the measure `½ W(x)^{d/2-1} dx dζ` on `A × S^{d-1}` under `(x,ζ) ↦ (x, √W(x) ζ)`.
`volume.toSphere` is the surface measure `dζ` of the unit sphere, with total mass `|S^{d-1}|`. -/
noncomputable def liouvilleOn (W : Pos d → ℝ) (A : Set (Pos d)) : Measure (Phase d) :=
  Measure.map (fun y : Pos d × Metric.sphere (0 : Pos d) 1 => (y.1, √(W y.1) • (y.2 : Pos d)))
    (((volume.restrict A).prod (volume : Measure (Pos d)).toSphere).withDensity
      fun y => ENNReal.ofReal (W y.1 ^ ((d : ℝ) / 2 - 1) / 2))

/-- The measure `σ`: positions in `ℝ^d`, or in one cell. -/
noncomputable def liouville (g : Geom) (W : Pos d → ℝ) : Measure (Phase d) :=
  liouvilleOn W (g.cell d)

/-- `n₀(x) = (2π)^{-d} ∫ δ(H(x,p)) dp = (d/2) L₀ W(x)^{d/2-1}`. -/
noncomputable def levelDensity (W : Pos d → ℝ) : Pos d → ℝ :=
  fun x => (d : ℝ) / 2 * L0 d * W x ^ ((d : ℝ) / 2 - 1)

/-- `𝒵 ⊂ Σ`: the points whose orbit is closed.  Closed means closed in `ℝ^{2d}`, also in the
periodic case. -/
def closedPts (W : Pos d → ℝ) : Set (Phase d) := {z | z ∈ shell W ∧ ∃ t : ℝ, 0 < t ∧ flow W t z = z}

/-- `𝒵_D ⊂ 𝒵`: the closed orbits whose positions stay in `D` (Lemma 4.3). -/
def closedPtsIn (W : Pos d → ℝ) (D : Set (Pos d)) : Set (Phase d) :=
  {z | z ∈ closedPts W ∧ ∀ t : ℝ, (flow W t z).1 ∈ D}

/-- The least period `τ(z)` for `z ∈ 𝒵`.  The infimum is attained and positive on `𝒵`, because `Σ`
contains no fixed points.  If the orbit is not closed the value is `inf ∅ = 0`. -/
noncomputable def period (W : Pos d → ℝ) (z : Phase d) : ℝ := sInf {t : ℝ | 0 < t ∧ flow W t z = z}

/-- `ω(z) = 2π/τ(z)`; the value is `0` if the orbit is not closed. -/
noncomputable def frequency (W : Pos d → ℝ) (z : Phase d) : ℝ := 2 * Real.pi / period W z

/-- The action `S(z) = ∮ p·dx = ∫_0^τ 2 W dt` along the closed orbit through `z ∈ 𝒵`.  (On `Σ`,
`p · x' = 2|p|² = 2W`.) -/
noncomputable def action (W : Pos d → ℝ) (z : Phase d) : ℝ :=
  ∫ t in (0 : ℝ)..period W z, 2 * W (flow W t z).1

/-- The mean `V̄(z) = τ^{-1} ∫_0^τ V(position at time t) dt` over the closed orbit through `z`.  For
`V ∈ L²(n₀ dx)` the integral converges absolutely for `σ`-almost every `z ∈ 𝒵`, and changes of `V`
on null sets matter only for a null set of `z`. -/
noncomputable def orbitMean (W : Pos d → ℝ) (V : Pos d → ℝ) (z : Phase d) : ℝ :=
  (period W z)⁻¹ * ∫ t in (0 : ℝ)..period W z, V (flow W t z).1

/-- `(2π)^{-d}`. -/
noncomputable def cPi (d : ℕ) : ℝ := ((2 * Real.pi) ^ d)⁻¹

/-- The weight of the closed orbits `𝒜 = (2π)^{-d} ∫_𝒵 ω² dσ`, in `[0,∞]`.  It is at most
`(8/d) P(ρ)`, hence finite (`ClosedOrbitWeight`). -/
noncomputable def orbitWeightE (g : Geom) (W : Pos d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cPi d) * ∫⁻ z in closedPts W, ENNReal.ofReal (frequency W z ^ 2) ∂liouville g W

/-- `𝒜` as a real number. -/
noncomputable def orbitWeight (g : Geom) (W : Pos d → ℝ) : ℝ := (orbitWeightE g W).toReal

end Classical

/-! ## 6. The return map and the sign exponent -/

section SignExponent

variable {d : ℕ}

/-- Linear forms on `ℝ^{2d}` are given by vectors: `a = (a₁,a₂)` stands for
`(y,η) ↦ a₁·y + a₂·η`. -/
noncomputable def pair (a v : Phase d) : ℝ := inner ℝ a.1 v.1 + inner ℝ a.2 v.2

/-- The Hamiltonian vector field `X_a = (∂_η a, -∂_y a) = (a₂, -a₁)` of the linear form `a`.  The
convention is that of the flow: `X_H = (∂_p H, -∂_x H) = (2p, ∇W)`. -/
def hamVec (a : Phase d) : Phase d := (a.2, -a.1)

/-- `ℓ = dH(z) = (-∇W(x), 2p)`. -/
noncomputable def dH (W : Pos d → ℝ) (z : Phase d) : Phase d := (-gradient W z.1, (2 : ℝ) • z.2)

/-- The linear form `a` as a continuous linear map. -/
noncomputable def pairL (a : Phase d) : Phase d →L[ℝ] ℝ :=
  (innerSL ℝ a.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) +
    (innerSL ℝ a.2).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))

/-- The Hamiltonian vector field, a linear map, of the quadratic form `Q = ℓ m + (c/2) ℓ²` of (4.4):
`X_Q(v) = m(v) X_ℓ + ℓ(v) X_m + c ℓ(v) X_ℓ`. -/
noncomputable def quadField (l m : Phase d) (c : ℝ) : Phase d →L[ℝ] Phase d :=
  (pairL m).smulRight (hamVec l) + (pairL l).smulRight (hamVec m) +
    c • (pairL l).smulRight (hamVec l)

/-- The flow of `Q = ℓ m + (c/2) ℓ²` at the time `s`: the exponential `exp(s X_Q)` in the algebra of
linear maps of `ℝ^{2d}`.  (If `{ℓ,m} = 0`, then `X_Q² = 0` and it is `1 + s X_Q`.) -/
noncomputable def quadFlow (l m : Phase d) (c s : ℝ) : Phase d →L[ℝ] Phase d :=
  NormedSpace.exp (s • quadField l m c)

/-- The conclusion (4.4) of Lemma 4.2 for the pair `(m,c)`: `{ℓ,m} = 0`, that is `ℓ(X_m) = 0`, and
`dΦ^τ(z)` is the time-one flow of `Q = ℓ m + (c/2) ℓ²`, where `ℓ = dH(z)`. -/
structure IsReturnForm (W : Pos d → ℝ) (z m : Phase d) (c : ℝ) : Prop where
  /-- `{ℓ,m} = 0`. -/
  commute : pair (dH W z) (hamVec m) = 0
  /-- `dΦ^τ(z) = exp(X_Q)`. -/
  monodromy : fderiv ℝ (flow W (period W z)) z = quadFlow (dH W z) m c 1

/-- `D(M) = det(A + iB)` for a linear map `M = (A B; C D)` of `ℝ^{2d}`, `M(y,η) = (Ay+Bη, Cy+Dη)`.

If `M` is symplectic, then `(A+iB)(A+iB)^* = AAᵀ + BBᵀ` is positive definite, so `D(M) ≠ 0`.  The
metaplectic operators of `M` map the Gaussian `e^{-|y|²/2}` to a Gaussian whose value at `y = 0` is
`± D(M)^{-1/2}`. -/
noncomputable def gaussDet (M : Phase d →L[ℝ] Phase d) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin d =>
    ((M (EuclideanSpace.single j 1, 0)).1 i : ℂ) +
      Complex.I * ((M (0, EuclideanSpace.single j 1)).1 i : ℂ))

/-- `w` is the end value `r(b)` of the continuous square root `r` of `D` along `[0,b]` with
`r(0) = 1`.  If `D` is continuous without zeros on `[0,b]` and `D(0) = 1`, there is exactly one such
`w`, and `w² = D(b)`. -/
def IsSqrtEnd (D : ℝ → ℂ) (b : ℝ) (w : ℂ) : Prop :=
  ∃ r : ℝ → ℂ, ContinuousOn r (Icc 0 b) ∧ r 0 = 1 ∧ (∀ t ∈ Icc 0 b, r t ^ 2 = D t) ∧ r b = w

/-- The path `s ↦ 1 + s (M - 1)`, `M = dΦ^τ(z)`, from `1` to `dΦ^τ(z)`.

By Lemma 4.2, for `σ`-almost every `z ∈ 𝒵` one has `M = exp(X_Q) = 1 + X_Q` with `X_Q² = 0`.  So this
path is `s ↦ exp(s X_Q)`, the flow of the quadratic Hamiltonian `Q` (part (1) of
`SignExponentWellDefined`).  Written in this way it does not depend on the choice of `(m,c)`. -/
noncomputable def returnPath (W : Pos d → ℝ) (z : Phase d) (s : ℝ) : Phase d →L[ℝ] Phase d :=
  1 + s • (fderiv ℝ (flow W (period W z)) z - 1)

open Classical in
/-- **The sign exponent** `μ(z) ∈ {0,1}`, (4.6), in elementary terms.

There are two paths of symplectic maps from `1` to `dΦ^τ(z)`: `t ↦ dΦ^t(z)`, `0 ≤ t ≤ τ`, and
`s ↦ exp(s X_Q)`, `0 ≤ s ≤ 1`, which is `returnPath`.  `μ = 0` if the continuous square roots of
`det(A+iB)` along the two paths have the same end value, and `μ = 1` if the end values differ (by the
factor `-1`).

The paper defines `μ` by `K₀(τ) = (-1)^μ e^{-iQ̂}` with metaplectic operators.  Applied to the
Gaussian `e^{-|y|²/2}` both sides are Gaussians whose values at `0` are the inverses of the two end
values.  So the definitions agree; `SignExponentMetaplectic` states this.

At the points of `𝒵` where `dΦ^τ(z)` is not of the form `exp(X_Q)` the value has no meaning; these
points have `σ`-measure `0` (`ReturnMap`). -/
noncomputable def signExp (W : Pos d → ℝ) (z : Phase d) : ℕ :=
  if ∃ w : ℂ, IsSqrtEnd (fun t => gaussDet (fderiv ℝ (flow W t) z)) (period W z) w ∧
      IsSqrtEnd (fun s => gaussDet (returnPath W z s)) 1 w
  then 0 else 1

/-- The phase `α_h(z) = -S(z)/(2πh) + μ(z)/2`, (4.7). -/
noncomputable def phase (W : Pos d → ℝ) (h : ℝ) (z : Phase d) : ℝ :=
  -(action W z) / (2 * Real.pi * h) + (signExp W z : ℝ) / 2

end SignExponent

/-! ## 7. The variational problem -/

section Variational

variable {d : ℕ}

/-- `𝖡₂(x) = x² - x + 1/6` for `0 ≤ x < 1`, continued with period `1`.  `Int.fract x` is the
fractional part `x - ⌊x⌋ ∈ [0,1)`. -/
noncomputable def bern2 (x : ℝ) : ℝ := Int.fract x ^ 2 - Int.fract x + 1 / 6

/-- The trial functions of (4.11): real `V ∈ L²(n₀ dx)`, over `ℝ^d` or over the cell.  In the
periodic case `V` is a periodic function on `ℝ^d` (it has to be evaluated along orbits that leave the
cell). -/
structure IsTrial (g : Geom) (W V : Pos d → ℝ) : Prop where
  /-- Periodic in the periodic case. -/
  invariant : g.Invariant V
  /-- `∫ n₀ V² < ∞`, and `V` is measurable up to a null set. -/
  memLp : MemLp V 2 ((volume.restrict (g.cell d)).withDensity
    fun x => ENNReal.ofReal (levelDensity W x))

/-- `∫ n₀ V² dx`. -/
noncomputable def quadTerm (g : Geom) (W V : Pos d → ℝ) : ℝ :=
  ∫ x in g.cell d, levelDensity W x * V x ^ 2

/-- The functional (4.11):
`J_h(V) = ½ { -∫ n₀ V² dx + (2π)^{-d} ∫_𝒵 ω² 𝖡₂(α_h - V̄/ω) dσ }`.

For `V ∈ L²(n₀ dx)` both integrals converge (`FunctionalWellDefined`).  For other `V` the value has
no meaning. -/
noncomputable def functionalJ (g : Geom) (W : Pos d → ℝ) (h : ℝ) (V : Pos d → ℝ) : ℝ :=
  (1 / 2) * (-quadTerm g W V + cPi d * ∫ z in closedPts W,
    frequency W z ^ 2 * bern2 (phase W h z - orbitMean W V z / frequency W z) ∂liouville g W)

/-- `m_h = sup_V J_h(V)` over the trial functions, (4.11).  By `FunctionalJ` the supremum is attained,
so it is the maximum, and the convention for unbounded sets plays no role. -/
noncomputable def mh (g : Geom) (W : Pos d → ℝ) (h : ℝ) : ℝ :=
  sSup (functionalJ g W h '' {V | IsTrial g W V})

/-- The measure `ν` of Section 9: the image of `(2π)^{-d} ω² 1_𝒵 σ` under the action `S`. -/
noncomputable def actionMeasure (g : Geom) (W : Pos d → ℝ) : Measure ℝ :=
  Measure.map (action W) (((liouville g W).restrict (closedPts W)).withDensity
    fun z => ENNReal.ofReal (cPi d * frequency W z ^ 2))

/-- `ν` is a **Rajchman measure**: a finite measure on `ℝ` with `∫ e^{iξa} dν(a) → 0` as `ξ → ∞`
(Section 9). -/
def IsRajchman (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧
    Tendsto (fun ξ : ℝ => ∫ a, Complex.exp (Complex.I * ξ * a) ∂ν) atTop (𝓝 0)

/-- The actions of the closed orbits are bounded from below: `S ≥ S₀` almost everywhere on `𝒵`, with a
constant `S₀ > 0`. -/
def ActionGap (g : Geom) (W : Pos d → ℝ) : Prop :=
  ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ᵐ z ∂liouville g W, z ∈ closedPts W → S₀ ≤ action W z

/-- `T_h(ρ) = h^{d+2} T(h^{-d} ρ)` (Section 4.1). -/
noncomputable def semiT (g : Geom) (h : ℝ) (ρ : Pos d → ℝ) : ℝ :=
  h ^ (d + 2) * energyT g (mult (h ^ d)⁻¹ ρ)

end Variational

/-! ## 8. Part I: the expected term is false -/

/-- **Theorem 1.1.**  For every `d ≥ 2` the expected term is wrong for `ρ = (1+|x|²)^{-d}`, and for
some smooth, strictly positive density with Gaussian decay.  In both cases
`limsup_N ℰ(ρ_N)/P(ρ_N) > β_d`.

Sanity check: both densities have `√ρ ∈ H¹`, so by the first project `T`, `B`, `P` are finite and
`P > 0`; the statement does not use junk values. -/
def ExpectedTermFails : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (¬ ExpectedTerm .whole (powerDensity d d) ∧
      ((expectedCoeff d : ℝ) : EReal) < limsupRatio .whole (powerDensity d d)) ∧
    ∃ ρ : Pos d → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ GaussianDecay ρ ∧
      ¬ ExpectedTerm .whole ρ ∧ ((expectedCoeff d : ℝ) : EReal) < limsupRatio .whole ρ

/-- **Theorem 2.1.**  With `N = h^{-d}`, the limit superior of `ℰ(h^{-d}ρ_∞)/P(h^{-d}ρ_∞)` for `h ↓ 0`
is at least `(d²-4)/(3d²)` if `d ≥ 3` and at least `1/40` if `d = 2`; both numbers are larger than
`β_d`.  For `d = 3` and `h = 1/n`, `n ≥ 1`, the quotient is at least
`(5/27)(1 - 3/(2n) - 9/(10n²))`, (2.3), which is larger than `β_3 = 1/9` for `n ≥ 5`.

Sanity check: `(d²-4)/(3d²) = (1+2/d) β_d`; for `n = 5` the bound is `83/675 > 75/675`.  (For `n = 0`
Lean's division by zero would make (2.3) false; hence `1 ≤ n`.) -/
def ElementaryCounterexample : Prop :=
  (∀ d : ℕ, 3 ≤ d →
    (((((d : ℝ) ^ 2 - 4) / (3 * (d : ℝ) ^ 2) : ℝ)) : EReal) ≤
      limsup (fun h : ℝ => ((ratioMult .whole (fishEye d) (h ^ d)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) ∧
    expectedCoeff d < ((d : ℝ) ^ 2 - 4) / (3 * (d : ℝ) ^ 2)) ∧
  (((1 / 40 : ℝ) : EReal) ≤
      limsup (fun h : ℝ => ((ratioMult .whole (fishEye 2) (h ^ 2)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) ∧
    expectedCoeff 2 < 1 / 40) ∧
  (∀ n : ℕ, 1 ≤ n →
    5 / 27 * (1 - 3 / (2 * (n : ℝ)) - 9 / (10 * (n : ℝ) ^ 2)) ≤
      ratioMult .whole (fishEye 3) ((n : ℝ) ^ 3)) ∧
  ∀ n : ℕ, 5 ≤ n → expectedCoeff 3 < 5 / 27 * (1 - 3 / (2 * (n : ℝ)) - 9 / (10 * (n : ℝ) ^ 2))

/-- The two-sided bound of Theorem 3.1 with the constant `C`: `|ℰ(ρ)| ≤ C P(ρ)` for every `ρ ≥ 0` with
`√ρ ∈ H¹(ℝ^d)`.  Such a constant exists for every `d ≥ 2` (`Kinetic.TwoSidedHeadline`, proved in the
first project). -/
def TwoSidedWith (d : ℕ) (C : ℝ) : Prop :=
  ∀ ρ : Pos d → ℝ, IsH1Density ρ → |excess .whole ρ| ≤ C * energyP .whole ρ

/-- **Theorem 3.3 (locality).**  If `ρ`, `ρ̃` have `√ρ, √ρ̃ ∈ H¹(ℝ^d)` and agree for `|x| < 2R`, then
`(1/N)|ℰ(Nρ) - ℰ(Nρ̃)| ≤ (8C_d + 5/2)(tail_R(ρ) + tail_R(ρ̃))` for all `N > 0`, where `C_d` is any
constant for which Theorem 3.1 holds.

`ρ = ρ̃` is required almost everywhere only.  The densities may vanish on open sets.  The tails are
finite for these densities, so `toReal` does not lose anything.

Sanity check: `TwoSidedWith d C` holds for some `C`, so the statement is not empty; for `ρ = ρ̃` it is
trivial, and for `R → ∞` with fixed densities the right side tends to `0`. -/
def Locality : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ C : ℝ, TwoSidedWith d C →
    ∀ (R : ℝ) (ρ ρ' : Pos d → ℝ), 0 < R → IsH1Density ρ → IsH1Density ρ' →
      (∀ᵐ x, ‖x‖ < 2 * R → ρ x = ρ' x) → ∀ N : ℝ, 0 < N →
        (1 / N) * |excess .whole (mult N ρ) - excess .whole (mult N ρ')| ≤
          (8 * C + 5 / 2) * ((tailE R ρ).toReal + (tailE R ρ').toReal)

/-- **Lemma 3.4**, first part: the densities `ρ_R`, `R ≥ 1`, are smooth and strictly positive, agree
with `ρ_∞` for `|x| ≤ R`, and have Gaussian decay.

Sanity check: `cutExponent` is `0` on `(-∞,1]`, so `ρ_R = ρ_∞` on the ball by definition. -/
def CutDensityDecay : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ R : ℝ, 1 ≤ R →
    ContDiff ℝ ∞ (cutFishEye d R) ∧ (∀ x, 0 < cutFishEye d R x) ∧
      (∀ x, ‖x‖ ≤ R → cutFishEye d R x = fishEye d x) ∧ GaussianDecay (cutFishEye d R)

/-- **(3.3)**, second part of Lemma 3.4: with a constant `A` that depends on `d` only,
`tail_{R/2}(ρ_R) + tail_{R/2}(ρ_∞) ≤ A R^{-d-2}` and `|P(ρ_R) - P(ρ_∞)| ≤ A R^{-d-2}`.

The paper has this for `R ≥ 2`; it is true for all `R > 0`. -/
def CutDensityTails : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 0 < R →
    tailE (R / 2) (cutFishEye d R) + tailE (R / 2) (fishEye d) ≤
        ENNReal.ofReal (A * (R ^ (d + 2))⁻¹) ∧
      |energyP .whole (cutFishEye d R) - energyP .whole (fishEye d)| ≤ A * (R ^ (d + 2))⁻¹

/-- The tail per cell of Proposition 7.1: the integral of `|∇√ρ|² + R^{-2} ρ` over the points of the
centred cell `[-Λ/2, Λ/2)^d` with `|x| > R/2`, in `[0,∞]`. -/
noncomputable def tailPerCell {d : ℕ} (Λ R : ℝ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  dirichletOn {x : Pos d | (∀ i, -Λ / 2 ≤ x i ∧ x i < Λ / 2) ∧ R / 2 < ‖x‖} (fun x => √(ρ x)) +
    ∫⁻ x in {x : Pos d | (∀ i, -Λ / 2 ≤ x i ∧ x i < Λ / 2) ∧ R / 2 < ‖x‖},
      ENNReal.ofReal (ρ x / R ^ 2)

/-- **Proposition 7.1.**  Let `R > 0`, `Λ ≥ 4R`, `ρ ≥ 0` on `ℝ^d` with `√ρ ∈ H¹(ℝ^d)`, and `ρ̃ ≥ 0`
`Λℤ^d`-periodic with `√ρ̃ ∈ H¹_loc`, `ρ̃ = ρ` for `|x| < 2R`.  Then for all `N > 0`
`(1/N)|ℰ(Nρ̃) - ℰ(Nρ)| ≤ (8C_d + 5/2)(tail_R^per(ρ̃) + tail_R(ρ))`, where `ℰ(Nρ̃)` is per cell and `C_d`
is any constant for which Theorem 3.1 holds. -/
def LocalityPeriodic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ C : ℝ, TwoSidedWith d C → ∀ R Λ : ℝ, 0 < R → 4 * R ≤ Λ →
    ∀ ρ ρ' : Pos d → ℝ, IsH1Density ρ → Geom.Invariant ρ' (.periodic Λ) → (∀ᵐ x, 0 ≤ ρ' x) →
      MemH1Loc (fun x => √(ρ' x)) → (∀ᵐ x, ‖x‖ < 2 * R → ρ' x = ρ x) → ∀ N : ℝ, 0 < N →
        (1 / N) * |excess (.periodic Λ) (mult N ρ') - excess .whole (mult N ρ)| ≤
          (8 * C + 5 / 2) * ((tailPerCell Λ R ρ').toReal + (tailE R ρ).toReal)

/-- **Corollary 3.5.**  (1) There is `R_d` such that for every `R ≥ R_d` the density `ρ_R` has
`limsup_N ℰ(Nρ_R)/P(Nρ_R) > β_d`.  (2) For every `K` there is `R_{d,K}` such that the same is true for
every `R ≥ R_{d,K}` and every density `ρ` with `√ρ ∈ H¹(ℝ^d)` that is equal to `ρ_∞` for `|x| ≤ R` and
has `tail_{R/2}(ρ) ≤ K R^{-d-2}`.

**Deviation from the paper.**  The paper prints (2) for `K = 1` only.  That sentence is contained in
(2), but alone it is empty for `2 ≤ d ≤ 26`: `tail_{R/2}` integrates over `|x| > R/4`, and the part
`R/4 < |x| < R`, where `ρ = ρ_∞`, already gives more than `R^{-d-2}` (in the limit `570 R^{-4}` for
`d = 2` and `3268 R^{-5}` for `d = 3`).  The proof of the paper gives (2) for every `K`.

Sanity check: by (3.3) (`CutDensityTails`) the densities `ρ_R` satisfy the hypothesis of (2) with `K = A(d)`, so (2) is
not empty for large `K` and it implies (1). -/
def GaussianCounterexample : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∃ Rd : ℝ, 1 ≤ Rd ∧ ∀ R : ℝ, Rd ≤ R →
      ((expectedCoeff d : ℝ) : EReal) < limsupRatioMult .whole (cutFishEye d R)) ∧
    ∀ K : ℝ, ∃ Rd : ℝ, 1 ≤ Rd ∧ ∀ R : ℝ, Rd ≤ R →
      ∀ ρ : Pos d → ℝ, IsH1Density ρ → (∀ᵐ x, ‖x‖ ≤ R → ρ x = fishEye d x) →
        tailE (R / 2) ρ ≤ ENNReal.ofReal (K * (R ^ (d + 2))⁻¹) →
          ((expectedCoeff d : ℝ) : EReal) < limsupRatioMult .whole ρ

/-! ## 9. Part II: closed orbits (Section 4) -/

/-- **Lemma 4.1.**  For `σ`-almost every `z = (x,p) ∈ Σ`: if the orbit of `z` returns to the position
`x` at a time `t ≠ 0`, then `Φ^t(z) = z`.  In the periodic case "returns" means the position in `ℝ^d`,
not modulo the lattice.

Sanity check: for `W` constant the orbits are straight lines, `x + 2tp = x` only for `t = 0`. -/
def LoopsAreClosedOrbits : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    ∀ᵐ z ∂liouville g (potential ρ), ∀ t : ℝ, t ≠ 0 →
      (flow (potential ρ) t z).1 = z.1 → flow (potential ρ) t z = z

/-- The first conclusion of Lemma 4.2 at the point `z`: there are a neighbourhood `O` of `z` and a
smooth function `ϑ` on `O` with `ϑ(z) = τ(z)`, such that the set of the `z' ∈ O ∩ Σ` with
`Φ^{ϑ(z')}(z') = z'` has density `1` at `z` with respect to `σ`.

The paper takes a neighbourhood in `Σ`; a function that is smooth on an open subset of the
hypersurface `Σ` is locally the restriction of a smooth function on `ℝ^{2d}`.  `σ` is taken here with
positions in all of `ℝ^d`, also in the periodic case, so that the boundary of the cell plays no
role. -/
def HasReturnTime {d : ℕ} (W : Pos d → ℝ) (z : Phase d) : Prop :=
  ∃ (O : Set (Phase d)) (θ : Phase d → ℝ), IsOpen O ∧ z ∈ O ∧ ContDiffOn ℝ ∞ θ O ∧
    θ z = period W z ∧
    Tendsto (fun r : ℝ =>
      liouvilleOn W univ (Metric.ball z r \ {z' | z' ∈ O ∧ flow W (θ z') z' = z'}) /
        liouvilleOn W univ (Metric.ball z r)) (𝓝[>] 0) (𝓝 0)

/-- **Lemma 4.2.**  (1) `σ`-almost every `z ∈ 𝒵` has a smooth return time in the sense of
`HasReturnTime`.  (2) For every such `z` there are a linear form `m` and a number `c` with
`{ℓ,m} = 0` such that `dΦ^τ(z)` is the time-one flow of `Q = ℓm + (c/2)ℓ²`, `ℓ = dH(z)`.  (3) The form
`Q` is determined by `dΦ^τ(z)`.

Sanity check: at an equilibrium-free point the direction of the flow is an eigenvector,
`dΦ^τ(z) X_H = X_H`; this is `exp(X_Q) X_ℓ = X_ℓ`, because `ℓ(X_ℓ) = 0` and `m(X_ℓ) = 0`. -/
def ReturnMap : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (∀ᵐ z ∂liouville g (potential ρ), z ∈ closedPts (potential ρ) →
      HasReturnTime (potential ρ) z) ∧
    (∀ z ∈ closedPts (potential ρ), HasReturnTime (potential ρ) z →
      ∃ (m : Phase d) (c : ℝ), IsReturnForm (potential ρ) z m c) ∧
    ∀ z ∈ closedPts (potential ρ), ∀ (m m' : Phase d) (c c' : ℝ),
      IsReturnForm (potential ρ) z m c → IsReturnForm (potential ρ) z m' c' →
        ∀ v : Phase d,
          pair (dH (potential ρ) z) v * pair m v + c / 2 * pair (dH (potential ρ) z) v ^ 2 =
            pair (dH (potential ρ) z) v * pair m' v + c' / 2 * pair (dH (potential ρ) z) v ^ 2

/-- The sign exponent is well defined (text after (4.6)).  For `σ`-almost every `z ∈ 𝒵` and every
`(m,c)` as in Lemma 4.2:

(1) `returnPath` is the flow of `Q`: `exp(s X_Q) = 1 + s (dΦ^τ(z) - 1)` for all `s`;
(2) the two continuous square roots exist and are unique, and their end values `w₁` (along the orbit)
and `w₂` (along `exp(sX_Q)`) satisfy `w₁ = (-1)^μ w₂` (this is `k = 1`); after `k ≥ 1` periods the
signs multiply: along `0 ≤ t ≤ kτ` and `0 ≤ s ≤ k` the end values satisfy `w₁ = (-1)^{kμ} w₂`, which is
`K₀(kτ) = (-1)^{kμ} e^{-ikQ̂}`;
(3) `μ` is constant along the orbit.

Sanity check: for the fish-eye density a numerical computation gives `μ = 0` for odd `d` and `μ = 1`
for even `d`, for all orbits, which agrees with Theorem 2.1. -/
def SignExponentWellDefined : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    ∀ᵐ z ∂liouville g (potential ρ), z ∈ closedPts (potential ρ) →
      (∀ (m : Phase d) (c : ℝ), IsReturnForm (potential ρ) z m c →
        ∀ s : ℝ, quadFlow (dH (potential ρ) z) m c s = returnPath (potential ρ) z s) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∃ w₁ w₂ : ℂ,
          (∀ w, IsSqrtEnd (fun t => gaussDet (fderiv ℝ (flow (potential ρ) t) z))
            (k * period (potential ρ) z) w ↔ w = w₁) ∧
          (∀ w, IsSqrtEnd (fun s => gaussDet (returnPath (potential ρ) z s)) k w ↔ w = w₂) ∧
          w₁ = (-1) ^ (k * signExp (potential ρ) z) * w₂) ∧
      ∀ t : ℝ, signExp (potential ρ) (flow (potential ρ) t z) = signExp (potential ρ) z

/-- **Lemma 4.3.**  Let `D ⊂ ℝ^d` be a Borel set, in the periodic case a `Λℤ^d`-periodic one.  Then
(4.8) holds:
`(2π)^{-d} ∫_{𝒵_D} ω² dσ ≤ (2π)^{-d} ∫_{Σ, x ∈ D} |∇W|²/W dσ = (8/d) ∫_D |∇√ρ|² dx`.
In particular `𝒜(ρ) ≤ (8/d) P(ρ) < ∞`, and the inequality is strict unless `ρ` is constant.

All integrals are in `[0,∞]`.  The paper does not say that `D` is periodic in the periodic case; the
proof needs it (the invariance of `σ` per cell holds for periodic integrands only).  For a Borel set `D` that is neither open nor closed the set `𝒵_D` need not be
Borel; the integral over it is then the one over a measurable hull.

Sanity check: for `ρ_∞` and `d = 3`, `𝒜/P = 12 q_3 = 64/45 < 8/3`. -/
def ClosedOrbitWeight : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (∀ D : Set (Pos d), MeasurableSet D → g.Invariant (fun x => x ∈ D) →
      ENNReal.ofReal (cPi d) * ∫⁻ z in closedPtsIn (potential ρ) D,
          ENNReal.ofReal (frequency (potential ρ) z ^ 2) ∂liouville g (potential ρ) ≤
        ENNReal.ofReal (cPi d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
          ENNReal.ofReal (‖gradient (potential ρ) z.1‖ ^ 2 / potential ρ z.1)
            ∂liouville g (potential ρ) ∧
      ENNReal.ofReal (cPi d) * ∫⁻ z in {z : Phase d | z.1 ∈ D},
          ENNReal.ofReal (‖gradient (potential ρ) z.1‖ ^ 2 / potential ρ z.1)
            ∂liouville g (potential ρ) =
        ENNReal.ofReal (8 / d) *
          ∫⁻ x in D ∩ g.cell d, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2)) ∧
    orbitWeightE g (potential ρ) ≤ ENNReal.ofReal (8 / d) * gradE g ρ ∧
    orbitWeightE g (potential ρ) ≠ ⊤ ∧
    ((∃ x y, ρ x ≠ ρ y) → orbitWeight g (potential ρ) < 8 / d * energyP g ρ)

/-- The functional (4.11) is well defined ("This is well defined, because ..."): for trial functions
both integrals converge absolutely, `(2π)^{-d} ∫_𝒵 V̄² dσ ≤ ∫ n₀ V² dx`, and `J_h(V)` depends only on
the class of `V` modulo null sets.

Sanity check: `V = 0` is a trial function, with mean `0`. -/
def FunctionalWellDefined : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    ∀ V : Pos d → ℝ, IsTrial g (potential ρ) V →
      IntegrableOn (fun x => levelDensity (potential ρ) x * V x ^ 2) (g.cell d) ∧
      IntegrableOn (fun z => orbitMean (potential ρ) V z ^ 2) (closedPts (potential ρ))
        (liouville g (potential ρ)) ∧
      cPi d * ∫ z in closedPts (potential ρ), orbitMean (potential ρ) V z ^ 2
        ∂liouville g (potential ρ) ≤ quadTerm g (potential ρ) V ∧
      ∀ h : ℝ, 0 < h →
        IntegrableOn (fun z => frequency (potential ρ) z ^ 2 * bern2 (phase (potential ρ) h z -
            orbitMean (potential ρ) V z / frequency (potential ρ) z)) (closedPts (potential ρ))
          (liouville g (potential ρ)) ∧
        ∀ V' : Pos d → ℝ, IsTrial g (potential ρ) V' → V =ᵐ[volume.restrict (g.cell d)] V' →
          functionalJ g (potential ρ) h V = functionalJ g (potential ρ) h V'

/-- **Lemma 4.4.**  `J_h` is concave on `L²(n₀ dx)`, Lipschitz continuous on bounded subsets uniformly
in `h`, and the supremum `m_h` is attained.  Moreover (4.12):
`-𝒜/24 ≤ J_h(0) ≤ m_h ≤ 𝒜/12`.

`IsGreatest S a` says that `a ∈ S` and `a` is an upper bound of `S`.

Sanity check: `-1/12 ≤ 𝖡₂ ≤ 1/6`, so for `V = 0` the integral lies between `-𝒜/12` and `𝒜/6`, and `J_h`
has the factor `½`.  If `𝒵` is a null set, then `m_h = 0`. -/
def FunctionalJ : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (∀ h : ℝ, 0 < h →
      ConcaveOn ℝ {V : Pos d → ℝ | IsTrial g (potential ρ) V} (functionalJ g (potential ρ) h) ∧
      IsGreatest (functionalJ g (potential ρ) h '' {V | IsTrial g (potential ρ) V})
        (mh g (potential ρ) h) ∧
      -(orbitWeight g (potential ρ)) / 24 ≤ functionalJ g (potential ρ) h 0 ∧
      functionalJ g (potential ρ) h 0 ≤ mh g (potential ρ) h ∧
      mh g (potential ρ) h ≤ orbitWeight g (potential ρ) / 12) ∧
    ∀ R : ℝ, ∃ A : ℝ, ∀ h : ℝ, 0 < h → ∀ V V' : Pos d → ℝ,
      IsTrial g (potential ρ) V → IsTrial g (potential ρ) V' →
      quadTerm g (potential ρ) V ≤ R ^ 2 → quadTerm g (potential ρ) V' ≤ R ^ 2 →
        |functionalJ g (potential ρ) h V - functionalJ g (potential ρ) h V'| ≤
          A * √(quadTerm g (potential ρ) (V - V'))

/-! ## 10. Part II: the expansion (Theorems 1.2 and 6.1) -/

/-- **Theorem 6.1.**  Let `d ≥ 2` and let `ρ` be in one of the two classes.  Then, as `h ↓ 0`,
`T_h(ρ) = B(ρ) + h² { β_d P(ρ) + m_h(ρ) } + o(h²)`, and `-𝒜/24 ≤ m_h ≤ 𝒜/12` for every `h > 0`.

The first conjunct says that all energies are finite, so that the real values have a meaning.

Sanity check: for a constant periodic density `𝒵` is empty, `P = 0`, `m_h = 0` and `T = B`. -/
def Expansion : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    Finite3 g ρ ∧ (∀ h : ℝ, 0 < h → Finite3 g (mult (h ^ d)⁻¹ ρ)) ∧
    ((fun h : ℝ => semiT g h ρ -
        (energyB g ρ + h ^ 2 * (expectedCoeff d * energyP g ρ + mh g (potential ρ) h)))
      =o[𝓝[>] 0] fun h : ℝ => h ^ 2) ∧
    ∀ h : ℝ, 0 < h → -(orbitWeight g (potential ρ)) / 24 ≤ mh g (potential ρ) h ∧
      mh g (potential ρ) h ≤ orbitWeight g (potential ρ) / 12

/-- **Theorem 1.2.**  With `h = N^{-1/d}`,
`T(ρ_N) = B(ρ_N) + N^{1-2/d} { β_d P(ρ) + m_h(ρ) } + o(N^{1-2/d})` as `N → ∞`, and
`-𝒜/24 ≤ m_h ≤ 𝒜/12`.  In the periodic case `T(ρ_N)` and `B(ρ_N)` are per cell of `ρ_N`, whose volume
is `N` times the volume of the cell of `ρ`; `P(ρ)`, `m_h`, `𝒜` belong to `ρ` and its cell.

The first conjunct says that all energies are finite, and the last one that `𝒜 ≤ (8/d) P(ρ)`.  That
`m_h` is the maximum of a concave functional is `FunctionalJ`.

Sanity check: by `ScalingRelations` this is `Expansion` multiplied by `N`. -/
def ExpansionInN : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    Finite3 g ρ ∧ (∀ N : ℝ, 0 < N → Finite3 (slowGeom d g N) (slow ρ N)) ∧
    ((fun N : ℝ => energyT (slowGeom d g N) (slow ρ N) - (energyB (slowGeom d g N) (slow ρ N) +
        N ^ (1 - 2 / d : ℝ) *
          (expectedCoeff d * energyP g ρ + mh g (potential ρ) (N ^ (-(1 / d) : ℝ)))))
      =o[atTop] fun N : ℝ => N ^ (1 - 2 / d : ℝ)) ∧
    (∀ h : ℝ, 0 < h → -(orbitWeight g (potential ρ)) / 24 ≤ mh g (potential ρ) h ∧
      mh g (potential ρ) h ≤ orbitWeight g (potential ρ) / 12) ∧
    orbitWeight g (potential ρ) ≤ 8 / d * energyP g ρ

/-! ## 11. Consequences and examples (Section 8) -/

/-- **Corollary 8.1.**  Let `ρ` be in one of the two classes.  (1) If `ρ` is not constant, all limit
points of `ℰ(ρ_N)/P(ρ_N)` lie in `[β_d - 𝒜/(24P), β_d + 𝒜/(12P)]`, and this interval is contained in
`((d-3)/(3d), 1/3)`.  (2) If `σ(𝒵) = 0`, then the expected term is right.

Part (2) is stated also for constant periodic densities, which Section 8 excludes; there it says that
`T(ρ_N) = B(ρ_N)`, see `ConstantDensity`.

Sanity check: `β_d + (8/d)/12 = 1/3` and `β_d - (8/d)/24 = (d-3)/(3d)`. -/
def LimitPointsBounds : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    ((∃ x y, ρ x ≠ ρ y) →
      LimitPoints g ρ ⊆ Icc (expectedCoeff d - orbitWeight g (potential ρ) / (24 * energyP g ρ))
        (expectedCoeff d + orbitWeight g (potential ρ) / (12 * energyP g ρ)) ∧
      Icc (expectedCoeff d - orbitWeight g (potential ρ) / (24 * energyP g ρ))
        (expectedCoeff d + orbitWeight g (potential ρ) / (12 * energyP g ρ)) ⊆
          Ioo (((d : ℝ) - 3) / (3 * d)) (1 / 3)) ∧
    (liouville g (potential ρ) (closedPts (potential ρ)) = 0 → ExpectedTerm g ρ)

/-- **Corollary 8.3.**  If `σ(𝒵) > 0` and the functions `S` and `μ` are constant almost everywhere on
`𝒵`, then the set of limit points of `ℰ(ρ_N)/P(ρ_N)` is exactly the interval
`[β_d - 𝒜/(24P), β_d + 𝒜/(12P)]`.  (`σ(𝒵) > 0` implies that `ρ` is not constant.)

Sanity check: the fish-eye density satisfies the hypothesis, with `S = 2π`. -/
def OnePhase : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    0 < liouville g (potential ρ) (closedPts (potential ρ)) →
    (∃ (S₀ : ℝ) (μ₀ : ℕ), ∀ᵐ z ∂liouville g (potential ρ), z ∈ closedPts (potential ρ) →
      action (potential ρ) z = S₀ ∧ signExp (potential ρ) z = μ₀) →
    LimitPoints g ρ =
      Icc (expectedCoeff d - orbitWeight g (potential ρ) / (24 * energyP g ρ))
        (expectedCoeff d + orbitWeight g (potential ρ) / (12 * energyP g ρ))

/-- **Theorem 8.5.**  The expected term is right for `e^{-a|x|²}`, `a > 0`, and for `(1+|x|²)^{-s}`,
`s > d/2`, `s ≠ d`.

Sanity check: `s > d/2` is exactly the condition for `ρ ∈ L¹`; for `s = d` the statement is false by
`ExpectedTermFails`. -/
def GaussianAndPower : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ a : ℝ, 0 < a → ExpectedTerm .whole (gaussDensity d a)) ∧
    ∀ s : ℝ, (d : ℝ) / 2 < s → s ≠ d → ExpectedTerm .whole (powerDensity d s)

/-- `q_d = 2(d²-1)/(3d²(d+2))`, (8.4). -/
noncomputable def qCoeff (d : ℕ) : ℝ :=
  2 * ((d : ℝ) ^ 2 - 1) / (3 * (d : ℝ) ^ 2 * ((d : ℝ) + 2))

/-- `θ_R = (1 - (2R/(1+R²))^{d+2}) P(ρ_∞)/P(ρ_R)`, (8.4). -/
noncomputable def thetaCoeff (d : ℕ) (R : ℝ) : ℝ :=
  (1 - (2 * R / (1 + R ^ 2)) ^ (d + 2)) *
    (energyP .whole (fishEye d) / energyP .whole (cutFishEye d R))

/-- **Theorem 1.3.**  For `ρ = (1+|x|²)^{-d}` the set of limit points of `ℰ(ρ_N)/P(ρ_N)` as `N → ∞` is
the interval `[β_d - q_d/2, β_d + q_d]`.

Sanity check: it is `[7/135, 31/135]` for `d = 3` and `[-1/16, 1/8]` for `d = 2`. -/
def FishEyeLimitPoints : Prop :=
  ∀ d : ℕ, 2 ≤ d → LimitPoints .whole (powerDensity d d) =
    Icc (expectedCoeff d - qCoeff d / 2) (expectedCoeff d + qCoeff d)

/-- **Theorem 8.6.**  (a) The set of limit points of `ℰ(Nρ_∞)/P(Nρ_∞)` for `N → ∞` is
`[β_d - q_d/2, β_d + q_d]`.  (b) For every `R > 1` the set of limit points of `ℰ(Nρ_R)/P(Nρ_R)` is
`[β_d - q_d θ_R/2, β_d + q_d θ_R]`, and `θ_R → 1` as `R → ∞`.

Sanity check: `0 < θ_R` for `R > 1`, since `2R < 1 + R²`; so the interval in (b) is not a point. -/
def FishEyeFamilies : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    {L : ℝ | MapClusterPt L atTop (ratioMult .whole (fishEye d))} =
      Icc (expectedCoeff d - qCoeff d / 2) (expectedCoeff d + qCoeff d) ∧
    (∀ R : ℝ, 1 < R → {L : ℝ | MapClusterPt L atTop (ratioMult .whole (cutFishEye d R))} =
      Icc (expectedCoeff d - qCoeff d * thetaCoeff d R / 2)
        (expectedCoeff d + qCoeff d * thetaCoeff d R)) ∧
    Tendsto (thetaCoeff d) atTop (𝓝 1)

/-! ## 12. The criterion (Section 9) and the converse (Section 10) -/

/-- **Theorem 9.1.**  Let `ρ` be in one of the two classes and `ν` the distribution of the actions.
(a) If `ν` is a Rajchman measure, the expected term is right.  (b) If the actions are bounded from
below by a positive constant and `limsup_N ℰ(ρ_N)/P(ρ_N) ≤ β_d`, then `ν` is a Rajchman measure.
(c) For periodic `ρ` the actions are bounded from below.  (d) If the actions are bounded from below,
the expected term is right if and only if `ν` is a Rajchman measure; and if it is not right, then
`limsup_N ℰ(ρ_N)/P(ρ_N) > β_d`.

Sanity check: `ν` is a finite measure by `ClosedOrbitWeight`, with mass `𝒜`; if `σ(𝒵) = 0` it is `0`
and a Rajchman measure, and (a) becomes the second part of Corollary 8.1. -/
def Criterion : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (IsRajchman (actionMeasure g (potential ρ)) → ExpectedTerm g ρ) ∧
    (ActionGap g (potential ρ) → limsupRatio g ρ ≤ ((expectedCoeff d : ℝ) : EReal) →
      IsRajchman (actionMeasure g (potential ρ))) ∧
    ((∃ Λ : ℝ, g = .periodic Λ) → ActionGap g (potential ρ)) ∧
    (ActionGap g (potential ρ) →
      (ExpectedTerm g ρ ↔ IsRajchman (actionMeasure g (potential ρ))) ∧
      (¬ ExpectedTerm g ρ → ((expectedCoeff d : ℝ) : EReal) < limsupRatio g ρ))

/-- `𝒵` contains a non-empty subset that is open in `Σ`. -/
def ContainsOpen {d : ℕ} (W : Pos d → ℝ) : Prop :=
  ∃ O : Set (Phase d), IsOpen O ∧ (O ∩ shell W).Nonempty ∧ O ∩ shell W ⊆ closedPts W

/-- **Corollary 9.3.**  Let the actions be bounded from below by a positive constant.
(a) If `σ{z ∈ 𝒵 : S(z) = a} > 0` for some `a`, the expected term is wrong.  If `𝒵` contains a non-empty
open subset of `Σ`, there is such an `a`.
(b) If `ρ` is real analytic, the expected term is right if and only if `σ(𝒵) = 0`.
(c) If `ρ` is real analytic and periodic, then `σ(𝒵) = 0`, and the expected term is right.

In (c) the condition on the actions is automatic, so it is not a hypothesis there.

Sanity check: `ρ_∞` is real analytic with `S = 2π` almost everywhere on `𝒵` and `σ(𝒵) > 0`; (a) and (b)
both say that the expected term is wrong for it. -/
def CriterionConsequences : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (ActionGap g (potential ρ) →
      ((∃ a : ℝ, 0 < liouville g (potential ρ)
          {z | z ∈ closedPts (potential ρ) ∧ action (potential ρ) z = a}) → ¬ ExpectedTerm g ρ) ∧
      (ContainsOpen (potential ρ) → ∃ a : ℝ, 0 < liouville g (potential ρ)
          {z | z ∈ closedPts (potential ρ) ∧ action (potential ρ) z = a}) ∧
      (RealAnalytic ρ →
        (ExpectedTerm g ρ ↔ liouville g (potential ρ) (closedPts (potential ρ)) = 0))) ∧
    (RealAnalytic ρ → (∃ Λ : ℝ, g = .periodic Λ) →
      liouville g (potential ρ) (closedPts (potential ρ)) = 0 ∧ ExpectedTerm g ρ)

/-- The space of all smooth, strictly positive, `Λℤ^d`-periodic functions on `ℝ^d`. -/
def PeriodicDensity (d : ℕ) (Λ : ℝ) : Type := {ρ : Pos d → ℝ // InClass (.periodic Λ) ρ}

/-- The `C^∞` topology: the coarsest topology for which every map `ρ ↦ D^k ρ`, `k ∈ ℕ`, is continuous
into the functions with the topology of uniform convergence on `ℝ^d` (`α →ᵤ β`).  For periodic
functions this is the topology of the seminorms `sup_x |∂^α ρ(x)|`. -/
noncomputable instance (d : ℕ) (Λ : ℝ) : TopologicalSpace (PeriodicDensity d Λ) :=
  ⨅ k : ℕ, TopologicalSpace.induced
    (fun ρ : PeriodicDensity d Λ => UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1)) inferInstance

/-- **Corollary 9.4.**  In the space of all smooth positive `Λℤ^d`-periodic functions with the `C^∞`
topology, the set of all `ρ` with `σ(𝒵) = 0`, for which the expected term is right, contains a dense
`G_δ` set.

Sanity check: the space is not empty (constants), so a dense set is not empty either.  The set
`{ρ : σ(points with a period ≤ M) < ε}` is open and contains all analytic densities by Corollary 9.3(c),
which are dense. -/
def GenericPeriodic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 0 < Λ → ∃ G : Set (PeriodicDensity d Λ), IsGδ G ∧ Dense G ∧
    ∀ ρ ∈ G, liouville (.periodic Λ) (potential ρ.1) (closedPts (potential ρ.1)) = 0 ∧
      ExpectedTerm (.periodic Λ) ρ.1

/-- **Theorem 10.1.**  For every `d ≥ 2` there is a radial, smooth, bounded density `ρ > 0` on `ℝ^d` with
`√ρ ∈ H¹(ℝ^d)` such that `σ(𝒵) > 0` and the expected term is right.

The statement says in addition that the actions of the closed orbits of this `ρ` are bounded from below
by a positive constant.  The paper does not print this in Theorem 10.1, but Theorem 1.4 needs it, and
the example of Section 10 has this property.

Sanity check: such a `ρ` cannot be real analytic, by Corollary 9.3 (b). -/
def ConverseFails : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ρ : Pos d → ℝ, Radial ρ ∧ InClass .whole ρ ∧ ActionGap .whole (potential ρ) ∧
    0 < liouville .whole (potential ρ) (closedPts (potential ρ)) ∧ ExpectedTerm .whole ρ

/-- **Theorem 1.4.**  Let `ρ` be in one of the two classes, with actions bounded from below by a positive
constant; this is automatic for periodic `ρ`.  Then the expected term is right if and only if `ν` is a
Rajchman measure.  For real analytic `ρ` this means `σ(𝒵) = 0`.  For smooth `ρ` it does not: for every
`d ≥ 2` there is a smooth `ρ`, with actions bounded from below, for which the expected term is right
although `σ(𝒵) > 0`.

Sanity check: it follows from `Criterion`, `CriterionConsequences` and `ConverseFails`. -/
def CriterionIntro : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
      ((∃ Λ : ℝ, g = .periodic Λ) → ActionGap g (potential ρ)) ∧
      (ActionGap g (potential ρ) →
        (ExpectedTerm g ρ ↔ IsRajchman (actionMeasure g (potential ρ))) ∧
        (RealAnalytic ρ → (IsRajchman (actionMeasure g (potential ρ)) ↔
          liouville g (potential ρ) (closedPts (potential ρ)) = 0)))) ∧
    ∃ ρ : Pos d → ℝ, InClass .whole ρ ∧ ActionGap .whole (potential ρ) ∧ ExpectedTerm .whole ρ ∧
      0 < liouville .whole (potential ρ) (closedPts (potential ρ))

/-! ## 13. Facts that show that the definitions have the intended meaning -/

/-- **The flow** (Section 4.1, "It is complete, because `W` is bounded").  For the potentials of the
paper every point of `ℝ^{2d}` lies on exactly one trajectory, which exists for all times; so `flow` is
the flow of the paper.  It is `C^∞` in `(t,z)`, preserves `H = |p|² - W`, and in the periodic case it
commutes with the lattice translations.

Sanity check: for `W = c` the flow is `(x + 2tp, p)`. -/
def FlowWellPosed : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    ContDiff ℝ ∞ (potential ρ) ∧
    (∀ z : Phase d, ∃! γ : ℝ → Phase d, IsTrajectory (potential ρ) γ ∧ γ 0 = z) ∧
    (∀ z : Phase d, IsTrajectory (potential ρ) (fun t => flow (potential ρ) t z) ∧
      flow (potential ρ) 0 z = z) ∧
    ContDiff ℝ ∞ (fun y : ℝ × Phase d => flow (potential ρ) y.1 y.2) ∧
    (∀ (t : ℝ) (z : Phase d), ‖(flow (potential ρ) t z).2‖ ^ 2 -
      potential ρ (flow (potential ρ) t z).1 = ‖z.2‖ ^ 2 - potential ρ z.1) ∧
    ∀ Λ : ℝ, g = .periodic Λ → ∀ (k : Fin d → ℤ) (t : ℝ) (z : Phase d),
      flow (potential ρ) t (z.1 + latticeVec Λ k, z.2) =
        ((flow (potential ρ) t z).1 + latticeVec Λ k, (flow (potential ρ) t z).2)

/-- **Measurability** (Section 4.1, "So `𝒵`, `τ`, `S`, `V̄` are Borel", and the text after (4.7)).  The
functions are set to `0` outside `𝒵`.  The sign exponent is measurable up to a null set.

Sanity check: without this the measure `ν` and the integrals over `𝒵` would be junk values. -/
def OrbitMeasurable : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    MeasurableSet (closedPts (potential ρ)) ∧
    (∀ z ∈ closedPts (potential ρ), 0 < period (potential ρ) z ∧
      flow (potential ρ) (period (potential ρ) z) z = z) ∧
    Measurable ((closedPts (potential ρ)).indicator (period (potential ρ))) ∧
    Measurable ((closedPts (potential ρ)).indicator (action (potential ρ))) ∧
    (∀ V : Pos d → ℝ, Measurable V →
      Measurable ((closedPts (potential ρ)).indicator (orbitMean (potential ρ) V))) ∧
    AEMeasurable (signExp (potential ρ))
      ((liouville g (potential ρ)).restrict (closedPts (potential ρ)))

/-- **The measure `σ`.**  It lives on `Σ` over the cell, its image under `(x,p) ↦ x` is
`(2π)^d n₀ dx`, and it is invariant under the flow: per cell this means for periodic functions.

Sanity check: the mass of `σ` over a set `A` is `½|S^{d-1}| ∫_A W^{d/2-1}`, and
`½|S^{d-1}| = (2π)^d (d/2) L₀`. -/
def LiouvilleMeasure : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (∀ᵐ z ∂liouville g (potential ρ), z ∈ shell (potential ρ) ∧ z.1 ∈ g.cell d) ∧
    Measure.map Prod.fst (liouville g (potential ρ)) = (volume.restrict (g.cell d)).withDensity
      (fun x => ENNReal.ofReal ((2 * Real.pi) ^ d * levelDensity (potential ρ) x)) ∧
    ∀ F : Phase d → ℝ≥0∞, Measurable F → (∀ p : Pos d, g.Invariant fun x => F (x, p)) →
      ∀ t : ℝ, ∫⁻ z, F (flow (potential ρ) t z) ∂liouville g (potential ρ) =
        ∫⁻ z, F z ∂liouville g (potential ρ)

/-- **`σ` is `δ(H) dx dp`**, as a limit of thin shells: for every continuous `F` with compact support
`∫ F dσ = lim_{ε → 0} (2ε)⁻¹ ∫_{|H| < ε} F dx dp`, with `σ` over all positions in `ℝ^d`.

Sanity check: for constant `W = c` and `F` depending on `x` only (on a bounded set) both sides are
`½ c^{d/2-1} |S^{d-1}| ∫ F dx`. -/
def LiouvilleIsDelta : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    ∀ F : Phase d → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun ε : ℝ => (2 * ε)⁻¹ *
          ∫ z in {z : Phase d | |‖z.2‖ ^ 2 - potential ρ z.1| < ε}, F z)
        (𝓝[>] 0) (𝓝 (∫ z, F z ∂liouvilleOn (potential ρ) univ))

/-- **Finite energies.**  For all densities of the paper `T`, `B`, `P` are finite.  In the whole space
this is part of `Kinetic.TwoSidedHeadline`; in the periodic case it follows from Lemma 6.2
(`PerCellBound`).

Sanity check: for `ρ` in the class, `Nρ` and `ρ_N` are in the class again (with the dilated cell). -/
def FiniteEnergies : Prop :=
  ∀ d : ℕ, 2 ≤ d → (∀ ρ : Pos d → ℝ, IsH1Density ρ → Finite3 .whole ρ) ∧
    ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ → Finite3 g ρ

/-- **Lemma 6.2.**  The two-sided bound per cell, with the constant of Theorem 3.1.

Sanity check: for a constant density both sides are `0` (`ConstantDensity`). -/
def PerCellBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ C : ℝ, TwoSidedWith d C → ∀ (Λ : ℝ) (ρ : Pos d → ℝ), 0 < Λ →
    Geom.Invariant ρ (.periodic Λ) → (∀ᵐ x, 0 ≤ ρ x) → MemH1Loc (fun x => √(ρ x)) →
      Finite3 (.periodic Λ) ρ ∧
        |excess (.periodic Λ) ρ| ≤ C * energyP (.periodic Λ) ρ

/-- **Constant densities** (first paragraph of Section 8): `P(ρ) = 0` and `T(ρ) = B(ρ)`.

Sanity check: `γ = 1(-Δ ≤ μ)` has constant density and the energy `B`, and the average of any periodic
`γ` over all translations is a function of `-i∇` with values in `[0,1]`. -/
def ConstantDensity : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ c : ℝ, 0 < Λ → 0 < c →
    Finite3 (.periodic Λ) (fun _ : Pos d => c) ∧ energyP (.periodic Λ) (fun _ : Pos d => c) = 0 ∧
      energyT (.periodic Λ) (fun _ : Pos d => c) = energyB (.periodic Λ) (fun _ : Pos d => c)

/-- **Scaling**, (2.2) and (4.1): for `N > 0`, with `h = N^{-1/d}`,
`T(ρ_N) = N T_h(ρ)`, `B(ρ_N) = N B(ρ)`, `P(ρ_N) = N^{1-2/d} P(ρ)`, and
`ℰ(ρ_N)/P(ρ_N) = ℰ(Nρ)/P(Nρ) = (T_h(ρ) - B(ρ))/(h² P(ρ))`.  It holds for every `ρ` with `√ρ ∈ H¹`
(whole space), and in the periodic case with the cell of side `N^{1/d}Λ` for `ρ_N`.

Sanity check: `N = 1`. -/
def ScalingRelations : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ),
    ((g = .whole ∧ IsH1Density ρ) ∨ InClass g ρ) → ∀ N : ℝ, 0 < N →
      energyT (slowGeom d g N) (slow ρ N) = N * semiT g (N ^ (-(1 / d) : ℝ)) ρ ∧
      energyB (slowGeom d g N) (slow ρ N) = N * energyB g ρ ∧
      energyP (slowGeom d g N) (slow ρ N) = N ^ (1 - 2 / d : ℝ) * energyP g ρ ∧
      ratio g ρ N = ratioMult g ρ N ∧
      ratio g ρ N = (semiT g (N ^ (-(1 / d) : ℝ)) ρ - energyB g ρ) /
        ((N ^ (-(1 / d) : ℝ)) ^ 2 * energyP g ρ)

/-! ## 14. The sign exponent and metaplectic operators

The paper defines `μ` by (4.5) and (4.6) with unitary operators on `L²(ℝ^d)`.  This section states that
definition and its equivalence with `signExp`.  No other statement uses it. -/

section Metaplectic

/-- `U(t)`, `t ∈ ℝ`, are unitary operators on `L²(ℝ^d; ℂ)`, strongly continuous in `t`, with
`U(0) = 1` and `i ∂_t U(t) = 𝒜(t) U(t)`, where the symmetric operators `𝒜(t)` are given on Schwartz
functions.  The equation is meant in the weak sense:
`d/dt ⟨φ, U(t)u⟩ = -i ⟨𝒜(t)φ, U(t)u⟩` for all Schwartz functions `φ` and all `u ∈ L²`.

For the two families below there is exactly one such `U`: the equation can be solved in the Schwartz
space, and the scalar product of two solutions is constant. -/
structure IsPropagator {d : ℕ} (A : ℝ → SchwartzMap (Pos d) ℂ → Pos d → ℂ)
    (U : ℝ → (Lp ℂ 2 (volume : Measure (Pos d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Pos d)))) :
    Prop where
  /-- `U(0) = 1`. -/
  zero : ∀ u, U 0 u = u
  /-- Strong continuity. -/
  continuous : ∀ u, Continuous fun t => U t u
  /-- The Schrödinger equation. -/
  schrodinger : ∀ (φ : SchwartzMap (Pos d) ℂ) (u : Lp ℂ 2 (volume : Measure (Pos d))) (t : ℝ),
    HasDerivAt (fun s => ∫ y, (starRingEnd ℂ) (φ y) * (U s u : Pos d → ℂ) y)
      (-Complex.I * ∫ y, (starRingEnd ℂ) (A t φ y) * (U t u : Pos d → ℂ) y) t

/-- The generator of (4.5): `φ ↦ -Δφ - ½ (y·W''(q_t)y) φ`, where `q_t` is the position of `Φ^t(z)`. -/
noncomputable def linearisedGenerator {d : ℕ} (W : Pos d → ℝ) (z : Phase d) (t : ℝ)
    (φ : SchwartzMap (Pos d) ℂ) : Pos d → ℂ := fun y =>
  -(∑ j : Fin d, iteratedFDeriv ℝ 2 (φ : Pos d → ℂ) y
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]) -
    ((iteratedFDeriv ℝ 2 W (flow W t z).1 ![y, y] / 2 : ℝ) : ℂ) * φ y

/-- The quantisation of the linear form `a(y,η) = a₁·y + a₂·η`: `φ ↦ (a₁·y) φ - i a₂·∇φ`. -/
noncomputable def quantLinear {d : ℕ} (a : Phase d) (φ : Pos d → ℂ) : Pos d → ℂ := fun y =>
  ((inner ℝ a.1 y : ℝ) : ℂ) * φ y - Complex.I * fderiv ℝ φ y a.2

/-- The Weyl quantisation `Q̂` of `Q = ℓm + (c/2)ℓ²`.  Since `{ℓ,m} = 0` the operators of `ℓ` and `m`
commute, and `Q̂ = ℓ̂ m̂ + (c/2) ℓ̂²`. -/
noncomputable def quantQuad {d : ℕ} (l m : Phase d) (c : ℝ) (φ : Pos d → ℂ) : Pos d → ℂ := fun y =>
  quantLinear l (quantLinear m φ) y + (c / 2 : ℂ) * quantLinear l (quantLinear l φ) y

/-- **(4.6)**: `K₀(τ) = (-1)^{μ(z)} e^{-iQ̂}` for `σ`-almost every `z ∈ 𝒵`, where `K₀(t)` is any
propagator of (4.5) and `E(s) = e^{-isQ̂}` any propagator of `Q̂`.  So `signExp` is the sign exponent of
the paper.

The statement is about all propagators in the sense of `IsPropagator`.  That such propagators exist is
a standard fact about quadratic Hamiltonians; it is not stated here, and no other statement uses it.

Sanity check: both sides, applied to `e^{-|y|²/2}`, are Gaussians; their values at `y = 0` are the
inverse end values of the two square roots in the definition of `signExp`. -/
def SignExponentMetaplectic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    ∀ᵐ z ∂liouville g (potential ρ), z ∈ closedPts (potential ρ) →
      ∀ (m : Phase d) (c : ℝ), IsReturnForm (potential ρ) z m c →
        ∀ K E, IsPropagator (linearisedGenerator (potential ρ) z) K →
          IsPropagator (fun _ φ => quantQuad (dH (potential ρ) z) m c φ) E →
            ∀ u, K (period (potential ρ) z) u = ((-1 : ℂ) ^ signExp (potential ρ) z) • E 1 u

end Metaplectic

/-! ## 15. The two lists -/

/-- All results of the paper that this file states.  The sign exponent belongs to them, because the
paper defines it by (4.6) and this file in elementary terms: `Expansion`, `ExpansionInN` and
`OnePhase` are the theorems of the paper only together with `SignExponentMetaplectic`. -/
def Targets : Prop :=
  ExpectedTermFails ∧ ElementaryCounterexample ∧ Locality ∧ CutDensityDecay ∧ CutDensityTails ∧
  GaussianCounterexample ∧ LoopsAreClosedOrbits ∧ ReturnMap ∧ SignExponentWellDefined ∧
  SignExponentMetaplectic ∧ ClosedOrbitWeight ∧ FunctionalJ ∧
  Expansion ∧ ExpansionInN ∧ LocalityPeriodic ∧ LimitPointsBounds ∧ OnePhase ∧ GaussianAndPower ∧
  FishEyeLimitPoints ∧ FishEyeFamilies ∧ Criterion ∧ CriterionConsequences ∧ GenericPeriodic ∧
  ConverseFails ∧ CriterionIntro

/-- The facts that give the definitions their meaning.  Without them a reader has to trust that no
default value occurs.  The project is complete when `Targets ∧ Auxiliary` is proved. -/
def Auxiliary : Prop :=
  FlowWellPosed ∧ OrbitMeasurable ∧ LiouvilleMeasure ∧ LiouvilleIsDelta ∧ FiniteEnergies ∧
  PerCellBound ∧ ConstantDensity ∧ ScalingRelations ∧ FunctionalWellDefined

end NextOrder
