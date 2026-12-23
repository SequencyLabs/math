module

public import Mathlib

/-!
# The main theorems, stated with Mathlib only

This file can be read without the rest of the project.  It imports Mathlib and nothing else.  It
contains definitions in the language of textbooks and, in Section 6, the main theorems as closed
propositions `def Name : Prop`.  Nothing is proved here.  The proofs are in
`NextOrder/Plain/Theorems.lean`: the theorem `NextOrder.Plain.name` proves `NextOrder.Plain.Name`.

| Paper | Statement | Proof |
|---|---|---|
| Theorem 1.1 | `ExpectedTermFails` | `expectedTermFails` |
| Theorem 1.3, and the numbers for `d = 2, 3` | `FishEyeLimitPoints` | `fishEyeLimitPoints` |
| Theorem 6.1 | `Expansion` | `expansion` |
| Theorem 9.1 | `Criterion` | `criterion` |
| Corollary 9.4 | `GenericPeriodic` | `genericPeriodic` |
| Theorem 10.1 | `ConverseFails` | `converseFails` |
| (no integral diverges, no infimum is over `∅`) | `WellDefined` | `wellDefined` |

## The question

For a density `ρ ≥ 0` on `ℝ^d` let `T(ρ)` be the smallest kinetic energy of a system of fermions
(without spin, kinetic operator `-Δ`) with the density `ρ`.  Let `B(ρ) = c_TF ∫ ρ^{1+2/d}` and
`P(ρ) = ∫ |∇√ρ|² = ∫ |∇ρ|²/(4ρ)`.  For the slowly varying densities `ρ_N(x) = ρ(N^{-1/d} x)` with
`N → ∞` the expected expansion is `T(ρ_N) = B(ρ_N) + β_d P(ρ_N) + o(P(ρ_N))`, `β_d = (d-2)/(3d)`.
The theorems say when it is true, and what is true instead.

There are two cases: densities on the whole space, and periodic densities, where all energies are
those of one cell of the lattice.  A definition with an argument `A` is used for both cases, with
`A = ℝ^d` (`univ`) or `A = [0,Λ)^d` (`cell d Λ`).

## Conventions of Lean

* A Bochner integral `∫` that does not converge has the value `0`, the infimum `sInf ∅` is `0`,
  `a / 0 = 0`, and `fderiv`, `gradient` are `0` where a function is not differentiable.
  `WellDefined` says that no such value occurs in the theorems.  (One exception is harmless: for a
  constant periodic density `P = 0`, and the quotient in Theorem 9.1 is not defined; but then the
  expected term is right, and nothing is claimed about the quotient.)
* `ContDiff ℝ ∞` means `C^∞`.  `x ^ (s : ℝ)` is the usual power for `x > 0`.
* `N` runs through all real numbers.  For integer particle numbers see
  `NextOrder/IntegerParticles.lean`.
* `∀ᵐ y ∂μ, p y` means that `p y` is true for `μ`-almost every `y`.

## Theorem 1.2

The paper states Theorem 6.1 also for `ρ_N`.  By a dilation `T(ρ_N) = N h^{d+2} T(h^{-d} ρ)`,
`B(ρ_N) = N B(ρ)` and `P(ρ_N) = N^{1-2/d} P(ρ)` with `h = N^{-1/d}` (`NextOrder.scalingRelations`), so
`Expansion` is this theorem; its form with `ρ_N` is `NextOrder.expansionInN`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology Real

namespace NextOrder.Plain

variable {d : ℕ}

/-! ## 1. The energies -/

/-- The Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `D = ∇ψ` in the sense of distributions, with `D ∈ L²(ℝ^d)^d`:
`∫ (∂_k φ) ψ = - ∫ φ D_k` for every `φ ∈ C_c^∞(ℝ^d)`. -/
def IsWeakGradient (ψ : E d → ℂ) (D : Fin d → E d → ℂ) : Prop :=
  ∀ k, MemLp (D k) 2 ∧ ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single k 1) : ℝ) : ℂ) * ψ x = -∫ x, (φ x : ℂ) * D k x

/-- `t` is the kinetic energy of a state with the density `ρ`.  The state is given by its one-body
density matrix `γ = ∑_i n_i |ψ_i⟩⟨ψ_i|`, with occupation numbers `0 ≤ n_i ≤ 1` and natural orbitals
`ψ_i`, orthonormal in `L²(ℝ^d)`; its density is `∑_i n_i |ψ_i|²`, and `t = ∑_i n_i ∫ |∇ψ_i|²`. -/
def IsEnergy (ρ : E d → ℝ) (t : ℝ) : Prop :=
  ∃ (n : ℕ → ℝ) (ψ : ℕ → E d → ℂ) (D : ℕ → Fin d → E d → ℂ),
    (∀ i, 0 ≤ n i ∧ n i ≤ 1) ∧ (∀ i, MemLp (ψ i) 2) ∧
    (∀ i j, ∫ x, (starRingEnd ℂ) (ψ i x) * ψ j x = if i = j then 1 else 0) ∧
    (∀ i, 0 < n i → IsWeakGradient (ψ i) (D i)) ∧
    (∀ᵐ x, HasSum (fun i => n i * ‖ψ i x‖ ^ 2) (ρ x)) ∧
    HasSum (fun i => n i * ∑ k, ∫ x, ‖D i k x‖ ^ 2) t

/-- `T(ρ)`, the lowest kinetic energy at the density `ρ` on `ℝ^d`. -/
def T (ρ : E d → ℝ) : ℝ := sInf {t | IsEnergy ρ t}

/-- The vector `Λk` of the lattice `Λℤ^d`, `k ∈ ℤ^d`. -/
def latticeVector (Λ : ℝ) (k : Fin d → ℤ) : E d := WithLp.toLp 2 fun i => Λ * k i

/-- The cell `[0,Λ)^d`. -/
def cell (d : ℕ) (Λ : ℝ) : Set (E d) := {x | ∀ i, 0 ≤ x i ∧ x i < Λ}

/-- `f` is `Λℤ^d`-periodic. -/
def IsPeriodic (Λ : ℝ) (f : E d → ℝ) : Prop := ∀ k x, f (x + latticeVector Λ k) = f x

/-- `t` is the kinetic energy per cell of a `Λℤ^d`-periodic state with the density `ρ`.  Its density
matrix is `γ = ∑_{k ∈ ℤ^d} ∑_n |g_n(· - Λk)⟩⟨g_n(· - Λk)|`.  The four conditions are:
`g_n ∈ H¹(ℝ^d)`; `γ ≤ 1`, which is Bessel's inequality `∑ |⟨g_n(· - Λk), f⟩|² ≤ ‖f‖²`; the density
of `γ` is `ρ`; and `t = ∑_n ∫_{ℝ^d} |∇g_n|²`, which is the integral over one cell of the energy
density `∑_{k,n} |∇g_n(x - Λk)|²` of `γ`.

This is no restriction: the infimum is the same as over all operators `0 ≤ γ ≤ 1` on `L²(ℝ^d)` that
commute with the translations, with the energy `∑_n ∫_cell |∇(γ^{1/2} u_n)|²`
(`NextOrder.kineticE_periodic`). -/
def IsEnergyPerCell (Λ : ℝ) (ρ : E d → ℝ) (t : ℝ) : Prop :=
  ∃ (g : ℕ → E d → ℂ) (D : ℕ → Fin d → E d → ℂ),
    (∀ n, MemLp (g n) 2 ∧ IsWeakGradient (g n) (D n)) ∧
    (∀ f : E d → ℂ, MemLp f 2 → ∀ s : Finset ((Fin d → ℤ) × ℕ),
      ∑ p ∈ s, ‖∫ x, (starRingEnd ℂ) (g p.2 (x - latticeVector Λ p.1)) * f x‖ ^ 2 ≤
        ∫ x, ‖f x‖ ^ 2) ∧
    (∀ᵐ x, HasSum (fun p : (Fin d → ℤ) × ℕ => ‖g p.2 (x - latticeVector Λ p.1)‖ ^ 2) (ρ x)) ∧
    HasSum (fun n => ∑ k, ∫ x, ‖D n k x‖ ^ 2) t

/-- `T(ρ)` per cell of the lattice `Λℤ^d`, for periodic `ρ`. -/
def Tcell (Λ : ℝ) (ρ : E d → ℝ) : ℝ := sInf {t | IsEnergyPerCell Λ ρ t}

/-- The Thomas-Fermi constant `c_TF = d/(d+2) · (2π)² / |B₁|^{2/d}`, `|B₁|` the volume of the unit
ball of `ℝ^d`. -/
def cTF (d : ℕ) : ℝ :=
  d / (d + 2) * ((2 * π) ^ 2 / volume.real (Metric.ball (0 : E d) 1) ^ (2 / d : ℝ))

/-- The Thomas-Fermi energy `B(ρ) = c_TF ∫_A ρ^{1+2/d}`. -/
def B (A : Set (E d)) (ρ : E d → ℝ) : ℝ := cTF d * ∫ x in A, ρ x ^ (1 + 2 / d : ℝ)

/-- The gradient term (von Weizsäcker's energy) `P(ρ) = ∫_A |∇√ρ|² = ∫_A |∇ρ|² / (4ρ)`, for a smooth
density `ρ > 0`. -/
def P (A : Set (E d)) (ρ : E d → ℝ) : ℝ := ∫ x in A, ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x)

/-! ## 2. The expected term -/

/-- The densities of the paper on the whole space: `ρ` is `C^∞`, strictly positive and bounded, and
`√ρ ∈ H¹(ℝ^d)`, that is `∫ ρ < ∞` and `∫ |∇ρ|²/(4ρ) < ∞`. -/
def Regular (ρ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ (∃ M, ∀ x, ρ x ≤ M) ∧ Integrable ρ ∧
    Integrable fun x => ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x)

/-- The periodic densities of the paper: `ρ` is `C^∞`, strictly positive and `Λℤ^d`-periodic. -/
def RegularPeriodic (Λ : ℝ) (ρ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ IsPeriodic Λ ρ

/-- `ρ_N(x) = ρ(N^{-1/d} x)`.  If `ρ` is `Λℤ^d`-periodic, then `ρ_N` is periodic, and its cell has
the side `N^{1/d} Λ`. -/
def slowed (ρ : E d → ℝ) (N : ℝ) : E d → ℝ := fun x => ρ (N ^ (-(1 / d) : ℝ) • x)

/-- The expected coefficient `β_d = (d-2)/(3d)`. -/
def β (d : ℕ) : ℝ := (d - 2) / (3 * d)

/-- **The expected term is right for `ρ`**:
`T(ρ_N) = B(ρ_N) + β_d P(ρ_N) + o(P(ρ_N))` as `N → ∞`. -/
def Expected (ρ : E d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
    |T (slowed ρ N) - B univ (slowed ρ N) - β d * P univ (slowed ρ N)| ≤ ε * P univ (slowed ρ N)

/-- The same for a `Λℤ^d`-periodic density.  The energies are those of a cell of `ρ_N`; its side is
`Λ_N = N^{1/d} Λ`. -/
def ExpectedPeriodic (Λ : ℝ) (ρ : E d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
    let Λ_N := N ^ (1 / d : ℝ) * Λ
    |Tcell Λ_N (slowed ρ N) - B (cell d Λ_N) (slowed ρ N) - β d * P (cell d Λ_N) (slowed ρ N)| ≤
      ε * P (cell d Λ_N) (slowed ρ N)

/-- The quotient `(T(ρ_N) - B(ρ_N)) / P(ρ_N)`, which should tend to `β_d`. -/
def quotient (ρ : E d → ℝ) (N : ℝ) : ℝ :=
  (T (slowed ρ N) - B univ (slowed ρ N)) / P univ (slowed ρ N)

/-- The same quotient for a `Λℤ^d`-periodic density, with the energies of a cell of `ρ_N`.  (`P = 0`
only for constant densities; for them the expected term is right.) -/
def quotientPeriodic (Λ : ℝ) (ρ : E d → ℝ) (N : ℝ) : ℝ :=
  let Λ_N := N ^ (1 / d : ℝ) * Λ
  (Tcell Λ_N (slowed ρ N) - B (cell d Λ_N) (slowed ρ N)) / P (cell d Λ_N) (slowed ρ N)

/-- The limit points of `q(N)` as `N → ∞`: the limits of `q(u_n)` for sequences `u_n → ∞`.  Only real
limit points are considered.  For the quotients of this file nothing is lost, because they are
bounded: `|T - B| ≤ C_d P` (`NextOrder.exists_twoSidedWith`). -/
def limitPoints (q : ℝ → ℝ) : Set ℝ :=
  {L | ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (fun n => q (u n)) atTop (𝓝 L)}

/-- `limsup_{N → ∞} q(N) > b`: for some `c > b` there are arbitrarily large `N` with `q(N) > c`. -/
def LimsupExceeds (q : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ c : ℝ, b < c ∧ ∀ N₀ : ℝ, ∃ N : ℝ, N₀ ≤ N ∧ c < q N

/-! ## 3. The closed orbits -/

/-- `L₀ = |B₁| / (2π)^d`. -/
def L₀ (d : ℕ) : ℝ := volume.real (Metric.ball (0 : E d) 1) / (2 * π) ^ d

/-- The potential `W = (ρ/L₀)^{2/d}`.  The Hamiltonian is `H(x,p) = |p|² - W(x)`, and
`{p : H(x,p) < 0}` has the volume `(2π)^d ρ(x)`. -/
def potential (ρ : E d → ℝ) : E d → ℝ := fun x => (ρ x / L₀ d) ^ (2 / d : ℝ)

/-- `Φ` is the flow of Hamilton's equations `x' = 2p`, `p' = ∇W(x)`: `t ↦ Φ t z` is the trajectory
with `Φ 0 z = z`, for `z = (x,p)`. -/
def IsFlow (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d) : Prop :=
  ∀ z, Φ 0 z = z ∧ ∀ t, HasDerivAt (fun s => (Φ s z).1) ((2 : ℝ) • (Φ t z).2) t ∧
    HasDerivAt (fun s => (Φ s z).2) (gradient W (Φ t z).1) t

/-- The least period `τ(z)` of the orbit of `z`. -/
def period (Φ : ℝ → E d × E d → E d × E d) (z : E d × E d) : ℝ := sInf {t | 0 < t ∧ Φ t z = z}

/-- The action `S(z) = ∮ p · dx = ∫_0^τ 2 W dt` of the closed orbit of `z`.  (On the energy surface
`p · x' = 2|p|² = 2W`.) -/
def action (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d) (z : E d × E d) : ℝ :=
  ∫ t in (0 : ℝ)..period Φ z, 2 * W (Φ t z).1

/-- The mean `V̄(z) = τ⁻¹ ∫_0^τ V dt` of a function `V` of the position over the closed orbit of
`z`. -/
def mean (Φ : ℝ → E d × E d → E d × E d) (V : E d → ℝ) (z : E d × E d) : ℝ :=
  (period Φ z)⁻¹ * ∫ t in (0 : ℝ)..period Φ z, V (Φ t z).1

/-- The energy surface `|p|² = W(x)` has the coordinates `y = (x,ζ)`, the position and the direction
`ζ ∈ S^{d-1}` of the momentum.  This is the point `(x, √W(x) ζ)`. -/
def point (W : E d → ℝ) (y : E d × Metric.sphere (0 : E d) 1) : E d × E d :=
  (y.1, √(W y.1) • (y.2 : E d))

/-- The Liouville measure on the energy surface, in the coordinates `(x,ζ)`, for positions `x ∈ A`:
`dσ = δ(|p|² - W(x)) dx dp = ½ W(x)^{d/2-1} dx dζ`.  `dζ` is the surface measure of the unit
sphere. -/
def σ (A : Set (E d)) (W : E d → ℝ) : Measure (E d × Metric.sphere (0 : E d) 1) :=
  ((volume.restrict A).prod (volume : Measure (E d)).toSphere).withDensity
    fun y => ENNReal.ofReal (W y.1 ^ (d / 2 - 1 : ℝ) / 2)

/-- `𝒵`, the points `(x,ζ)` of the energy surface whose orbit is closed: `Φ^t(z) = z` for some
`t > 0`.  For periodic `W` closed means closed in `ℝ^d × ℝ^d`, not only modulo the lattice. -/
def closedPoints (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d) :
    Set (E d × Metric.sphere (0 : E d) 1) := {y | ∃ t, 0 < t ∧ Φ t (point W y) = point W y}

/-- `ω² = (2π/τ)²` at the point `y = (x,ζ)` of a closed orbit. -/
def ωsq (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d) (y : E d × Metric.sphere (0 : E d) 1) : ℝ :=
  (2 * π / period Φ (point W y)) ^ 2

/-- `𝒜 = (2π)^{-d} ∫_𝒵 ω² dσ`. -/
def orbitWeight (A : Set (E d)) (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d) : ℝ :=
  ((2 * π) ^ d)⁻¹ * ∫ y in closedPoints W Φ, ωsq W Φ y ∂σ A W

/-- `∫ e^{iξa} dν(a) = (2π)^{-d} ∫_𝒵 ω² e^{iξS} dσ`.  Here `ν` is the distribution of the actions
`S` of the closed orbits, with the weight `(2π)^{-d} ω²`. -/
def actionTransform (A : Set (E d)) (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d) (ξ : ℝ) : ℂ :=
  ((2 * π) ^ d)⁻¹ * ∫ y in closedPoints W Φ,
    (ωsq W Φ y : ℂ) * Complex.exp (Complex.I * ξ * action W Φ (point W y)) ∂σ A W

/-- The actions of almost all closed orbits are bounded from below by a positive constant. -/
def ActionsBoundedBelow (A : Set (E d)) (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d) : Prop :=
  ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ᵐ y ∂σ A W, y ∈ closedPoints W Φ → S₀ ≤ action W Φ (point W y)

/-! ## 4. The sign exponent -/

/-- `det(A + iB)` for a linear map `M(y,η) = (Ay + Bη, Cy + Dη)` of `ℝ^d × ℝ^d`.  It is not `0`
if `M` is symplectic. -/
def gaussDet (M : E d × E d →L[ℝ] E d × E d) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin d => ((M (EuclideanSpace.single j 1, 0)).1 i : ℂ) +
    Complex.I * ((M (0, EuclideanSpace.single j 1)).1 i : ℂ))

/-- The number `μ ∈ {0,1}` is the **sign exponent** (a Maslov index modulo 2) of the closed orbit of
`z`.  Let `M = DΦ^τ(z)` be the linearised return map.  There are two paths from `1` to `M`:
`t ↦ DΦ^t(z)` for `0 ≤ t ≤ τ`, and the straight path `s ↦ 1 + s(M - 1)` for `0 ≤ s ≤ 1`.  Take the
continuous square roots `r₁`, `r₂` of `det(A + iB)` along the two paths which start with the
value `1`.  Then `r₁(τ) = (-1)^μ r₂(1)`. -/
def IsSign (Φ : ℝ → E d × E d → E d × E d) (z : E d × E d) (μ : ℕ) : Prop :=
  μ ≤ 1 ∧ ∃ r₁ r₂ : ℝ → ℂ,
    ContinuousOn r₁ (Icc 0 (period Φ z)) ∧ ContinuousOn r₂ (Icc 0 1) ∧ r₁ 0 = 1 ∧ r₂ 0 = 1 ∧
    (∀ t ∈ Icc 0 (period Φ z), r₁ t ^ 2 = gaussDet (fderiv ℝ (Φ t) z)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, r₂ s ^ 2 = gaussDet (1 + s • (fderiv ℝ (Φ (period Φ z)) z - 1))) ∧
    r₁ (period Φ z) = (-1) ^ μ * r₂ 1

/-- The function `μ` is the sign exponent of almost every closed orbit. -/
def IsSignExponent (A : Set (E d)) (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d)
    (μ : E d × Metric.sphere (0 : E d) 1 → ℕ) : Prop :=
  ∀ᵐ y ∂σ A W, y ∈ closedPoints W Φ → IsSign Φ (point W y) (μ y)

/-! ## 5. The variational problem for the next term -/

/-- `n₀ = (d/2) L₀ W^{d/2-1}`, the density of states at the Fermi energy. -/
def n₀ (W : E d → ℝ) (x : E d) : ℝ := d / 2 * L₀ d * W x ^ (d / 2 - 1 : ℝ)

/-- The space `L²(A, n₀ dx)` of real functions `V`. -/
def trial (A : Set (E d)) (W : E d → ℝ) : Set (E d → ℝ) :=
  {V | MemLp V 2 ((volume.restrict A).withDensity fun x => ENNReal.ofReal (n₀ W x))}

/-- The Bernoulli function `𝖡₂(x) = x² - x + 1/6` on `[0,1)`, continued with the period `1`. -/
def B₂ (x : ℝ) : ℝ := Int.fract x ^ 2 - Int.fract x + 1 / 6

/-- `ω² 𝖡₂(α_h - V̄/ω)` with the phase `α_h = -S/(2πh) + μ/2`, at the point `y = (x,ζ)` of a closed
orbit. -/
def orbitTerm (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d)
    (μ : E d × Metric.sphere (0 : E d) 1 → ℕ) (h : ℝ) (V : E d → ℝ)
    (y : E d × Metric.sphere (0 : E d) 1) : ℝ :=
  ωsq W Φ y * B₂ (-action W Φ (point W y) / (2 * π * h) + μ y / 2 -
    mean Φ V (point W y) / (2 * π / period Φ (point W y)))

/-- The functional
`J_h(V) = ½ { -∫_A n₀ V² dx + (2π)^{-d} ∫_𝒵 ω² 𝖡₂(α_h - V̄/ω) dσ }`. -/
def J (A : Set (E d)) (W : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d)
    (μ : E d × Metric.sphere (0 : E d) 1 → ℕ) (h : ℝ) (V : E d → ℝ) : ℝ :=
  1 / 2 * (-(∫ x in A, n₀ W x * V x ^ 2) +
    ((2 * π) ^ d)⁻¹ * ∫ y in closedPoints W Φ, orbitTerm W Φ μ h V y ∂σ A W)

/-- The conclusion of Theorem 6.1, for the kinetic energy `energy` (`T` or `Tcell Λ`) and a set `K`
of trial functions:

(1) for every `h > 0` the functional `J_h` has a maximum `m_h` on `K`, and `-𝒜/24 ≤ m_h ≤ 𝒜/12`;
(2) `h^{d+2} T(h^{-d}ρ) = B(ρ) + h² { β_d P(ρ) + m_h } + o(h²)` as `h → 0`. -/
def HasExpansion (energy : (E d → ℝ) → ℝ) (A : Set (E d)) (K : Set (E d → ℝ)) (ρ : E d → ℝ)
    (Φ : ℝ → E d × E d → E d × E d) (μ : E d × Metric.sphere (0 : E d) 1 → ℕ) : Prop :=
  (∀ h : ℝ, 0 < h → ∃ V₀ ∈ K, IsMaxOn (J A (potential ρ) Φ μ h) K V₀ ∧
    -orbitWeight A (potential ρ) Φ / 24 ≤ J A (potential ρ) Φ μ h V₀ ∧
    J A (potential ρ) Φ μ h V₀ ≤ orbitWeight A (potential ρ) Φ / 12) ∧
  ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
    ∀ V₀ ∈ K, IsMaxOn (J A (potential ρ) Φ μ h) K V₀ →
      |h ^ (d + 2) * energy (fun x => (h ^ d)⁻¹ * ρ x) -
        (B A ρ + h ^ 2 * (β d * P A ρ + J A (potential ρ) Φ μ h V₀))| ≤ ε * h ^ 2

/-- `|D^jρ'(x) - D^jρ(x)| < ε` for all `x` and all `j ≤ k`.  For periodic functions these conditions
define the neighbourhoods of `ρ` in the `C^∞` topology. -/
def IsClose (k : ℕ) (ε : ℝ) (ρ ρ' : E d → ℝ) : Prop :=
  ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j ρ' x - iteratedFDeriv ℝ j ρ x‖ < ε

/-! ## 6. The theorems -/

/-- The density `(1 + |x|²)^{-d}` on `ℝ^d` (up to a factor the density of Maxwell's fish-eye). -/
def fishEye (d : ℕ) : E d → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (-d : ℝ)

/-- **Theorem 1.1.**  Let `d ≥ 2`.  The expected term is wrong for `ρ = (1+|x|²)^{-d}`, and it is
wrong for some smooth density `ρ > 0` with Gaussian decay: `ρ` lies between two Gaussians, and
`|D^kρ(x)| ≤ C_k (1+|x|)^k ρ(x)` for every `k`.  In both cases
`limsup_N (T(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`. -/
def ExpectedTermFails : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (Regular (fishEye d) ∧ ¬ Expected (fishEye d) ∧
      LimsupExceeds (quotient (fishEye d)) (β d)) ∧
    ∃ ρ : E d → ℝ, Regular ρ ∧
      (∃ c₁ c₂ a b : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < a ∧ 0 < b ∧
        ∀ x, c₁ * Real.exp (-a * ‖x‖ ^ 2) ≤ ρ x ∧ ρ x ≤ c₂ * Real.exp (-b * ‖x‖ ^ 2)) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k ρ x‖ ≤ C * (1 + ‖x‖) ^ k * ρ x) ∧
      ¬ Expected ρ ∧ LimsupExceeds (quotient ρ) (β d)

/-- **Theorem 1.3.**  For `ρ = (1+|x|²)^{-d}` the limit points of `(T(ρ_N) - B(ρ_N))/P(ρ_N)` are the
interval `[β_d - q_d/2, β_d + q_d]` with `q_d = 2(d²-1)/(3d²(d+2))`.  It is `[7/135, 31/135]` for
`d = 3`, where `β_3 = 15/135`, and `[-1/16, 1/8]` for `d = 2`, where `β_2 = 0`. -/
def FishEyeLimitPoints : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ q : ℝ, q = 2 * ((d : ℝ) ^ 2 - 1) / (3 * d ^ 2 * (d + 2)) →
    limitPoints (quotient (fishEye d)) = Icc (β d - q / 2) (β d + q)) ∧
  limitPoints (quotient (fishEye 3)) = Icc (7 / 135) (31 / 135) ∧
  limitPoints (quotient (fishEye 2)) = Icc (-1 / 16) (1 / 8)

/-- **Theorem 6.1.**  Let `d ≥ 2`, let `ρ` be a density of the paper, `W` its potential, `Φ` the
flow and `μ` the sign exponent.  Then
`h^{d+2} T(h^{-d}ρ) = B(ρ) + h² { β_d P(ρ) + m_h } + o(h²)`,
where `m_h` is the maximum of `J_h` over `L²(n₀ dx)`.  In the periodic case all quantities belong to
one cell, and the trial functions are periodic. -/
def Expansion : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ ρ : E d → ℝ, Regular ρ → ∀ Φ, IsFlow (potential ρ) Φ →
      ∀ μ, IsSignExponent univ (potential ρ) Φ μ →
        HasExpansion T univ (trial univ (potential ρ)) ρ Φ μ) ∧
    ∀ Λ : ℝ, 0 < Λ → ∀ ρ : E d → ℝ, RegularPeriodic Λ ρ → ∀ Φ, IsFlow (potential ρ) Φ →
      ∀ μ, IsSignExponent (cell d Λ) (potential ρ) Φ μ →
        HasExpansion (Tcell Λ) (cell d Λ)
          (trial (cell d Λ) (potential ρ) ∩ {V | IsPeriodic Λ V}) ρ Φ μ

/-- **Theorem 9.1.**  Let `d ≥ 2`, and let `ν` be the distribution of the actions of the closed
orbits with the weight `(2π)^{-d} ω²`.

Whole space: if `∫ e^{iξa} dν(a) → 0` as `ξ → ∞`, then the expected term is right.  If the actions
are bounded from below by a positive constant, the converse is true, and if the expected term is
wrong, then `limsup_N (T(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`.  (So `limsup ≤ β_d` implies that
`∫ e^{iξa} dν(a) → 0`.)

Periodic densities: the actions are always bounded from below, so all this holds without a
condition. -/
def Criterion : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ ρ : E d → ℝ, Regular ρ → ∀ Φ, IsFlow (potential ρ) Φ →
      (Tendsto (actionTransform univ (potential ρ) Φ) atTop (𝓝 0) → Expected ρ) ∧
      (ActionsBoundedBelow univ (potential ρ) Φ →
        (Expected ρ ↔ Tendsto (actionTransform univ (potential ρ) Φ) atTop (𝓝 0)) ∧
        (¬ Expected ρ → LimsupExceeds (quotient ρ) (β d)))) ∧
    ∀ Λ : ℝ, 0 < Λ → ∀ ρ : E d → ℝ, RegularPeriodic Λ ρ → ∀ Φ, IsFlow (potential ρ) Φ →
      ActionsBoundedBelow (cell d Λ) (potential ρ) Φ ∧
      (ExpectedPeriodic Λ ρ ↔
        Tendsto (actionTransform (cell d Λ) (potential ρ) Φ) atTop (𝓝 0)) ∧
      (¬ ExpectedPeriodic Λ ρ → LimsupExceeds (quotientPeriodic Λ ρ) (β d))

/-- **Corollary 9.4.**  In the space of all smooth positive `Λℤ^d`-periodic functions with the `C^∞`
topology there are open sets `U_0, U_1, …` whose intersection is dense, such that for every `ρ` in
the intersection the closed orbits have measure `0` and the expected term is right.  The conditions
say: (1) every `U_n` is open; (2) the intersection is dense; (3) the property of its elements. -/
def GenericPeriodic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 0 < Λ → ∃ U : ℕ → Set (E d → ℝ),
    (∀ n, ∀ ρ ∈ U n, RegularPeriodic Λ ρ ∧ ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ ρ', RegularPeriodic Λ ρ' → IsClose k ε ρ ρ' → ρ' ∈ U n) ∧
    (∀ ρ, RegularPeriodic Λ ρ → ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ ρ', (∀ n, ρ' ∈ U n) ∧ IsClose k ε ρ ρ') ∧
    ∀ ρ, (∀ n, ρ ∈ U n) → ExpectedPeriodic Λ ρ ∧
      ∀ Φ, IsFlow (potential ρ) Φ → σ (cell d Λ) (potential ρ) (closedPoints (potential ρ) Φ) = 0

/-- **Theorem 10.1.**  For every `d ≥ 2` there is a radial density `ρ > 0` on `ℝ^d`, smooth and
bounded with `√ρ ∈ H¹(ℝ^d)`, for which the expected term is right although the closed orbits have
positive measure.  The actions of its closed orbits are bounded from below by a positive
constant. -/
def ConverseFails : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (ρ : E d → ℝ) (Φ : ℝ → E d × E d → E d × E d),
    Regular ρ ∧ (∃ f : ℝ → ℝ, ∀ x, ρ x = f ‖x‖) ∧ IsFlow (potential ρ) Φ ∧
    ActionsBoundedBelow univ (potential ρ) Φ ∧
    0 < σ univ (potential ρ) (closedPoints (potential ρ) Φ) ∧ Expected ρ

/-- The objects in the theorems exist, and the integrals converge, for positions in `A` and trial
functions in `K`:

(1) the integrals in `B` and `P` converge;
(2) the potential `W` is `C^∞`, the flow `Φ` exists and is unique, and `Φ^t(z)` is `C^∞` in `(t,z)`;
(3) `𝒵` is a Borel set, and on it `τ > 0` and `Φ^τ(z) = z`;
(4) the integrals in `𝒜` and in the transform of `ν` converge;
(5) the sign exponent exists and is unique almost everywhere on `𝒵`;
(6) for every trial function `V` the integral in `V̄` converges for almost every closed orbit, and
the integral over `𝒵` in `J_h(V)` converges.

The integral of `n₀ V²` converges by the definition of the trial functions, and the integrand in `S`
is continuous. -/
def IsWellDefined (A : Set (E d)) (K : Set (E d → ℝ)) (ρ : E d → ℝ) : Prop :=
  IntegrableOn (fun x => ρ x ^ (1 + 2 / d : ℝ)) A ∧
  IntegrableOn (fun x => ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x)) A ∧
  ContDiff ℝ ∞ (potential ρ) ∧
  ∃ Φ, IsFlow (potential ρ) Φ ∧ (∀ Φ', IsFlow (potential ρ) Φ' → Φ' = Φ) ∧
    ContDiff ℝ ∞ (fun q : ℝ × E d × E d => Φ q.1 q.2) ∧
    MeasurableSet (closedPoints (potential ρ) Φ) ∧
    (∀ y ∈ closedPoints (potential ρ) Φ, 0 < period Φ (point (potential ρ) y) ∧
      Φ (period Φ (point (potential ρ) y)) (point (potential ρ) y) = point (potential ρ) y) ∧
    IntegrableOn (ωsq (potential ρ) Φ) (closedPoints (potential ρ) Φ) (σ A (potential ρ)) ∧
    (∀ ξ : ℝ, IntegrableOn (fun y => (ωsq (potential ρ) Φ y : ℂ) *
        Complex.exp (Complex.I * ξ * action (potential ρ) Φ (point (potential ρ) y)))
      (closedPoints (potential ρ) Φ) (σ A (potential ρ))) ∧
    ∃ μ, IsSignExponent A (potential ρ) Φ μ ∧
      (∀ μ', IsSignExponent A (potential ρ) Φ μ' →
        ∀ᵐ y ∂σ A (potential ρ), y ∈ closedPoints (potential ρ) Φ → μ' y = μ y) ∧
      ∀ V ∈ K, (∀ᵐ y ∂σ A (potential ρ), y ∈ closedPoints (potential ρ) Φ →
          IntervalIntegrable (fun t => V (Φ t (point (potential ρ) y)).1) volume 0
            (period Φ (point (potential ρ) y))) ∧
        ∀ h : ℝ, 0 < h → IntegrableOn (orbitTerm (potential ρ) Φ μ h V)
          (closedPoints (potential ρ) Φ) (σ A (potential ρ))

/-- **The theorems do not use default values.**  For every density of the paper there is a state
with this density and finite energy, so that `T(ρ)` is the infimum of a non-empty set of numbers
`t ≥ 0`; and the other quantities are well defined.  (The densities `ρ_N` and `h^{-d}ρ` are again
densities of the paper.) -/
def WellDefined : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ ρ : E d → ℝ, Regular ρ →
      (∃ t, IsEnergy ρ t) ∧ IsWellDefined univ (trial univ (potential ρ)) ρ) ∧
    ∀ Λ : ℝ, 0 < Λ → ∀ ρ : E d → ℝ, RegularPeriodic Λ ρ →
      (∃ t, IsEnergyPerCell Λ ρ t) ∧
        IsWellDefined (cell d Λ) (trial (cell d Λ) (potential ρ) ∩ {V | IsPeriodic Λ V}) ρ

end NextOrder.Plain
