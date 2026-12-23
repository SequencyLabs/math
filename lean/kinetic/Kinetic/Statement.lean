/-
Kinetic energy at prescribed density: the statement file.
Definitions and headline `Prop`s only.  The headlines are stated here, not proved.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The kinetic energy of fermions with a prescribed density: definitions and headlines

Let `d ≥ 2`, let `q ≥ 1` be an integer and let `ρ ≥ 0` on `ℝ^d` have `√ρ ∈ H¹(ℝ^d)`.  Let `T` be
the infimum of `Tr (-Δ) γ` over the trace-class operators `0 ≤ γ ≤ 1` on `L²(ℝ^d; ℂ^q)` whose
spin-summed density is exactly `ρ`, and put

`B = d/(d+2) (2π)² |B₁|^{-2/d} q^{-2/d} ∫ ρ^{1+2/d}`,   `P = ∫ |∇√ρ|²`.

The claim is `|T - B| ≤ C_d P` with a finite constant `C_d` that depends on `d` only.

This file only *states* this.  It contains definitions and `Prop`s and no theorem: nothing is
proved here and nothing is assumed.  `LowerHeadline`, `UpperHeadline` and `TwoSidedHeadline` are
propositions, not proofs of them.  The definitions are checked against their intended meaning in
the files `Kinetic/Sanity/*.lean`, listed in `Kinetic/StatementSanity.lean`.  `ALIGNMENT.md`
compares every definition with the sentences of the papers.

## Sources

Page and equation numbers are those of the arXiv versions named here.

* **[LLS]** M. Lewin, E. H. Lieb and R. Seiringer, *The Local Density Approximation in Density
  Functional Theory*, arXiv:1903.04046v2.  The functional `T(ρ)` is (5), p. 5, for `d = 3`, and the
  first display of §3.2, p. 10, for every `d`.  The constant is (14), p. 9.  The conjecture is the
  sentence before Remark 5, p. 10, on the bound (20) "without the parameter ε".
* **[F]** R. L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems*,
  arXiv:2007.09326v1.  The constant is (6), p. 5.  The question is at the top of p. 7.
* **[N]** P. T. Nam, *Lieb–Thirring inequality with semiclassical constant and gradient error
  term*, arXiv:1704.07188v2, p. 1: "a trace class operator on `L²(ℝ^d, ℂ^q)` satisfying
  `0 ≤ γ ≤ 1`" and its density `ρ_γ(x) = Tr_{ℂ^q} γ(x,x)`.
* **[LLS2]** M. Lewin, E. H. Lieb and R. Seiringer, *Universal functionals in density functional
  theory*, arXiv:1912.10424v4, p. 16: the trace `Tr (-Δ) γ` is "interpreted in the quadratic form
  sense".

## Units

All kinetic energies are for `-Δ`, not `-Δ/2`, as in LLS, F and N.  LLS2 uses `-Δ/2`.

## Lean conventions a reader must know

* **Values in `[0,∞]`.**  Traces, energies, `T`, `B` and `P` are elements of `ℝ≥0∞ = [0,∞]`.  A
  divergent integral or sum has the value `⊤ = ∞`, and an infimum over the empty set is `⊤`.
* **Lower Lebesgue integral.**  `∫⁻ x, f x` is the integral of `f ≥ 0` in `[0,∞]`.
* **Bochner integral.**  `∫ x, f x` is `0` by definition when `f` is not integrable.  It occurs
  only in `IsWeakGradient`, where every integrand is integrable.
* **`ENNReal.ofReal`** maps `ℝ` to `[0,∞]` and negative numbers to `0`; **`√`** is `0` on negative
  numbers.  The densities of the headlines are nonnegative almost everywhere (`IsH1Density`).
* **`ENNReal.toReal ⊤ = 0`.**  See `TwoSidedBound`, where all three quantities are also asserted to
  be finite.
* **`‖v‖ₑ`** is the norm of `v` as an element of `[0,∞]`.
* **Smoothness.**  `ContDiff ℝ ∞` means `C^n` for every natural number `n` (not analytic).
* **Division.**  The quotients `2 / d` are quotients of real numbers.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace Kinetic

/-! ## Spaces -/

/-- The space `ℝ^d` with the Euclidean norm (LLS §3, p. 8, "in any dimension `d ≥ 1`").  Its
`volume` is the Lebesgue measure `dx`. -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The one-particle space `L²(ℝ^d; ℂ^q)` with `q` spin states (LLS, below (13), p. 9; N, p. 1).

Its elements are classes of square integrable functions modulo null sets.  `ℂ^q` has the Hermitian
norm, so `‖f x‖² = ∑_σ |f(x,σ)|²` is summed over spin. -/
noncomputable abbrev OneBody (d q : ℕ) :=
  Lp (EuclideanSpace ℂ (Fin q)) 2 (volume : Measure (Pos d))

/-! ## The Sobolev space `H¹` and the Dirichlet energy -/

section Dirichlet

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` belongs to `H¹(ℝ^d; F)` and `G = (∂₁f, …, ∂_d f)` is its weak gradient: `f` and every `G j`
are in `L²`, and `∫ (∂_j φ) f = - ∫ φ G_j` for every real test function `φ ∈ C_c^∞(ℝ^d)`.

The papers use `H¹(ℝ^d)` and `∇` without definition (LLS §2.1, p. 3; F, Theorem 1, p. 2).  This is
the usual one.  Since `f` and `G j` are in `L²` and `φ` is smooth with compact support, all these
integrals converge absolutely.  `EuclideanSpace.single j 1` is the unit vector `e_j`.

Below, `F` is `ℝ` (for `√ρ`) or `ℂ^q` (for orbitals).  Both are complete, and the definition is
meant for complete `F` only.  Otherwise Lean sets every integral with values in `F` to `0`, and the
last condition holds for all `f` and `G` (`isWeakGradient_of_not_completeSpace`). -/
structure IsWeakGradient (f : Pos d → F) (G : Fin d → Pos d → F) : Prop where
  /-- `f ∈ L²`, which includes measurability. -/
  memLp : MemLp f 2 volume
  /-- `∂_j f ∈ L²` for every `j`. -/
  memLp_grad : ∀ j, MemLp (G j) 2 volume
  /-- Integration by parts against every test function. -/
  integral_eq : ∀ (j : Fin d) (φ : Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1)) • f x = - ∫ x, φ x • G j x

/-- `f ∈ H¹(ℝ^d; F)`: `f` has a weak gradient in the sense of `IsWeakGradient`. -/
def MemH1 (f : Pos d → F) : Prop := ∃ G, IsWeakGradient f G

/-- The Dirichlet energy `∫ |∇f|² = ∑_j ∫ |∂_j f|²`, with the value `∞` if `f ∉ H¹`.  It is the
quadratic form of `-Δ`.

For complete `F`, as in both uses below, the weak gradient is unique almost everywhere.  So for
`f ∈ H¹` the infimum is over a single value (`dirichlet_eq`).  For `f ∉ H¹` it is over the empty
set, with value `⊤` (`dirichlet_eq_top`). -/
noncomputable def dirichlet (f : Pos d → F) : ℝ≥0∞ :=
  ⨅ (G : Fin d → Pos d → F) (_ : IsWeakGradient f G), ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2

end Dirichlet

/-! ## Densities, the gradient term and the semiclassical term -/

/-- The class of densities: `ρ ≥ 0` almost everywhere and `√ρ ∈ H¹(ℝ^d)` (LLS §3.2, p. 10:
"`ρ ∈ L¹(ℝ^d, ℝ₊)` with `√ρ ∈ H¹(ℝ^d)`").

That `ρ` is almost everywhere measurable with `∫ ρ < ∞` follows (`IsH1Density.aemeasurable`,
`IsH1Density.mass_lt_top`).  The mass `∫ ρ` need not be an integer (LLS §2.1, p. 3). -/
structure IsH1Density {d : ℕ} (ρ : Pos d → ℝ) : Prop where
  /-- `ρ ≥ 0` almost everywhere. -/
  nonneg : ∀ᵐ x, 0 ≤ ρ x
  /-- `√ρ ∈ H¹(ℝ^d)`. -/
  sqrt_memH1 : MemH1 fun x => √(ρ x)

/-- The gradient term `P = ∫ |∇√ρ|²` (LLS (20), p. 10).

F, p. 7, prints this integral without the square.  That is a misprint: the term would not scale
like the kinetic energy, and the source it cites, N (4), p. 1, has the square. -/
noncomputable def gradCost {d : ℕ} (ρ : Pos d → ℝ) : ℝ≥0∞ := dirichlet fun x => √(ρ x)

/-- The semiclassical (Thomas–Fermi) constant `d/(d+2) (2π)² |B₁|^{-2/d}` for `-Δ` and one spin
state, where `|B₁|` is the volume of the unit ball of `ℝ^d`.

It is `K_d^cl` of F (6), p. 5, and `c_TF = 4π²d/(d+2) (d/|S^{d-1}|)^{2/d}` of LLS (14), p. 9, since
`|S^{d-1}| = d |B₁|` (`tfConst_eq_sphere`).  `volume.real A` is the volume of `A` as a real
number. -/
noncomputable def tfConst (d : ℕ) : ℝ :=
  d / (d + 2) * (2 * Real.pi) ^ 2 * volume.real (Metric.ball (0 : Pos d) 1) ^ (-(2 / d) : ℝ)

/-- The semiclassical term `B = q^{-2/d} c_TF ∫ ρ^{1+2/d}` (LLS (20), p. 10, with `ε = 0` in front
of the integral).  A divergent integral has the value `⊤`. -/
noncomputable def bulk {d : ℕ} (q : ℕ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (tfConst d * (q : ℝ) ^ (-(2 / d) : ℝ)) *
    ∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ)

/-! ## Traces -/

section Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The square root `γ^{1/2}` of a bounded operator `γ ≥ 0` on a complex Hilbert space, the unique
`S ≥ 0` with `S² = γ` (`opSqrt_mul_self`, `opSqrt_unique`).

It is used only for `γ ≥ 0`.  The name abbreviates Mathlib's `CFC.sqrt`, which Lean does not
accept directly for operators on `OneBody d q`. -/
noncomputable def opSqrt (γ : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt γ

/-- The trace of `Q γ` "in the quadratic form sense" (LLS2, p. 16), for a bounded operator `γ ≥ 0`
and a nonnegative quadratic form `Q` that may take the value `∞`:

`Tr Q γ := Tr γ^{1/2} Q γ^{1/2} = ∑_n Q(γ^{1/2} u_n)`

for an orthonormal basis `(u_n)`.  The supremum over all finite orthonormal families avoids the
choice of a basis.  For the three forms used below every Hilbert basis gives this value
(`trace_eq_tsum`, `massIn_eq_tsum`, `kinetic_eq_tsum`). -/
noncomputable def formTrace (γ : H →L[ℂ] H) (Q : H → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (u : Fin N → H) (_ : Orthonormal ℂ u), ∑ n, Q (opSqrt γ (u n))

end Trace

section OneBody

variable {d q : ℕ}

/-- `Tr γ` in `[0,∞]`, for `γ ≥ 0` on `L²(ℝ^d; ℂ^q)`.  It equals `∑_n ⟨u_n, γ u_n⟩` in every
Hilbert basis (`trace_eq_tsum`). -/
noncomputable def trace (γ : OneBody d q →L[ℂ] OneBody d q) : ℝ≥0∞ :=
  formTrace γ fun f => ‖f‖ₑ ^ 2

/-- `Tr 1_A γ` in `[0,∞]`, for `γ ≥ 0`: the expected number of particles in the set `A`, with any
spin.  The norm of `ℂ^q` sums over the spin states. -/
noncomputable def massIn (γ : OneBody d q →L[ℂ] OneBody d q) (A : Set (Pos d)) : ℝ≥0∞ :=
  formTrace γ fun f => ∫⁻ x in A, ‖f x‖ₑ ^ 2

/-- The kinetic energy `Tr (-Δ) γ` in `[0,∞]`, for `γ ≥ 0` (LLS (5), p. 5, and §3.2, p. 10), in the
quadratic form sense (LLS2, p. 16).

If `γ = ∑ λ_i |u_i⟩⟨u_i|` it is `∑ λ_i ∫ |∇u_i|²` (`kinetic_eq_tsum_eigenbasis`), with the value `∞`
if this sum diverges or some `u_i` with `λ_i > 0` is not in `H¹`. -/
noncomputable def kinetic (γ : OneBody d q →L[ℂ] OneBody d q) : ℝ≥0∞ :=
  formTrace γ fun f => dirichlet f

/-! ## Admissible operators and the lowest kinetic energy -/

/-- `γ` is a trace-class operator with `0 ≤ γ ≤ 1` on `L²(ℝ^d; ℂ^q)` and its spin-summed density
`ρ_γ(x) = Tr_{ℂ^q} γ(x,x)` equals `ρ` almost everywhere (LLS §3.2, p. 10; N, p. 1).

The diagonal of a kernel is not defined pointwise without a choice of representative.  So the
density is expressed by `Tr 1_A γ = ∫_A ρ` for every measurable set `A`.  For an `H¹` density this
determines `ρ` almost everywhere (`Admissible.density_unique`).  For `γ = ∑ λ_i |u_i⟩⟨u_i|` with
orthonormal `u_i` it says that `ρ = ∑ λ_i |u_i|²` almost everywhere
(`admissible_orbitalOperator_iff`). -/
structure Admissible (γ : OneBody d q →L[ℂ] OneBody d q) (ρ : Pos d → ℝ) : Prop where
  /-- `γ ≥ 0` as an operator, which includes that `γ` is self-adjoint. -/
  nonneg : 0 ≤ γ
  /-- `γ ≤ 1` as an operator (the Pauli principle). -/
  le_one : γ ≤ 1
  /-- `γ` is trace class.  For a density of finite mass this follows from `density`. -/
  traceClass : trace γ < ⊤
  /-- The density of `γ` is `ρ`. -/
  density : ∀ A : Set (Pos d), MeasurableSet A → massIn γ A = ∫⁻ x in A, ENNReal.ofReal (ρ x)

end OneBody

/-- The lowest kinetic energy `T(ρ) = inf { Tr (-Δ) γ : 0 ≤ γ ≤ 1, ρ_γ = ρ }` of the density `ρ`
with `q` spin states (LLS (5), p. 5, and §3.2, p. 10, where it is written as a minimum; whether
the infimum is attained is not asserted here).

If no `γ` were admissible the value would be `⊤`, not `0`.  By `exists_admissible` this does not
happen for the densities of the headlines. -/
noncomputable def kineticInf {d : ℕ} (q : ℕ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (γ : OneBody d q →L[ℂ] OneBody d q) (_ : Admissible γ ρ), kinetic γ

/-! ## The bounds in a fixed dimension -/

/-- **Lower bound in dimension `d`.**  `B - C P ≤ Tr (-Δ) γ` for every admissible `γ`, written
without subtraction.

The finite constant `C` is chosen before `q`, `ρ` and `γ`.  This is LLS (15), p. 9, without `ε`,
for trace-class `γ` and `√ρ ∈ H¹(ℝ^d)`.  The last condition holds automatically if the kinetic
energy is finite, by the Hoffmann-Ostenhof inequality `P ≤ Tr (-Δ) γ`.  If this proposition is
proved, then with `q = 1` and projections `γ` of finite rank it gives a positive answer to the
question of F, p. 7, read with the gradient term squared, for all finite orthonormal families in
`H¹(ℝ^d)` (`FrankBound.of_lowerBound`). -/
def LowerBound (d : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ, IsH1Density ρ →
    ∀ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ →
      bulk q ρ ≤ kinetic γ + C * gradCost ρ

/-- **Upper bound in dimension `d`.**  Some admissible `γ` has `Tr (-Δ) γ ≤ B + C P`.

The finite constant `C` is chosen before `q` and `ρ`.  For `d = 2, 3` this is the conjecture of
LLS, p. 10, read with an unspecified finite constant in front of the gradient term. -/
def UpperBound (d : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ, IsH1Density ρ →
    ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧
      kinetic γ ≤ bulk q ρ + C * gradCost ρ

/-- **Two-sided bound in dimension `d`.**  `|T - B| ≤ C P` as an inequality of real numbers,
together with the finiteness of `T`, `B` and `P`, without which the conversion to real numbers
would have no meaning.  Compare LLS (10), p. 7, which has an additional error
`ε q^{-2/3} ∫ ρ^{5/3}`. -/
def TwoSidedBound (d : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ, IsH1Density ρ →
    kineticInf q ρ ≠ ⊤ ∧ bulk q ρ ≠ ⊤ ∧ gradCost ρ ≠ ⊤ ∧
      |(kineticInf q ρ).toReal - (bulk q ρ).toReal| ≤ C * (gradCost ρ).toReal

/-! ## The headlines -/

/-- **First headline** (stated, not proved here): the lower bound holds in every dimension
`d ≥ 2`, with a constant that may depend on `d`.  The question of F, p. 7, is about every `d ≥ 1`;
`d = 1` is not covered here. -/
def LowerHeadline : Prop := ∀ d : ℕ, 2 ≤ d → LowerBound d

/-- **Second headline** (stated, not proved here): the upper bound holds in every dimension
`d ≥ 2`, with a constant that may depend on `d`. -/
def UpperHeadline : Prop := ∀ d : ℕ, 2 ≤ d → UpperBound d

/-- **Third headline** (stated, not proved here): `|T - B| ≤ C_d P` in every dimension `d ≥ 2`.  It
follows from the first two (`TwoSidedHeadline.of_lower_of_upper`). -/
def TwoSidedHeadline : Prop := ∀ d : ℕ, 2 ≤ d → TwoSidedBound d

end Kinetic
