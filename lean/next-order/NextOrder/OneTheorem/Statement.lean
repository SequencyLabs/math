/-
One theorem for mixed states and Slater determinants: the statement file.  Definitions and `Prop`s
only.  Nothing is proved here and nothing is assumed.
-/
module

public import NextOrder.Det.FourthStatement

/-!
# One theorem for mixed states and determinants: definitions and statements

Source: `notes/onetheorem/PROOF.md`, version 4, Sections 1 and 2.  This file contains definitions
and closed propositions `def NAME : Prop`, and no theorem.

`NextOrder/Statement.lean` has the expansion of the lowest kinetic energy `T(ρ)` of mixed states up
to `o(h²)`.  This file says that the lowest energy `T_S(ρ)` of determinants has the same expansion,
for periodic densities and, in the whole space, for the densities of a class `𝒟` (`ClassD`).

**Everything that is stated here is proved**: `oneTargets : OneTargets`, and one theorem for each
statement, in `NextOrder/OneTheorem/Results/Main.lean`, and `oneAuxiliary : OneAuxiliary` in
`NextOrder/OneTheorem/Checks/Targets.lean`.  The shortest way into the main theorem is
`NextOrder/OneTheorem/Plain/Definitions.lean`, where it is stated with Mathlib only.

## The main proposition

**`MainUpperBound`**: for `d ≥ 2` and `ρ ∈ 𝒟`,

  `T_{S,h}(ρ) ≤ T_h(ρ) + o(h²)`  as `h ↓ 0` through the `h` for which `h^{-d} ∫ρ` is an integer.

This is the part with the long proof (`mainUpperBound`).  Everything else in `OneTargets` follows
from it and from the other parts of the project: `oneTargets_iff_main : OneTargets ↔ MainUpperBound`
in `NextOrder/OneTheorem/Checks/Targets.lean`.  The facts in `OneAuxiliary` do not need it.

## Where is what

"Printed" means `writeup/one-theorem/main.pdf`.  The comments of this file use the numbers of
`PROOF.md`.

| `PROOF.md` | Printed | Here |
|---|---|---|
| class `𝒟`: (R1), (R2) | Definition 1.1: (D1), (D2) | `ClassD` |
| Theorem (a), (b), (c) | Theorem 1.3 | `PartA`, `PartB`, `PartC`; together `TheoremOne` |
| (b), without `T_S` and without filters | | `OrbitalsExist` |
| Corollary 1 | 1.4 (pure states) | `PureStates`; `T ≤ T_pure ≤ T_S` is `PureBetween` |
| Corollary 2 | 1.5 (limit points) | `LimitPointsWholeDet` |
| Corollary 3 | 1.6 (criterion) | `CriterionWholeDet` |
| Corollary 4 | 1.7 (examples) | `GaussianAndPowerDet`, `FishEyeDet`, `ConverseDet` |
| Corollary 4 and Theorem G of Part III | | `GaussianTwoOrders` |
| Corollary 5 | 1.8 (atomic units) | `Atomic.ExpansionAtomicDet`, and two examples; see below |
| Corollary 7 | 1.9 (bounds for `N ≥ N₀(ρ)`) | `UniformBoundsDet` |
| what is in `𝒟` | Prop. 1.2(i), (ii) | `ClassDExamples`, `ClassDClosed`, `ConverseInClassD` |
| `𝒟` is contained in the class of the paper | 1.2(iii) | `ClassDInClass`, `ClassDDecay` |

The corresponding results for periodic densities (Corollaries 2, 3 and 4 for them) are proved:
`DetPeriodicTargets`.  They are repeated here only where the text states both cases together
(`PartA`, `PartC`, `UniformBoundsDet`).

**More than in `PROOF.md`**: Corollary 5 is stated there for an even number of electrons, here for
every whole number of electrons, as in `writeup/one-theorem/main.tex`.

**Not stated here**: Corollary 6, printed as 1.10 (`n` orbitals on a fixed torus).

## Conventions

They are those of `NextOrder/Statement.lean` and `NextOrder/Det/Definitions.lean`.  In particular:

* `kineticE`, `kineticDetE`, `kineticPureE` have values in `[0,∞]`; `energyT`, `energyTDet`,
  `energyTPure` are their real values, and an infinite energy has the real value `0`.  In the limits
  that are used here all energies are finite.  Whole space: `FiniteWhole`, and the first parts of
  `PartB`, `PureStates`, `Atomic.ExpansionAtomicDet`; periodic densities: `PeriodicExpansionDet` for
  `T_S` and `ExpansionInN` for `T`, `B`, `P`.  In `UpperBoundDet` the finiteness is essential.
* The limits for determinants are `detAtTop` (`N → ∞`) and `detNhdsZero` (`h ↓ 0`): in the whole
  space they run through the values for which the number of particles is an integer.  `LimitsMean`
  says this in elementary terms, and that these limits are not over the empty set.
* `mh g W h` is `m_h`, `W = potential ρ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet)
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem

/-! ## 1. The class `𝒟` -/

section Class

variable {d : ℕ}

/-- **The class `𝒟`** of Section 1: `ρ ∈ C^∞(ℝ^d)`, `ρ > 0`, and

* (R1) `⟨x⟩^{|α|} |∂^α ρ(x)| ≤ C_{α,δ} ρ(x)^{1-δ}` for all multi-indices `α` and all `0 < δ ≤ 1`;
* (R2) `x·∇ρ(x) ≤ -(d+ε) ρ(x)` for `|x| ≥ r₀`, with some `0 < ε ≤ 1` and `r₀ ≥ 1`.

In words: a derivative gains a factor `1/⟨x⟩`, up to arbitrarily small powers of `1/ρ`, and far out
`ρ` decreases along rays at least like `|x|^{-d-ε}`.

In (R1) the norm of the `n`-linear form `D^n ρ(x)` is comparable to the maximum of `|∂^α ρ(x)|` over
`|α| = n`, and `1+|x|` is comparable to `⟨x⟩ = (1+|x|²)^{1/2}`.  In (R2) `fderiv ℝ ρ x x` is the
derivative of `ρ` at `x` in the direction `x`.

Sanity checks: `δ = 1`, `n = 0` says that `ρ` is bounded.  The class is not empty
(`ClassDExamples`); it is contained in the class `InClass .whole` of the paper (`ClassDInClass`).
Restrictions `δ ≤ 1`, `ε ≤ 1`, `r₀ ≥ 1` can be dropped (`ClassDForms`).

(R2) refers to the origin, and for `d ≥ 2` the class is not invariant under translations.  (An
example for `d = 2`, which can be written down in the same way for `d > 2`, is in Section 4 of
`reviews/ONE-STATEMENT-lean.md`; it is not in Lean.)  The energies do not change under translations
of `ρ`; so what is said here about the energies of a density in `𝒟` is true for its translates too,
also for those that are not in `𝒟`. -/
structure ClassD (ρ : Pos d → ℝ) : Prop where
  /-- `ρ ∈ C^∞`. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- `ρ > 0` everywhere. -/
  pos : ∀ x, 0 < ρ x
  /-- (R1). -/
  deriv : ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∃ C : ℝ, ∀ x,
    (1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ C * ρ x ^ (1 - δ)
  /-- (R2). -/
  decay : ∃ ε r₀ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ r₀ ∧
    ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x

/-- The densities of the theorem, in both settings: the class `𝒟` in the whole space, and all
smooth, strictly positive, `Λℤ^d`-periodic densities. -/
def InClassD : Geom → (Pos d → ℝ) → Prop
  | .whole, ρ => ClassD ρ
  | .periodic Λ, ρ => InClass (.periodic Λ) ρ

end Class

/-! ## 2. The main proposition -/

section Main

variable {d : ℕ}

/-- **`T_{S,h}(ρ) ≤ T_h(ρ) + o(h²)`** as `h ↓ 0` through all `h` for which `h^{-d} ∫ρ` is an
integer, for one density `ρ` on `ℝ^d`: for every `ε > 0` one has `T_{S,h}(ρ) ≤ T_h(ρ) + ε h²` for
all small `h` of this kind.

For the densities of the paper, `InClass .whole ρ`, the opposite inequality `T_h ≤ T_{S,h}` is
trivial, and this proposition is equivalent to the expansion `ExpansionDet .whole ρ`
(`UpperBoundMeans`).

Real values: here the value `0` of an infinite `T_S` would help, because it makes the inequality
true for free.  So it is essential that `T_S` is finite for these `h`.  This is true for the
densities of the paper (`FiniteDet`; for `ρ ∈ 𝒟` see also `FiniteWhole`).  For other functions `ρ`
the proposition can be true for this empty reason; an example is `ρ = 1` (`upperBoundDet_one`). -/
def UpperBoundDet (ρ : Pos d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in detNhdsZero .whole ρ,
    semiTDet .whole h ρ ≤ semiT .whole h ρ + ε * h ^ 2

end Main

/-- **The main proposition**: the upper bound in part (b) of the theorem, for every `d ≥ 2` and
every `ρ ∈ 𝒟`.

Sanity check: for `d = 1` nothing is claimed.  For periodic densities the analogue is an identity,
`PeriodicEquality`. -/
def MainUpperBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ → UpperBoundDet ρ

/-! ## 3. The theorem -/

/-- **Part (a), periodic densities**: `T_S(ρ_N) = T(ρ_N)` for all `N > 0`, per cell of `ρ_N`, in
`[0,∞]`.  It is true for `d ≥ 1` and for every function `ρ`.  It is proved (`PeriodicEquality`). -/
def PartA : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Λ : ℝ, 0 < Λ → ∀ (ρ : Pos d → ℝ) (N : ℝ), 0 < N →
    kineticDetE (slowGeom d (.periodic Λ) N) (slow ρ N) =
      kineticE (slowGeom d (.periodic Λ) N) (slow ρ N)

/-- **Part (b), the whole space.**  Let `d ≥ 2` and `ρ ∈ 𝒟`.

1. `T(ρ_N) ≤ T_S(ρ_N) < ∞` for all `N > 0` for which `∫ρ_N` is an integer.
2. `T_S(ρ_N) - T(ρ_N) = o(N^{1-2/d})` as `N → ∞` through these numbers.
3. In scaled form: `T_{S,h}(ρ) - T_h(ρ) = o(h²)` as `h ↓ 0` through the `h` for which `h^{-d}∫ρ` is
   an integer.

There is no rate, and how large `N` has to be depends on `ρ`. -/
def PartB : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ →
    (∀ N : ℝ, 0 < N → Geom.whole.IntegerMass (slow ρ N) →
      kineticE .whole (slow ρ N) ≤ kineticDetE .whole (slow ρ N) ∧
        kineticDetE .whole (slow ρ N) ≠ ⊤) ∧
    ((fun N : ℝ => energyTDet .whole (slow ρ N) - energyT .whole (slow ρ N))
      =o[detAtTop .whole ρ] fun N : ℝ => N ^ (1 - 2 / d : ℝ)) ∧
    ((fun h : ℝ => semiTDet .whole h ρ - semiT .whole h ρ)
      =o[detNhdsZero .whole ρ] fun h : ℝ => h ^ 2)

/-- **Part (c), one expansion for both energies**, (1.1).  Let `d ≥ 2`, and let `ρ` be smooth,
positive and periodic, or `ρ ∈ 𝒟`.  Then `T(ρ_N)`, as `N → ∞` through all real numbers, and
`T_S(ρ_N)`, as `N → ∞` through the numbers for which `∫ρ_N` is an integer (periodic case: all), are
both equal to

`B(ρ_N) + N^{1-2/d} { β_d P(ρ) + m_h(ρ) } + o(N^{1-2/d})`,  `h = N^{-1/d}`.

The third line is the expansion of `T_{S,h}(ρ)` in terms of `h`.  The first one is a part of
`ExpansionInN`, which is proved for all densities of the class `InClass`; that theorem also contains
that the energies are finite, and the bounds of `m_h`. -/
def PartC : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClassD g ρ →
    ((fun N : ℝ => energyT (slowGeom d g N) (slow ρ N) - (energyB (slowGeom d g N) (slow ρ N) +
        N ^ (1 - 2 / d : ℝ) *
          (expectedCoeff d * energyP g ρ + mh g (potential ρ) (N ^ (-(1 / d) : ℝ)))))
      =o[atTop] fun N : ℝ => N ^ (1 - 2 / d : ℝ)) ∧
    ExpansionDetInN g ρ ∧
    ExpansionDet g ρ

/-- **The theorem** of `PROOF.md`, Section 1. -/
def TheoremOne : Prop := PartA ∧ PartB ∧ PartC

/-- The upper bound in terms of orbitals, for one density `ρ` on `ℝ^d`: for every `ε > 0` and every
large number of particles `n` there are `n` orthonormal orbitals with the density `ρ_N`, `N = n/∫ρ`,
and with an energy `∑ ∫|∇u_i|² ≤ T(ρ_N) + ε N^{1-2/d}`.

The inequality is one in `[0,∞]`.  For the densities of the paper `T(ρ_N) < ∞` (`ExpansionInN`), so
the right side is finite.  If `T(ρ_N) = ∞`, the inequality says nothing. -/
def OrbitalsBelow {d : ℕ} (ρ : Pos d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ N : ℝ, N = n / ∫ x, ρ x →
    ∃ u : Fin n → OneBody d 1, IsDeterminant u (slow ρ N) ∧
      ∑ i, dirichlet (u i) ≤
        kineticE .whole (slow ρ N) + ENNReal.ofReal (ε * N ^ (1 - 2 / d : ℝ))

/-- **Part (b) without `T_S`, without filters and without real values of infinite energies.**  It is
equivalent to `MainUpperBound` (`UpperBoundMeans`). -/
def OrbitalsExist : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ → OrbitalsBelow ρ

/-! ## 4. Corollaries 2 and 3: limit points and the criterion -/

/-- **Corollary 2, whole space.**  Let `d ≥ 2` and `ρ ∈ 𝒟`.  Along the `N` for which `∫ρ_N` is an
integer:

1. `(T_S(ρ_N) - B(ρ_N))/P(ρ_N)` is bounded; so no limit point at infinity is lost.
2. Its limit points are those of `(T(ρ_N) - B(ρ_N))/P(ρ_N)`, where all real `N` are allowed, and the
   limits superior are equal.
3. They lie in `[β_d - 𝒜/(24P), β_d + 𝒜/(12P)]`, a subset of `((d-3)/(3d), 1/3)`.
4. If `σ(𝒵) = 0`, the expected term is right for determinants.
5. If `σ(𝒵) > 0`, and the action and the sign exponent are constant almost everywhere on `𝒵`, the
   set of the limit points is the whole interval.

For periodic densities see `PeriodicLimitPointsDet`. -/
def LimitPointsWholeDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ →
    (∃ C : ℝ, ∀ᶠ N : ℝ in detAtTop .whole ρ, |ratioDet .whole ρ N| ≤ C) ∧
    (LimitPointsDet .whole ρ = LimitPoints .whole ρ ∧
      limsupRatioDet .whole ρ = limsupRatio .whole ρ) ∧
    (LimitPointsDet .whole ρ ⊆
        Icc (expectedCoeff d - orbitWeight .whole (potential ρ) / (24 * energyP .whole ρ))
          (expectedCoeff d + orbitWeight .whole (potential ρ) / (12 * energyP .whole ρ)) ∧
      Icc (expectedCoeff d - orbitWeight .whole (potential ρ) / (24 * energyP .whole ρ))
          (expectedCoeff d + orbitWeight .whole (potential ρ) / (12 * energyP .whole ρ)) ⊆
        Ioo (((d : ℝ) - 3) / (3 * d)) (1 / 3)) ∧
    (liouville .whole (potential ρ) (closedPts (potential ρ)) = 0 → ExpectedTermDet .whole ρ) ∧
    (0 < liouville .whole (potential ρ) (closedPts (potential ρ)) →
      (∃ (S₀ : ℝ) (μ₀ : ℕ), ∀ᵐ z ∂liouville .whole (potential ρ), z ∈ closedPts (potential ρ) →
        action (potential ρ) z = S₀ ∧ signExp (potential ρ) z = μ₀) →
      LimitPointsDet .whole ρ =
        Icc (expectedCoeff d - orbitWeight .whole (potential ρ) / (24 * energyP .whole ρ))
          (expectedCoeff d + orbitWeight .whole (potential ρ) / (12 * energyP .whole ρ)))

/-- **Corollary 3, whole space: the criterion.**  Let `d ≥ 2` and `ρ ∈ 𝒟`, and let `ν` be the
distribution of the actions of the closed orbits.

1. The expected term is right for determinants if and only if it is right for `T`.
2. If `ν` is a Rajchman measure, it is right for determinants.
3. Let the actions of almost all closed orbits be bounded from below by a positive constant.  Then
   the expected term is right for determinants if and only if `ν` is a Rajchman measure; if it is
   not right, then `limsup_N (T_S(ρ_N) - B(ρ_N))/P(ρ_N) > β_d`; if the closed orbits of one value of
   the action have positive measure, it is not right; and for real analytic `ρ` it is right if and
   only if `σ(𝒵) = 0`.

For periodic densities see `PeriodicCriterionDet`. -/
def CriterionWholeDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ →
    (ExpectedTermDet .whole ρ ↔ ExpectedTerm .whole ρ) ∧
    (IsRajchman (actionMeasure .whole (potential ρ)) → ExpectedTermDet .whole ρ) ∧
    (ActionGap .whole (potential ρ) →
      (ExpectedTermDet .whole ρ ↔ IsRajchman (actionMeasure .whole (potential ρ))) ∧
      (¬ ExpectedTermDet .whole ρ →
        ((expectedCoeff d : ℝ) : EReal) < limsupRatioDet .whole ρ) ∧
      ((∃ a : ℝ, 0 < liouville .whole (potential ρ)
          {z | z ∈ closedPts (potential ρ) ∧ action (potential ρ) z = a}) →
        ¬ ExpectedTermDet .whole ρ) ∧
      (RealAnalytic ρ → (ExpectedTermDet .whole ρ ↔
        liouville .whole (potential ρ) (closedPts (potential ρ)) = 0)))

/-! ## 5. Corollary 4: examples -/

/-- **Corollary 4, first item: Gaussians and powers.**  For `d ≥ 2` the expected term, with the
coefficient `β_d = (d-2)/(3d)`, is right for determinants with the density `e^{-a|x|²}`, `a > 0`,
and with the density `(1+|x|²)^{-s}`, `s > d/2`, `s ≠ d`.

Sanity check: `s > d/2` is the condition for `ρ ∈ L¹`; for `s = d` the statement is false
(`FishEyeDet`). -/
def GaussianAndPowerDet : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ a : ℝ, 0 < a → ExpectedTermDet .whole (gaussDensity d a)) ∧
    ∀ s : ℝ, (d : ℝ) / 2 < s → s ≠ d → ExpectedTermDet .whole (powerDensity d s)

/-- **Corollary 4, second item: the density `(1+|x|²)^{-d}` and its cut-offs.**  Let `d ≥ 2`.

1. For `ρ = (1+|x|²)^{-d}` the set of the limit points of `(T_S(ρ_N) - B(ρ_N))/P(ρ_N)`, `∫ρ_N` an
   integer, is the interval `[β_d - q_d/2, β_d + q_d]`, `q_d = 2(d²-1)/(3d²(d+2))`.
2. The same is true for the fish-eye density `ρ_∞ = 2^d L₀ (1+|x|²)^{-d}`.  (The factor changes the
   parameter `N`, and with it the set of the `N` for which the number of particles is an integer.)
3. For the densities `ρ_R`, `R > 1`, which have Gaussian decay, it is
   `[β_d - q_d θ_R/2, β_d + q_d θ_R]`.
4. So the expected term is wrong for determinants with these densities.

Sanity check: `[7/135, 31/135]` for `d = 3`, where `β_3 = 15/135`, and `[-1/16, 1/8]` for `d = 2`,
where `β_2 = 0`. -/
def FishEyeDet : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    LimitPointsDet .whole (powerDensity d d) =
      Icc (expectedCoeff d - qCoeff d / 2) (expectedCoeff d + qCoeff d) ∧
    LimitPointsDet .whole (fishEye d) =
      Icc (expectedCoeff d - qCoeff d / 2) (expectedCoeff d + qCoeff d) ∧
    (∀ R : ℝ, 1 < R → LimitPointsDet .whole (cutFishEye d R) =
      Icc (expectedCoeff d - qCoeff d * thetaCoeff d R / 2)
        (expectedCoeff d + qCoeff d * thetaCoeff d R)) ∧
    ¬ ExpectedTermDet .whole (powerDensity d d) ∧ ¬ ExpectedTermDet .whole (fishEye d) ∧
      ∀ R : ℝ, 1 < R → ¬ ExpectedTermDet .whole (cutFishEye d R)

/-- **Corollary 4, third item.**  For every `d ≥ 2` there is a radial density `ρ ∈ 𝒟` whose closed
orbits have positive measure, with actions bounded from below by a positive constant, such that the
expected term is right for determinants (compare `ConverseFails`). -/
def ConverseDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ρ : Pos d → ℝ, Radial ρ ∧ ClassD ρ ∧ ActionGap .whole (potential ρ) ∧
    0 < liouville .whole (potential ρ) (closedPts (potential ρ)) ∧ ExpectedTermDet .whole ρ

/-- **Gaussian densities, `n` orbitals: the second term is right and the third one is wrong.**  Let
`d ≥ 2`, `a > 0`, `ρ = e^{-a|x|²}`, and let `h ↓ 0` through the `h` for which `h^{-d}∫ρ` is an
integer.

1. `T_{S,h}(ρ) = B(ρ) + h² β_d P(ρ) + o(h²)`.
2. `limsup h^{-5/2} ( T_{S,h}(ρ) - B(ρ) - h² β_d P(ρ) ) > 0`.
3. For no real number `c` is `T_{S,h}(ρ) = B(ρ) + h² β_d P(ρ) + c h⁴ + o(h⁴)`.

Parts 2 and 3 are those of `Fourth.GaussianDet`, and they follow from `T ≤ T_S`.  Part 1 needs
`MainUpperBound`.  It shows that part 3 does not hold for the trivial reason of
`Fourth.SecondOrderFirstDet`. -/
def GaussianTwoOrders : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a →
    (Fourth.restDet .whole (gaussDensity d a)
      =o[detNhdsZero .whole (gaussDensity d a)] fun h : ℝ => h ^ 2) ∧
    0 < Fourth.limsupOrderDet .whole (gaussDensity d a) (5 / 2) ∧
    Fourth.EveryCoefficientFailsDet .whole (gaussDensity d a)

/-! ## 6. Corollary 5: atomic units, two spin states

`Fourth.Atomic.TSInf` is the lowest energy of determinants of spin orbitals for the kinetic operator
`-½Δ` on `L²(ℝ³; ℂ²)`, the Kohn-Sham kinetic energy, in `[0,∞]`; `TS` is its real value.  `TInf`,
`T` are the same for mixed states. -/

namespace Atomic

open NextOrder.Fourth.Atomic

/-- `N → ∞` through the real numbers for which the number `∫ρ_N` of electrons is an integer. -/
def natAtTop (ρ : Pos 3 → ℝ) : Filter ℝ :=
  atTop ⊓ 𝓟 {N : ℝ | ∃ n : ℕ, ∫ x, scaled ρ N x = n}

/-- **Corollary 5.**  Electrons in `ℝ³` with the kinetic operator `-½Δ` and two spin states,
`ρ ∈ 𝒟`, and an integer number `∫ρ_N` of electrons, even or odd.

1. There are such `N → ∞`.  For all of them `T[ρ_N] ≤ T_S[ρ_N] < ∞`, and the integrals `∫ρ`,
   `∫ρ^{5/3}`, `∫|∇ρ|²/ρ` converge.
2. As `N → ∞` through these numbers
   `T_S[ρ_N] = N c_TF ∫ρ^{5/3} + N^{1/3} { (1/72) ∫|∇ρ|²/ρ + m_h(ρ/2) } + o(N^{1/3})`, with
   `c_TF = (3/10)(3π²)^{2/3}` and `h = N^{-1/3}`.

For the upper bound with an even number of electrons take each orbital of a determinant with the
density `ρ_N/2` twice.  For `2k+1` electrons take `k+1` orbitals with spin up and the density
`(k+1)/(2k+1) ρ_N`, and `k` orbitals with spin down and the density `k/(2k+1) ρ_N`. -/
def ExpansionAtomicDet : Prop :=
  ∀ ρ : Pos 3 → ℝ, ClassD ρ →
    ((natAtTop ρ).NeBot ∧
      (∀ N : ℝ, 0 < N → (∃ n : ℕ, ∫ x, scaled ρ N x = n) →
        TInf (scaled ρ N) ≤ TSInf (scaled ρ N) ∧ TSInf (scaled ρ N) ≠ ⊤) ∧
      Integrable ρ ∧ Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) ∧
        Integrable fun x => ‖gradient ρ x‖ ^ 2 / ρ x) ∧
    ((fun N : ℝ => TS (scaled ρ N) - (N * cTF * bulkInt ρ + N ^ (1 / 3 : ℝ) *
        (1 / 72 * gradInt ρ + mh .whole (potential (mult (1 / 2) ρ)) (N ^ (-(1 / 3) : ℝ)))))
      =o[natAtTop ρ] fun N : ℝ => N ^ (1 / 3 : ℝ))

/-- **Gaussian densities in atomic units.**  Let `ρ = (a/π)^{3/2} e^{-a|x|²}`, `∫ρ = 1`.  For
`N = 1, 2, 3, …` electrons
`T_S[ρ_N] = N c_TF ∫ρ^{5/3} + N^{1/3} (1/72) ∫|∇ρ|²/ρ + o(N^{1/3})` as `N → ∞`.

This is the statement that `Fourth.Atomic.GaussianAtomicDet` does not contain.  That one says, for
the same numbers `N`, that every coefficient of the next term fails; by this one it does not fail
for the trivial reason that the first two terms are wrong. -/
def GaussianAtomicNat : Prop :=
  ∀ a : ℝ, 0 < a → (fun N : ℕ => restNDet (gaussian a) N)
    =o[atTop] fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)

/-- The density `(4/π²)(1+|x|²)^{-3}` on `ℝ³`, with integral `1`. -/
noncomputable def powerThree : Pos 3 → ℝ :=
  fun x => 4 / Real.pi ^ 2 * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ)

/-- `(T_S[ρ_N] - N c_TF ∫ρ^{5/3}) / (N^{1/3} ∫|∇ρ|²/ρ)`.  The expected limit is `1/72`. -/
noncomputable def coefficientDet (ρ : Pos 3 → ℝ) (N : ℝ) : ℝ :=
  (TS (scaled ρ N) - N * cTF * bulkInt ρ) / (N ^ (1 / 3 : ℝ) * gradInt ρ)

/-- **The density `ρ = (4/π²)(1+|x|²)^{-3}` in atomic units**, with `∫ρ = 1`, so that `ρ_N` has `N`
electrons.

1. The quotient `(T_S[ρ_N] - N c_TF ∫ρ^{5/3}) / (N^{1/3} ∫|∇ρ|²/ρ)` is bounded for large integers
   `N`; so no limit point at infinity is lost.
2. The set of its limit points for `N = 1, 2, 3, … → ∞` is `[7/15 · 1/72, 31/15 · 1/72]`.
3. The even numbers `N = 2k` have the same limit points.

The expected value is `1/72`. -/
def PowerAtomicNat : Prop :=
  ∫ x, powerThree x = 1 ∧
  (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, |coefficientDet powerThree N| ≤ C) ∧
  {L : ℝ | MapClusterPt L atTop fun N : ℕ => coefficientDet powerThree N} =
    Icc (7 / 15 * (1 / 72)) (31 / 15 * (1 / 72)) ∧
  {L : ℝ | MapClusterPt L atTop fun k : ℕ => coefficientDet powerThree (2 * (k : ℝ))} =
    Icc (7 / 15 * (1 / 72)) (31 / 15 * (1 / 72))

end Atomic

/-! ## 7. Corollary 7: constants that do not depend on the density, for large `N` -/

/-- **Corollary 7.**  Let `d ≥ 2`, and let `ρ ∈ 𝒟`, or let `ρ` be smooth, positive, periodic and not
constant.  There is `N₀`, which depends on `ρ`, such that for all `N ≥ N₀` for which `∫ρ_N` is an
integer (periodic case: for all `N ≥ N₀`, per cell)

`B(ρ_N) + (d-3)/(3d) P(ρ_N) < T_S(ρ_N) < B(ρ_N) + (1/3) P(ρ_N)`.

In particular `T_S(ρ_N) > B(ρ_N)` for `d ≥ 3`.

Sanity check: a density in `𝒟` is never constant, so the condition is empty for it.  This is
asymptotic; it is no bound of `T_S` for a given density.  The upper bound is false if it is asked
for all `N` in place of `N ≥ N₀` (`uniformBound_not_from_one` in `Results/Further.lean`). -/
def UniformBoundsDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClassD g ρ →
    (g = .whole ∨ ∃ x y, ρ x ≠ ρ y) →
      ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → (slowGeom d g N).IntegerMass (slow ρ N) →
        energyB (slowGeom d g N) (slow ρ N) +
            ((d : ℝ) - 3) / (3 * d) * energyP (slowGeom d g N) (slow ρ N) <
          energyTDet (slowGeom d g N) (slow ρ N) ∧
        energyTDet (slowGeom d g N) (slow ρ N) <
          energyB (slowGeom d g N) (slow ρ N) + 1 / 3 * energyP (slowGeom d g N) (slow ρ N) ∧
        (3 ≤ d → energyB (slowGeom d g N) (slow ρ N) < energyTDet (slowGeom d g N) (slow ρ N))

/-! ## 8. Corollary 1: pure states -/

section Pure

variable {d n : ℕ}

/-- `Ψ ∈ H¹(ℝ^{dn})` is a function of the positions `x = (x_1, …, x_n)`, `x_i ∈ ℝ^d`, and `G i j` is
its weak derivative with respect to the coordinate `j` of the particle `i`: all these functions are
square integrable, and `∫ (∂_{i,j} φ) Ψ = - ∫ φ G_{i,j}` for every test function
`φ ∈ C_c^∞(ℝ^{dn})`.  It is `Kinetic.IsWeakGradient` for functions of `n` positions.

`Pi.single i (EuclideanSpace.single j 1)` is the unit vector in the direction of the coordinate `j`
of the particle `i`. -/
structure IsWaveGradient (Ψ : (Fin n → Pos d) → ℂ) (G : Fin n → Fin d → (Fin n → Pos d) → ℂ) :
    Prop where
  /-- `Ψ ∈ L²`. -/
  memLp : MemLp Ψ 2 volume
  /-- `∂_{i,j} Ψ ∈ L²`. -/
  memLp_grad : ∀ i j, MemLp (G i j) 2 volume
  /-- Integration by parts against every test function. -/
  integral_eq : ∀ (i : Fin n) (j : Fin d) (φ : (Fin n → Pos d) → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ →
      ∫ x, (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1))) • Ψ x = - ∫ x, φ x • G i j x

/-- The kinetic energy `∑_i ∫ |∇_i Ψ|²` of a function of `n` positions, `∞` if `Ψ ∉ H¹`.  The weak
gradient is unique almost everywhere, so the infimum is over one value or over the empty set. -/
noncomputable def waveEnergy (Ψ : (Fin n → Pos d) → ℂ) : ℝ≥0∞ :=
  ⨅ (G : Fin n → Fin d → (Fin n → Pos d) → ℂ) (_ : IsWaveGradient Ψ G),
    ∑ i, ∑ j, ∫⁻ x, ‖G i j x‖ₑ ^ 2

/-- `Ψ` is a **pure state** of `n` fermions with the density `ρ`: `Ψ ∈ L²(ℝ^{dn})`, `∫|Ψ|² = 1`, `Ψ`
is antisymmetric, and `∑_i ∫_{x_i ∈ A} |Ψ|² = ∫_A ρ` for every Borel set `A`: the expected number of
particles in `A`.

As in `Kinetic.Admissible` the density is expressed by integrals over sets. -/
structure IsPureState (Ψ : (Fin n → Pos d) → ℂ) (ρ : Pos d → ℝ) : Prop where
  /-- `Ψ ∈ L²`. -/
  memLp : MemLp Ψ 2 volume
  /-- `Ψ(x_{π(1)}, …, x_{π(n)}) = sign(π) Ψ(x_1, …, x_n)` for every permutation `π`. -/
  antisymm : ∀ π : Equiv.Perm (Fin n), ∀ᵐ x : Fin n → Pos d,
    Ψ (fun i => x (π i)) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ x
  /-- `∫ |Ψ|² = 1`. -/
  normalized : ∫⁻ x, ‖Ψ x‖ₑ ^ 2 = 1
  /-- The density of `Ψ` is `ρ`. -/
  density : ∀ A : Set (Pos d), MeasurableSet A →
    ∑ i, ∫⁻ x in {x : Fin n → Pos d | x i ∈ A}, ‖Ψ x‖ₑ ^ 2 = ∫⁻ x in A, ENNReal.ofReal (ρ x)

/-- **The lowest kinetic energy of pure states** `T_pure(ρ) ∈ [0,∞]`: the infimum of
`∑_i ∫ |∇_i Ψ|²` over all `n` and all antisymmetric normalised `Ψ ∈ L²(ℝ^{dn})` with the density
`ρ`.  Whole space, one spin state, kinetic operator `-Δ`.  Only `n = ∫ρ` contributes. -/
noncomputable def kineticPureE (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (Ψ : (Fin n → Pos d) → ℂ) (_ : IsPureState Ψ ρ), waveEnergy Ψ

/-- `T_pure(ρ)` as a real number, `0` if it is infinite. -/
noncomputable def energyTPure (ρ : Pos d → ℝ) : ℝ := (kineticPureE ρ).toReal

end Pure

/-- **`T(ρ) ≤ T_pure(ρ) ≤ T_S(ρ)`** in the whole space, in `[0,∞]`, for every function `ρ`.

The first inequality: the one-particle density matrix `γ` of an antisymmetric function satisfies
`0 ≤ γ ≤ 1` (the Pauli principle) and has the same density and the same energy.  The second one: a
Slater determinant `(n!)^{-1/2} det u_i(x_j)` is a pure state with the density `∑|u_i|²` and the
energy `∑ ∫|∇u_i|²`. -/
def PureBetween : Prop :=
  ∀ (d : ℕ) (ρ : Pos d → ℝ),
    kineticE .whole ρ ≤ kineticPureE ρ ∧ kineticPureE ρ ≤ kineticDetE .whole ρ

/-- **Corollary 1.**  Let `d ≥ 2` and `ρ ∈ 𝒟`, and consider the `N` for which `∫ρ_N` is an integer.

1. `T_pure(ρ_N) < ∞` for `N > 0`.
2. `T_pure(ρ_N) = B(ρ_N) + N^{1-2/d} { β_d P(ρ) + m_h(ρ) } + o(N^{1-2/d})` as `N → ∞`,
   `h = N^{-1/d}`, the same expansion as for `T` and `T_S`.
3. Corollary 7 is true for `T_pure`: for all large `N`
   `B(ρ_N) + (d-3)/(3d) P(ρ_N) < T_pure(ρ_N) < B(ρ_N) + (1/3) P(ρ_N)`.  For `d ≥ 3` the lower bound
   contains `T_pure(ρ_N) > B(ρ_N)` (`energyB_lt_energyTPure`). -/
def PureStates : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ →
    (∀ N : ℝ, 0 < N → Geom.whole.IntegerMass (slow ρ N) → kineticPureE (slow ρ N) ≠ ⊤) ∧
    ((fun N : ℝ => energyTPure (slow ρ N) - (energyB .whole (slow ρ N) +
        N ^ (1 - 2 / d : ℝ) * (expectedCoeff d * energyP .whole ρ +
          mh .whole (potential ρ) (N ^ (-(1 / d) : ℝ)))))
      =o[detAtTop .whole ρ] fun N : ℝ => N ^ (1 - 2 / d : ℝ)) ∧
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → Geom.whole.IntegerMass (slow ρ N) →
      energyB .whole (slow ρ N) + ((d : ℝ) - 3) / (3 * d) * energyP .whole (slow ρ N) <
        energyTPure (slow ρ N) ∧
      energyTPure (slow ρ N) < energyB .whole (slow ρ N) + 1 / 3 * energyP .whole (slow ρ N)

/-! ## 9. Facts that show that the definitions have the intended meaning -/

/-- **The restrictions in `ClassD` play no role.**  The class is the same if in (R1) `δ > 0` is
arbitrary, if `1+|x|` is replaced by `⟨x⟩ = √(1+|x|²)`, and if in (R2) `ε > 0` and `r₀` are
arbitrary. -/
def ClassDForms : Prop :=
  ∀ (d : ℕ) (ρ : Pos d → ℝ), ClassD ρ ↔
    ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
    (∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ x,
      √(1 + ‖x‖ ^ 2) ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ C * ρ x ^ (1 - δ)) ∧
    ∃ ε r₀ : ℝ, 0 < ε ∧ ∀ x, r₀ ≤ ‖x‖ → inner ℝ x (gradient ρ x) ≤ -(d + ε) * ρ x

/-- **`𝒟` is contained in the class of the paper**: for `ρ ∈ 𝒟` the density is bounded and
`√ρ ∈ H¹(ℝ^d)`.  So all theorems of the paper on `T` apply. -/
def ClassDInClass : Prop :=
  ∀ (d : ℕ) (ρ : Pos d → ℝ), ClassD ρ → InClass .whole ρ

/-- (R2), integrated along rays: `ρ(x) ≤ C (1+|x|)^{-d-ε}` for some `ε > 0`. -/
def ClassDDecay : Prop :=
  ∀ (d : ℕ) (ρ : Pos d → ℝ), ClassD ρ →
    ∃ ε C : ℝ, 0 < ε ∧ ∀ x, ρ x ≤ C * (1 + ‖x‖) ^ (-(d + ε) : ℝ)

/-- **`𝒟` is closed** under sums, products and positive multiples. -/
def ClassDClosed : Prop :=
  ∀ (d : ℕ) (ρ σ : Pos d → ℝ), ClassD ρ → ClassD σ →
    ClassD (fun x => ρ x + σ x) ∧ ClassD (fun x => ρ x * σ x) ∧ ∀ c : ℝ, 0 < c → ClassD (mult c ρ)

/-- **What is in `𝒟`**, `d ≥ 1`:

1. the Gaussians `e^{-a|x|²}`, `a > 0`, and the Gaussians `e^{-(x-b)·A(x-b)}` with an arbitrary
   centre `b` and an arbitrary matrix `A` with `x·Ax > 0` for `x ≠ 0` (with `ClassDClosed`: all
   finite sums of them);
2. `exp(-⟨x⟩^p)`, `p > 0`, `⟨x⟩ = (1+|x|²)^{1/2}`;
3. `(1+|x|²)^{-s}` exactly for `s > d/2`;
4. the fish-eye density and its cut-offs `ρ_R`, `R ≥ 1`. -/
def ClassDExamples : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ a : ℝ, 0 < a → ClassD (gaussDensity d a)) ∧
    (∀ (A : Pos d →L[ℝ] Pos d) (b : Pos d), (∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) →
      ClassD fun x => Real.exp (-inner ℝ (x - b) (A (x - b)))) ∧
    (∀ p : ℝ, 0 < p → ClassD fun x : Pos d => Real.exp (-(1 + ‖x‖ ^ 2) ^ (p / 2))) ∧
    (∀ s : ℝ, ClassD (powerDensity d s) ↔ (d : ℝ) / 2 < s) ∧
    ClassD (fishEye d) ∧
    ∀ R : ℝ, 1 ≤ R → ClassD (cutFishEye d R)

/-- **Theorem 10.1 with a density in `𝒟`**: `ConverseFails` with the class `𝒟` in place of
`InClass .whole`.  The expected term is here the one for `T`.

The density in the Lean proof has the properties of Theorem 10.1, but it is not the one that Section
10 of the paper constructs.  That the density of the paper is in `𝒟` too is proved in the text only
(the last item of the printed Proposition 1.2(i)). -/
def ConverseInClassD : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ρ : Pos d → ℝ, Radial ρ ∧ ClassD ρ ∧ ActionGap .whole (potential ρ) ∧
    0 < liouville .whole (potential ρ) (closedPts (potential ρ)) ∧ ExpectedTerm .whole ρ

/-- **All energies are finite** for `ρ ∈ 𝒟`, `d ≥ 2`: `T`, `B`, `P` for all `N > 0` and `h > 0`, and
`T_S` for those for which the number of particles is an integer. -/
def FiniteWhole : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ →
    Finite3 .whole ρ ∧
    (∀ N : ℝ, 0 < N → Finite3 .whole (slow ρ N) ∧
      (Geom.whole.IntegerMass (slow ρ N) → kineticDetE .whole (slow ρ N) ≠ ⊤)) ∧
    ∀ h : ℝ, 0 < h → Finite3 .whole (mult (h ^ d)⁻¹ ρ) ∧
      (Geom.whole.IntegerMass (mult (h ^ d)⁻¹ ρ) → kineticDetE .whole (mult (h ^ d)⁻¹ ρ) ≠ ⊤)

/-- **The limits for determinants in elementary terms**, for `ρ ∈ 𝒟`.

1. `0 < ∫ρ < ∞`, and the limits `N → ∞` and `h ↓ 0` are not limits over the empty set.
2. A property is true for the `h` of the limit `detNhdsZero` if and only if there is `h₀ > 0` such
   that it is true for all `0 < h < h₀` for which `h^{-d} ∫ρ` is an integer.
3. A property is true for the `N` of the limit `detAtTop` if and only if there is `N₀` such that it
   is true for all `N ≥ N₀` for which `N ∫ρ` is an integer. -/
def LimitsMean : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ρ : Pos d → ℝ, ClassD ρ →
    (Integrable ρ ∧ 0 < ∫ x, ρ x ∧ (detAtTop .whole ρ).NeBot ∧ (detNhdsZero .whole ρ).NeBot) ∧
    (∀ p : ℝ → Prop, (∀ᶠ h in detNhdsZero .whole ρ, p h) ↔
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ n : ℕ, (h ^ d)⁻¹ * ∫ x, ρ x = n → p h) ∧
    ∀ p : ℝ → Prop, (∀ᶠ N in detAtTop .whole ρ, p N) ↔
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ n : ℕ, N * ∫ x, ρ x = n → p N

/-- **What the main proposition says**, for one density `ρ` of the class of the paper, `d ≥ 2`; `ρ`
need not be in `𝒟`.  The following are equivalent: `T_{S,h}(ρ) ≤ T_h(ρ) + o(h²)`;
`T_{S,h}(ρ) - T_h(ρ) = o(h²)`; the expansion of `T_{S,h}(ρ)` with the same `m_h` as for `T`; the
existence of orbitals with an energy `≤ T(ρ_N) + o(N^{1-2/d})`. -/
def UpperBoundMeans : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, InClass .whole ρ →
    (UpperBoundDet ρ ↔ (fun h : ℝ => semiTDet .whole h ρ - semiT .whole h ρ)
      =o[detNhdsZero .whole ρ] fun h : ℝ => h ^ 2) ∧
    (UpperBoundDet ρ ↔ ExpansionDet .whole ρ) ∧
    (UpperBoundDet ρ ↔ OrbitalsBelow ρ)

/-! ## 10. The lists -/

/-- **The theorem and its corollaries.**  The list is equivalent to `MainUpperBound`
(`oneTargets_iff_main`).  It is proved: `oneTargets` in `Results/Main.lean`. -/
def OneTargets : Prop :=
  TheoremOne ∧ OrbitalsExist ∧ PureStates ∧ LimitPointsWholeDet ∧ CriterionWholeDet ∧
    GaussianAndPowerDet ∧ FishEyeDet ∧ ConverseDet ∧ GaussianTwoOrders ∧
    Atomic.ExpansionAtomicDet ∧ Atomic.GaussianAtomicNat ∧ Atomic.PowerAtomicNat ∧
    UniformBoundsDet

/-- **The facts about the definitions.**  They do not depend on `MainUpperBound`, and they are
proved (`oneAuxiliary`). -/
def OneAuxiliary : Prop :=
  ClassDForms ∧ ClassDInClass ∧ ClassDDecay ∧ ClassDClosed ∧ ClassDExamples ∧ ConverseInClassD ∧
    FiniteWhole ∧ LimitsMean ∧ UpperBoundMeans ∧ PureBetween

end NextOrder.OneTheorem
