/-
The fourth-order term of the kinetic energy at prescribed density: the statement file.
Definitions and `Prop`s only.  Nothing is proved here and nothing is assumed.
-/
module

public import NextOrder.Statement

/-!
# The fourth-order term of the kinetic energy: definitions and statements (Part III of the paper)

This file continues `NextOrder/Statement.lean` and uses its definitions and conventions.  It
contains definitions and closed propositions `def NAME : Prop`, and no theorem.

## The question

Let `h = N^{-1/d}` and `T_h(ρ) = h^{d+2} T(h^{-d}ρ) = T(ρ_N)/N` with `ρ_N(x) = ρ(N^{-1/d} x)`.  The
formal gradient expansion is

`T_h(ρ) = B(ρ) + h² β_d P(ρ) + h⁴ T₄(ρ) + ...`,

where `T₄` is the coefficient of Hodges (`hodgesCoeff`).  In particle numbers the third term is
`N^{1-4/d} T₄`, which is `N^{-1/3} T₄` for `d = 3`.  Parts I and II say for which densities the
second term is right.  Here the question is asked for densities for which the second term **is**
right.  This condition matters: if the second term is wrong, then no expansion through `h⁴` can
hold, for a trivial reason (`SecondOrderFirst`).  So every statement below which says that all
coefficients of `h⁴` are wrong contains the statement that the second term is right.

## Where is what

| Theorem | Here | Content |
|---|---|---|
| G | `GaussianHalfOrder` | Gaussian densities: the error is at least of the order `h^{5/2}` |
| G | `GaussianEveryCoefficient` | second term right, every coefficient of `h⁴` wrong |
| G | `Atomic.GaussianAtomic` | the same for `d = 3` in atomic units, two spin states, integer `N` |
| R | `DiscsThirdOrder` | a periodic array of discs, `d = 2`: error at least of the order `h³` |
| R | `RodsEveryCoefficient` | parallel rods, `d = 3`: error at least of the order `h^{7/2}`, |
|   |                        | second term right, every coefficient of `h⁴` wrong |
| E | `OneVariable` | periodic densities of one variable: the expansion through `h⁴` with |
|   |               | the coefficient of Hodges is right, remainder `O(h⁵)` |

`FourthTargets` is the conjunction of these six statements.  `FourthAuxiliary` is the conjunction of
the facts that show that the definitions of this file mean what they should: the properties and
values of `T₄`, the meaning of the orders of the error, the densities of Theorem R.  As in
`NextOrder/Statement.lean`, this part is complete only when both lists are proved.

Both lists are proved, in `NextOrder/Fourth/Results/Main.lean`: `fourthTargets`, `fourthAuxiliary`,
and one theorem for each result.  Two facts that the reviewers asked for are not in the lists.  They
are theorems in `NextOrder/Fourth/Results/Further.lean`: Theorem G along integer particle numbers
for every `d ≥ 2`, and `T₄ > 0` for `d = 3` and every periodic density that is not constant.

## What else has to be read

From `NextOrder/Statement.lean`: `Geom`, `kineticE`, `bulkE`, `gradE`, `energyT`, `energyB`,
`energyP`, `expectedCoeff`, `slow`, `slowGeom`, `mult`, `ExpectedTerm`, `InClass`, `L0`,
`gaussDensity`, `semiT`; and what these use from the first project (`Kinetic/Statement.lean`).
`potential` occurs only in `RodsExplicit`.  The flow, the closed orbits and the sign exponent occur
in no statement of this file, although the closed orbits are the reason for Theorems G and R.

## Not stated here

* An upper bound for `T_h` at these orders, except in Theorem E.  So it is not said that the true
  error has the orders `h^{5/2}`, `h³`, `h^{7/2}`.  What is said: for some `c > 0` it is larger than
  `c h^{5/2}` (`c h³`, `c h^{7/2}`) for arbitrarily small `h`.
* That the second term is right for the discs of `DiscsThirdOrder` (`d = 2`).  This is not known.
* That `T₄` is the formal coefficient.  This is a computation with the heat kernel or with the
  resolvent of `-h²Δ - u`, outside of Lean.  Theorem E says that it is the true coefficient for
  densities of one variable.
* Other densities with closed orbits, sets of densities, numerical constants.

## Conventions

* `N = h^{-d}`.  The number of particles of `ρ_N` is `N ∫ρ`, in the periodic case per cell.  So `N`
  itself is the number of particles only if `∫ρ = 1`, as in Section 6.
* `h ↓ 0` is the filter `𝓝[>] 0`, so `1/h` and `N = h^{-d}` run through all real numbers.  For
  Gaussian densities, a statement `0 < limsup` for real `h` implies the one for integer particle
  numbers (`IntegersSuffice`, for the whole space); the reason is that `s ↦ T(sρ)` is convex.  The
  statement in atomic units contains it.
* `limsup` is taken in `EReal = [-∞,∞]`.  No upper bound of these orders is known, so it could be
  `⊤`; this makes no difference for the statements `0 < limsup`.
* `energyT` is a real number, with the value `0` if the energy is infinite.  This does not happen
  for the densities of this file: `Expansion` in `NextOrder/Statement.lean` says that `T`, `B`, `P`
  are finite for `ρ` and for `h^{-d}ρ`.  For `T` such a value could not help a proof of
  `0 < limsup`: it would make `rest` negative.  For `B` and `P` the value `0` would help.  So it is
  essential that they are finite, and this is a part of `Expansion`.
* `h ^ (κ : ℝ)` is the usual power, because `h > 0` along the filter.
* `f =O[l] g` means `|f| ≤ C|g|` eventually, for some `C`; `f =o[l] g` means `|f| ≤ ε|g|`
  eventually, for every `ε > 0`.
* Coordinates: `x 0`, `x 1`, `x 2` in Lean are `x₁`, `x₂`, `x₃` in the comments.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder.Fourth

open Kinetic (Pos OneBody)

/-! ## 1. The formal coefficient of `h⁴` -/

section Coefficient

variable {d : ℕ}

/-- The Laplace operator `Δf(x) = ∑_j ∂_j² f(x)`.  It is Mathlib's Laplacian (`LaplacianAgrees`). -/
noncomputable def lap (f : Pos d → ℝ) (x : Pos d) : ℝ :=
  ∑ j : Fin d, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]

/-- The integrand of `T₄` without the constant:
`ρ^{1-2/d} { (Δρ/ρ)² - (d+6)/(2(d+1)) (Δρ/ρ) |∇ρ|²/ρ² + (1/d) |∇ρ|⁴/ρ⁴ }`. -/
noncomputable def hodgesDensity (ρ : Pos d → ℝ) (x : Pos d) : ℝ :=
  ρ x ^ (1 - 2 / d : ℝ) *
    ((lap ρ x / ρ x) ^ 2
      - ((d : ℝ) + 6) / (2 * (d + 1)) * (lap ρ x / ρ x) * (‖gradient ρ x‖ / ρ x) ^ 2
      + 1 / d * (‖gradient ρ x‖ / ρ x) ^ 4)

/-- **The formal fourth-order coefficient** (Hodges 1973 for `d = 3`), over `ℝ^d` or over one cell:

`T₄(ρ) = (d-2)(d+1)/(360 d) · L₀^{2/d} · ∫ ρ^{1-2/d} { (Δρ/ρ)² - (d+6)/(2(d+1)) (Δρ/ρ)|∇ρ|²/ρ²
  + (1/d)|∇ρ|⁴/ρ⁴ } dx`.

It is the coefficient of `h⁴` in the formal expansion of `T_h`: with the formal expansion
`p₀ + h²p₂ + h⁴p₄` of `h^d Tr(-h²Δ-u)_-`, one has
`T₄ = -p₄(u₀) + ½ ∫ (δp₂/δu)²/p₀''(u₀)` at `p₀'(u₀) = ρ`.  Units: no spin, kinetic operator `-Δ`.

Conventions: the integral is a Bochner integral, with the value `0` if it diverges.  It converges
for smooth positive periodic densities and for Gaussians in dimension `d ≥ 3` (`HodgesFinite`).
For `d = 2` it diverges for Gaussians, but there the factor `d-2` is `0`.

Sanity checks.  For `d = 3` the numbers are `1, -9/8, 1/3` and the constant is `1/(450 c_TF)`
(`HodgesThree`).  For `d = 2` and for constant `ρ` the value is `0` (`HodgesVanishes`).
`T₄(e^{-|x|²}) = (1/5)(3π)^{3/2}(6π²)^{-2/3} = 0.38089...` for `d = 3` (`HodgesGaussian`).

How sure is the formula?  For `d = 3` it is the one in print.  For other `d` it was derived outside
of Lean and compared numerically, for `d = 2, ..., 7`.  Theorem E (`OneVariable`) says that it is
the true coefficient for densities of one variable, for every `d ≥ 2`.  This does not test the
formula completely: for `ρ = r(x₁)` an integration by parts gives
`∫ r^{-2-2/d} r'² r'' = ((2+2/d)/3) ∫ r^{-3-2/d} r'⁴`, so there the last two of the three numbers
can be changed together.  In Theorems G and R the value of `T₄` plays no role. -/
noncomputable def hodgesCoeff (g : Geom) (ρ : Pos d → ℝ) : ℝ :=
  ((d : ℝ) - 2) * (d + 1) / (360 * d) * L0 d ^ (2 / d : ℝ) * ∫ x in g.cell d, hodgesDensity ρ x

end Coefficient

/-! ## 2. The expansion and the size of the error -/

section Expansions

variable {d : ℕ}

/-- `T_h(ρ) - B(ρ) - h² β_d P(ρ)`: what is left after the two terms of the expected expansion.

The second term is right (`ExpectedTerm`) if and only if this is `o(h²)` (`SecondOrderMeans`). -/
noncomputable def rest (g : Geom) (ρ : Pos d → ℝ) (h : ℝ) : ℝ :=
  semiT g h ρ - (energyB g ρ + h ^ 2 * (expectedCoeff d * energyP g ρ))

/-- **The expansion through fourth order with the coefficient `c`**:
`T_h(ρ) = B(ρ) + h² β_d P(ρ) + c h⁴ + o(h⁴)` as `h ↓ 0`.

Multiplied by `N = h^{-d}` this is
`T(ρ_N) = B(ρ_N) + β_d P(ρ_N) + c N^{1-4/d} + o(N^{1-4/d})` as `N → ∞` (`InParticleNumbers`). -/
def FourthOrder (g : Geom) (ρ : Pos d → ℝ) (c : ℝ) : Prop :=
  (fun h : ℝ => rest g ρ h - c * h ^ 4) =o[𝓝[>] 0] fun h : ℝ => h ^ 4

/-- No coefficient is right: `FourthOrder g ρ c` is false for every real number `c`.

This says something new only together with `ExpectedTerm g ρ` (`SecondOrderFirst`). -/
def EveryCoefficientFails (g : Geom) (ρ : Pos d → ℝ) : Prop := ∀ c : ℝ, ¬ FourthOrder g ρ c

/-- `limsup_{h ↓ 0} h^{-κ} (T_h(ρ) - B(ρ) - h² β_d P(ρ))` in `[-∞,∞]`.

If it is positive for some `κ < 4`, then every coefficient of `h⁴` is wrong (`OrderBelowFour`). -/
noncomputable def limsupOrder (g : Geom) (ρ : Pos d → ℝ) (κ : ℝ) : EReal :=
  limsup (fun h : ℝ => ((rest g ρ h / h ^ κ : ℝ) : EReal)) (𝓝[>] 0)

end Expansions

/-! ## 3. Theorem G: Gaussian densities -/

/-- **Theorem G.**  For every `d ≥ 2` and `a > 0` the density `ρ = e^{-a|x|²}` on `ℝ^d` satisfies
`limsup_{h ↓ 0} h^{-5/2} ( T_h(ρ) - B(ρ) - h² β_d P(ρ) ) > 0`.

In particle numbers: `T(ρ_N) - B(ρ_N) - β_d P(ρ_N) ≥ c N^{1-5/(2d)}` for some `c > 0` and
arbitrarily large `N`; the power is `N^{1/6}` for `d = 3` and `N^{-1/4}` for `d = 2`.  The orbits
responsible for this close after `k` radial oscillations and `j` turns, `1/2 < j/k < 1/√2`.

Sanity checks.  By `GaussianAndPower` (Theorem 8.5) the second term is right for this `ρ`, so `rest`
is `o(h²)`; this is no contradiction, as `5/2 > 2`.  By scaling the statement for one `a` implies it
for all `a`, and for `α e^{-a|x|²}`.

Numerical, for `d = 3`, `a = 1`: the leading oscillating term of the dual lower bound for `h ↓ 0` is
`-0.1353 h^{5/2} cos(37.004/h - π/4)`.  The circular orbits give in addition a term of the order
`h³` with the larger amplitude `0.59`.  It is the larger one for `1/h < 19`, that is for less than
about `4·10⁴` particles.  So a plot for moderate `h` does not show the first term alone. -/
def GaussianHalfOrder : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a → 0 < limsupOrder .whole (gaussDensity d a) (5 / 2)

/-- **Theorem G, every coefficient.**  For every `d ≥ 2`, `a > 0` and every real `c` the expansion
`T_h = B + h² β_d P + c h⁴ + o(h⁴)` is false for `ρ = e^{-a|x|²}`, although its first two terms are
right.

Sanity check: the first part is `GaussianAndPower`; the second one follows from `GaussianHalfOrder`
and `OrderBelowFour`. -/
def GaussianEveryCoefficient : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a →
    ExpectedTerm .whole (gaussDensity d a) ∧ EveryCoefficientFails .whole (gaussDensity d a)

/-! ## 4. Theorem R: discs in the plane and parallel rods in space -/

/-- The function `w` on the plane, with the period `6` in both variables:

`w(s,t) = 1 + 5 e^{-1/(1-r)}` if `r < 1`, and `w(s,t) = 1` if `r ≥ 1`,

where `r` is the square of the distance of `(s,t)` to the nearest point of `6ℤ²`.

`round u` is the integer nearest to `u`, so `6 * round (s / 6)` is the point of `6ℤ` nearest to `s`.
(If there are two of them, the larger one is taken; there `r ≥ 9`, so the choice plays no role.)

Sanity checks (`RodsExplicit`).  `w` is `1` outside of the discs of radius `1` about the points of
`6ℤ²`; the discs do not overlap.  `1 ≤ w ≤ 1 + 5/e = 2.839...`, and the maximum is at the centres.
`w` is smooth, because `e^{-1/v}` vanishes to infinite order at `v = 0`; this is a part of the
theorems below (`InClass`). -/
noncomputable def rodWell (s t : ℝ) : ℝ :=
  if (s - 6 * round (s / 6)) ^ 2 + (t - 6 * round (t / 6)) ^ 2 < 1 then
    1 + 5 * Real.exp (-1 / (1 - ((s - 6 * round (s / 6)) ^ 2 + (t - 6 * round (t / 6)) ^ 2)))
  else 1

/-- The density `ρ(x) = α w(x₁,x₂)` on `ℝ²`: a periodic array of discs on a constant background. -/
noncomputable def discDensity (α : ℝ) : Pos 2 → ℝ := fun x => α * rodWell (x 0) (x 1)

/-- The density `ρ(x) = α w(x₁,x₂)^{3/2}` on `ℝ³`: a crystal of parallel rods in the direction `x₃`
on a constant background.

The power is chosen such that the potential `W = (ρ/L₀)^{2/3}` is a multiple of `w`
(`RodsExplicit`). -/
noncomputable def rodDensity (α : ℝ) : Pos 3 → ℝ := fun x => α * rodWell (x 0) (x 1) ^ (3 / 2 : ℝ)

/-- **Theorem R, discs in the plane.**  For every `α > 0` the density `ρ = α w(x₁,x₂)` on `ℝ²` is
smooth, positive and `6ℤ²`-periodic, and
`limsup_{h ↓ 0} h^{-3} ( T_h(ρ) - B(ρ) ) > 0`.

(`β_2 = 0`, so `rest` is `T_h - B`; also `T₄ = 0` for `d = 2`.)  In particle numbers the error per
cell is at least of the order `N^{-1/2}`, for arbitrarily large `N`.  The orbits responsible for
this are circles around the centres of the discs.

**Not claimed**: that the second term is right for these densities, that is `T_h - B = o(h²)`.  This
is not known.  If it were wrong, then by `Criterion` the limsup of the order `2` would be positive,
and the statement would follow, as `3 > 2`.

Sanity check: for a constant density `T_h = B`, and there are no closed orbits. -/
def DiscsThirdOrder : Prop :=
  ∀ α : ℝ, 0 < α → InClass (.periodic 6) (discDensity α) ∧
    0 < limsupOrder (.periodic 6) (discDensity α) 3

/-- **Theorem R, parallel rods.**  For every `α > 0` the density `ρ = α w(x₁,x₂)^{3/2}` on `ℝ³`
satisfies:

1. it is smooth, positive and `6ℤ³`-periodic;
2. **the second term is right**: `T_h = B + (h²/9) P + o(h²)`;
3. `limsup_{h ↓ 0} h^{-7/2} ( T_h(ρ) - B(ρ) - (h²/9) P(ρ) ) > 0`;
4. for **no** real number `c` one has `T_h = B + (h²/9) P + c h⁴ + o(h⁴)`.

In particle numbers, per cell of `ρ_N`: the error of the first two terms is at least of the order
`N^{-1/6}` for arbitrarily large `N`, while the expected third term `T₄ N^{-1/3}` is smaller.

Sanity checks.  3. implies 4., since `7/2 < 4` (`OrderBelowFour`).  2. is true because all closed
orbits have `p₃ = 0`, so that they are a null set in `Σ`.  2. and 3. are compatible, since
`7/2 > 2`.  The orbits responsible for 3. are circles around the rods. -/
def RodsEveryCoefficient : Prop :=
  ∀ α : ℝ, 0 < α → InClass (.periodic 6) (rodDensity α) ∧
    ExpectedTerm (.periodic 6) (rodDensity α) ∧
    0 < limsupOrder (.periodic 6) (rodDensity α) (7 / 2) ∧
    EveryCoefficientFails (.periodic 6) (rodDensity α)

/-! ## 5. Theorem E: densities for which the expansion through fourth order is right -/

/-- **Theorem E.**  Let `d ≥ 2`, and let `ρ > 0` be smooth, `Λℤ^d`-periodic and a function of one
coordinate, `ρ(x) = r(x_i)`.  Then

`T_h(ρ) = B(ρ) + h² β_d P(ρ) + h⁴ T₄(ρ) + O(h⁵)` as `h ↓ 0`,

with the coefficient `T₄` of Hodges.  There is no condition on the contrast of `ρ`.

The constant in `O(h⁵)` depends on `ρ`.  The proof gives `h⁵`.  The true size of the remainder
should be `h⁶` for `d ≥ 3`; for `d = 2` it seems to be smaller than every power (numerical).

Sanity checks.  It implies `FourthOrder` with `c = T₄(ρ)` and with no other `c`, and `ExpectedTerm`
(`fourthOrder_of_oneVariable`, `expectedTerm_of_oneVariable` in `Checks/OneVariable.lean`).
An orbit on `Σ` never returns to its starting point: the components of `p` perpendicular to `e_i`
are constant, and if they are `0`, then `p_i² = W > 0` keeps its sign.  So there are no closed
orbits, the reason for Theorems G and R.  For `d = 2` the statement is `T_h = B + O(h⁵)`.  A
numerical computation of the dual lower bound of `T_h`, for `d = 3`, `Λ = 2π` and
`W = 1.3 + 0.55 cos x₁ + 0.25 sin 2x₁`, agrees with `T₄ = 5.5264·10⁻⁴` (per unit length in the
directions `x₂`, `x₃`). -/
def OneVariable : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (Λ : ℝ) (ρ : Pos d → ℝ), InClass (.periodic Λ) ρ →
    (∃ (i : Fin d) (r : ℝ → ℝ), ∀ x, ρ x = r (x i)) →
      (fun h : ℝ => semiT (.periodic Λ) h ρ -
          (energyB (.periodic Λ) ρ + h ^ 2 * (expectedCoeff d * energyP (.periodic Λ) ρ) +
            h ^ 4 * hodgesCoeff (.periodic Λ) ρ))
        =O[𝓝[>] 0] fun h : ℝ => h ^ 5

/-! ## 6. Theorem G for electrons in atomic units

As in `NextOrder/AtomicUnits.lean`: `d = 3`, kinetic operator `-½Δ`, two spin states,
`T[ρ] = inf { Tr (-½Δ) γ : 0 ≤ γ ≤ 1 on L²(ℝ³; ℂ²), ρ_γ = ρ }` and `ρ_N(x) = ρ(x/N^{1/3})`.  The
definitions are repeated here, so that this file depends on definitions only, and so that `T[ρ]` is
the infimum just written, literally.  They agree with those of `NextOrder/AtomicUnits.lean`: `T` by
`AtomicUnits.TInf_eq_iInf`, the others by definition (`NextOrder/Fourth/Checks/Gaussian.lean`).

`T[ρ]` is the infimum over mixed states.  It is not the energy `T_S` of Slater determinants (the
Kohn-Sham kinetic energy), for which one knows `T ≤ T_S`.  By this inequality the lower bound for
the error, and that no coefficient is right, are true for `T_S` too; that the second term is right
is not shown for `T_S` here.  This remark is not a theorem of this part. -/

namespace Atomic

open Kinetic (formTrace dirichlet Admissible)

/-- `Tr (-½Δ) γ` in `[0,∞]` for `γ ≥ 0` on `L²(ℝ³; ℂ²)`, in the sense of quadratic forms. -/
noncomputable def kineticHalf (γ : OneBody 3 2 →L[ℂ] OneBody 3 2) : ℝ≥0∞ :=
  formTrace γ fun f => 2⁻¹ * dirichlet f

/-- `T[ρ] = inf { Tr (-½Δ) γ : 0 ≤ γ ≤ 1, ρ_γ = ρ }` in `[0,∞]`; `ρ_γ` is the density summed over
the two spin states. -/
noncomputable def TInf (ρ : Pos 3 → ℝ) : ℝ≥0∞ :=
  ⨅ (γ : OneBody 3 2 →L[ℂ] OneBody 3 2) (_ : Admissible γ ρ), kineticHalf γ

/-- `T[ρ]` as a real number.  It is finite for Gaussian densities (part of `GaussianAtomic`). -/
noncomputable def T (ρ : Pos 3 → ℝ) : ℝ := (TInf ρ).toReal

/-- `ρ_N(x) = ρ(x/N^{1/3})`. -/
noncomputable def scaled (ρ : Pos 3 → ℝ) (N : ℝ) : Pos 3 → ℝ :=
  fun x => ρ ((N ^ (1 / 3 : ℝ))⁻¹ • x)

/-- `c_TF = (3/10)(3π²)^{2/3}`. -/
noncomputable def cTF : ℝ := 3 / 10 * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- `∫ ρ^{5/3} dx`. -/
noncomputable def bulkInt (ρ : Pos 3 → ℝ) : ℝ := ∫ x, ρ x ^ (5 / 3 : ℝ)

/-- `∫ |∇ρ|²/ρ dx`. -/
noncomputable def gradInt (ρ : Pos 3 → ℝ) : ℝ := ∫ x, ‖gradient ρ x‖ ^ 2 / ρ x

/-- The Gaussian density `(a/π)^{3/2} e^{-a|x|²}`, with integral `1`. -/
noncomputable def gaussian (a : ℝ) : Pos 3 → ℝ :=
  fun x => (a / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-a * ‖x‖ ^ 2)

/-- **The coefficient of Hodges in atomic units**:
`1/(540 (3π²)^{2/3}) ∫ ρ^{1/3} { (Δρ/ρ)² - (9/8)(Δρ/ρ)|∇ρ|²/ρ² + (1/3)|∇ρ|⁴/ρ⁴ } dx`.

It is `hodgesCoeff .whole` of `ρ/2` (`HodgesAtomic`), since `T[ρ] = T(ρ/2)`.  It is used only in
comments and in `HodgesAtomic`: `GaussianAtomic` excludes every coefficient. -/
noncomputable def hodgesAtomic (ρ : Pos 3 → ℝ) : ℝ :=
  1 / (540 * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)) * ∫ x, ρ x ^ (1 / 3 : ℝ) *
    ((lap ρ x / ρ x) ^ 2 - 9 / 8 * (lap ρ x / ρ x) * (‖gradient ρ x‖ / ρ x) ^ 2
      + 1 / 3 * (‖gradient ρ x‖ / ρ x) ^ 4)

/-- `T[ρ_N] - N c_TF ∫ρ^{5/3} - N^{1/3} (1/72) ∫|∇ρ|²/ρ`. -/
noncomputable def restN (ρ : Pos 3 → ℝ) (N : ℝ) : ℝ :=
  T (scaled ρ N) - (N * cTF * bulkInt ρ + N ^ (1 / 3 : ℝ) * (1 / 72 * gradInt ρ))

/-- **The expansion through fourth order with the coefficient `c`**:
`T[ρ_N] = N c_TF ∫ρ^{5/3} + N^{1/3} (1/72) ∫|∇ρ|²/ρ + c N^{-1/3} + o(N^{-1/3})` as `N → ∞`.
The formal value of `c` is `hodgesAtomic ρ`. -/
def FourthOrderN (ρ : Pos 3 → ℝ) (c : ℝ) : Prop :=
  (fun N : ℝ => restN ρ N - c * N ^ (-(1 / 3) : ℝ)) =o[atTop] fun N : ℝ => N ^ (-(1 / 3) : ℝ)

/-- The same for `N → ∞` through the integers.  It is weaker than `FourthOrderN`. -/
def FourthOrderNat (ρ : Pos 3 → ℝ) (c : ℝ) : Prop :=
  (fun N : ℕ => restN ρ N - c * (N : ℝ) ^ (-(1 / 3) : ℝ))
    =o[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 / 3) : ℝ)

/-- **Theorem G in atomic units.**  Let `ρ = (a/π)^{3/2} e^{-a|x|²}` with `a > 0`, on `ℝ³`.

1. `∫ ρ = 1`; so `N` is the number of electrons of `ρ_N`.  `T[ρ_N]` is finite for all `N > 0`, and
   the integrals `∫ρ`, `∫ρ^{5/3}`, `∫|∇ρ|²/ρ` converge.
2. The first two terms are right:
   `T[ρ_N] = N c_TF ∫ρ^{5/3} + N^{1/3} (1/72) ∫|∇ρ|²/ρ + o(N^{1/3})`.
3. **For no real number `c`** does
   `T[ρ_N] = N c_TF ∫ρ^{5/3} + N^{1/3} (1/72) ∫|∇ρ|²/ρ + c N^{-1/3} + o(N^{-1/3})` hold, neither for
   real `N → ∞` nor for integers `N → ∞`.
4. The error of the first two terms is larger:
   `limsup N^{-1/6} ( T[ρ_N] - N c_TF ∫ρ^{5/3} - N^{1/3}(1/72)∫|∇ρ|²/ρ ) > 0`, for real `N` and for
   integers.

Conventions: `limsup` in `[-∞,∞]`; the integrals are Bochner integrals, and 1. says that they
converge.

Sanity checks.  4. implies 3., because `N^{1/6}` is larger than `N^{-1/3}`.  All four parts follow
from `GaussianHalfOrder` with `d = 3`, the earlier results and the convexity of `s ↦ T[sρ]` (for
the integers).  Numerical, for `a = 1`: the second term is `N^{1/3}/12`, the term of Hodges would be
`0.1706 N^{-1/3}`, and the leading oscillating term of the lower bound for `N → ∞` is
`-0.0182 N^{1/6} cos(16.57 N^{1/3} - π/4)`.  For `N` below about `10⁵` a term of the order `N⁰` with
the amplitude `0.12`, from the circular orbits, is larger. -/
def GaussianAtomic : Prop :=
  ∀ a : ℝ, 0 < a →
    (∫ x, gaussian a x = 1 ∧ (∀ N : ℝ, 0 < N → TInf (scaled (gaussian a) N) ≠ ⊤) ∧
      Integrable (gaussian a) ∧ Integrable (fun x => gaussian a x ^ (5 / 3 : ℝ)) ∧
      Integrable fun x => ‖gradient (gaussian a) x‖ ^ 2 / gaussian a x) ∧
    (restN (gaussian a) =o[atTop] fun N : ℝ => N ^ (1 / 3 : ℝ)) ∧
    (∀ c : ℝ, ¬ FourthOrderN (gaussian a) c ∧ ¬ FourthOrderNat (gaussian a) c) ∧
    0 < limsup (fun N : ℝ => ((restN (gaussian a) N / N ^ (1 / 6 : ℝ) : ℝ) : EReal)) atTop ∧
    0 < limsup (fun N : ℕ => ((restN (gaussian a) N / (N : ℝ) ^ (1 / 6 : ℝ) : ℝ) : EReal)) atTop

end Atomic

/-! ## 7. Facts that show that the definitions have the intended meaning -/

/-- `lap` is Mathlib's Laplacian. -/
def LaplacianAgrees : Prop :=
  ∀ (d : ℕ) (f : Pos d → ℝ) (x : Pos d), lap f x = Laplacian.laplacian f x

/-- **Hodges' formula for `d = 3`**, as quoted by Csirik (arXiv:2612.07447, (2)):
`T₄ = 1/(450 c_TF) ∫ ρ^{1/3} { (Δρ/ρ)² - (9/8) Δρ|∇ρ|²/ρ³ + (1/3)|∇ρ|⁴/ρ⁴ }` with
`c_TF = (3/5)(6π²)^{2/3}`, the constant in `B`. -/
def HodgesThree : Prop :=
  Kinetic.tfConst 3 = 3 / 5 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) ∧
  ∀ (g : Geom) (ρ : Pos 3 → ℝ), (∀ x, 0 < ρ x) →
    hodgesCoeff g ρ = 1 / (450 * Kinetic.tfConst 3) * ∫ x in g.cell 3, ρ x ^ (1 / 3 : ℝ) *
      ((lap ρ x / ρ x) ^ 2 - 9 / 8 * (lap ρ x * ‖gradient ρ x‖ ^ 2 / ρ x ^ 3)
        + 1 / 3 * (‖gradient ρ x‖ ^ 4 / ρ x ^ 4))

/-- `T₄ = 0` for `d = 2`, and `T₄ = 0` for constant densities.  For `d = 3` the integrand is
nonnegative: `4/3 > (9/8)²`.  For `d = 3` and periodic densities that are not constant `T₄` is
positive (`hodgesCoeff_pos` in `NextOrder/Fourth/Results/Further.lean`), so Theorem E has a third
term. -/
def HodgesVanishes : Prop :=
  (∀ (g : Geom) (ρ : Pos 2 → ℝ), hodgesCoeff g ρ = 0) ∧
  (∀ (d : ℕ) (g : Geom) (c : ℝ), hodgesCoeff g (fun _ : Pos d => c) = 0) ∧
  ∀ (g : Geom) (ρ : Pos 3 → ℝ), (∀ x, 0 < ρ x) → 0 ≤ hodgesCoeff g ρ

/-- The integral in `T₄` converges for smooth positive periodic densities, the only ones for which a
statement of this file uses its value; and also for Gaussians if `d ≥ 3`.

(For `d = 2` the integrand of a Gaussian is a polynomial in `|x|²`, because `1 - 2/d = 0`.) -/
def HodgesFinite : Prop :=
  (∀ (d : ℕ) (Λ : ℝ) (ρ : Pos d → ℝ), InClass (.periodic Λ) ρ →
    IntegrableOn (hodgesDensity ρ) (Geom.cell d (.periodic Λ))) ∧
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → Integrable (hodgesDensity (gaussDensity d a))

/-- A value: `T₄(e^{-|x|²}) = (1/5) (3π)^{3/2} (6π²)^{-2/3} = 0.38089...` for `d = 3`. -/
def HodgesGaussian : Prop :=
  hodgesCoeff .whole (gaussDensity 3 1) =
    1 / 5 * (3 * Real.pi) ^ (3 / 2 : ℝ) * (6 * Real.pi ^ 2) ^ (-(2 / 3) : ℝ)

/-- **Scaling**: `h^{d+2} T₄(h^{-d}ρ) = h⁴ T₄(ρ)` for `h > 0`.  So `T₄` belongs to the power `h⁴`
in the expansion of `T_h(ρ) = h^{d+2} T(h^{-d}ρ)`. -/
def HodgesScaling : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), (∀ x, 0 < ρ x) → ContDiff ℝ ∞ ρ →
    ∀ h : ℝ, 0 < h → h ^ (d + 2) * hodgesCoeff g (mult (h ^ d)⁻¹ ρ) = h ^ 4 * hodgesCoeff g ρ

/-- The coefficient in atomic units: `hodgesAtomic ρ = T₄(ρ/2)`. -/
def HodgesAtomic : Prop :=
  ∀ ρ : Pos 3 → ℝ, (∀ x, 0 < ρ x) → ContDiff ℝ ∞ ρ →
    Atomic.hodgesAtomic ρ = hodgesCoeff .whole (mult (1 / 2) ρ)

/-- **Particle numbers.**  `FourthOrder g ρ c` says the same as
`T(ρ_N) = B(ρ_N) + β_d P(ρ_N) + c N^{1-4/d} + o(N^{1-4/d})` as `N → ∞`. -/
def InParticleNumbers : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ → ∀ c : ℝ,
    FourthOrder g ρ c ↔
      (fun N : ℝ => energyT (slowGeom d g N) (slow ρ N) - (energyB (slowGeom d g N) (slow ρ N) +
          expectedCoeff d * energyP (slowGeom d g N) (slow ρ N) + c * N ^ (1 - 4 / d : ℝ)))
        =o[atTop] fun N : ℝ => N ^ (1 - 4 / d : ℝ)

/-- **The second term.**  `ExpectedTerm g ρ` of Part I says the same as `rest g ρ h = o(h²)`, that
is `T_h(ρ) = B(ρ) + h² β_d P(ρ) + o(h²)`.

For constant periodic densities both sides are true: `rest` is `0`. -/
def SecondOrderMeans : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (ExpectedTerm g ρ ↔ rest g ρ =o[𝓝[>] 0] fun h : ℝ => h ^ 2)

/-- An error of an order `κ < 4` excludes every coefficient. -/
def OrderBelowFour : Prop :=
  ∀ (d : ℕ) (g : Geom) (ρ : Pos d → ℝ) (κ : ℝ), κ < 4 → 0 < limsupOrder g ρ κ →
    EveryCoefficientFails g ρ

/-- If the expansion holds with the coefficient `c`, then `limsupOrder g ρ 4 = c`.  So there is at
most one right coefficient. -/
def OrderFour : Prop :=
  ∀ (d : ℕ) (g : Geom) (ρ : Pos d → ℝ) (c : ℝ), FourthOrder g ρ c → limsupOrder g ρ 4 = c

/-- If the second term is wrong, then every coefficient of `h⁴` is wrong, for a trivial reason.
So a counterexample at fourth order says something new only if the second term is right. -/
def SecondOrderFirst : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ → ∀ c : ℝ,
    FourthOrder g ρ c → ExpectedTerm g ρ

/-- **Integer particle numbers** (whole space).  Let `κ < d + 2` and `M > 0`; the case of interest
is `M = ∫ρ`, where `n = N M` is the number of particles of `ρ_N`.  If
`limsupOrder .whole ρ κ > 0`, then the limsup along `h = (n/M)^{-1/d}`, `n ∈ ℕ`, is positive too.

The reason: `s ↦ T(sρ)` is convex, and between neighbouring values of `N` the smooth terms differ
from their chords by a bounded amount, while the error is of the order `N^{1+(2-κ)/d}`. -/
def IntegersSuffice : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : Pos d → ℝ, InClass .whole ρ → ∀ κ M : ℝ, κ < d + 2 → 0 < M →
    0 < limsupOrder .whole ρ κ →
      0 < limsup (fun n : ℕ => ((rest .whole ρ ((n / M : ℝ) ^ (-(1 / d) : ℝ)) /
        ((n / M : ℝ) ^ (-(1 / d) : ℝ)) ^ κ : ℝ) : EReal)) atTop

/-- **The densities of Theorem R**, without `round`.

1. In the disc of radius `1` about each point `(6m,6n)` of `6ℤ²` one has
   `w(s,t) = 1 + 5 e^{-1/(1-r)}` with `r = (s-6m)² + (t-6n)²`.
2. `w(s,t) = 1` at all points `(s,t)` outside of these discs.
3. `1 ≤ w ≤ 1 + 5/e`.
4. The potential `W = (ρ/L₀)^{2/d}` is `4πα w(x₁,x₂)` for the discs and `(6π²α)^{2/3} w(x₁,x₂)` for
   the rods. -/
def RodsExplicit : Prop :=
  (∀ (m n : ℤ) (s t : ℝ), (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2 < 1 →
    rodWell s t = 1 + 5 * Real.exp (-1 / (1 - ((s - 6 * m) ^ 2 + (t - 6 * n) ^ 2)))) ∧
  (∀ s t : ℝ, (∀ m n : ℤ, 1 ≤ (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2) → rodWell s t = 1) ∧
  (∀ s t : ℝ, 1 ≤ rodWell s t ∧ rodWell s t ≤ 1 + 5 * Real.exp (-1)) ∧
  ∀ α : ℝ, 0 < α →
    (∀ x, potential (discDensity α) x = 4 * Real.pi * α * rodWell (x 0) (x 1)) ∧
    ∀ x, potential (rodDensity α) x =
      (6 * Real.pi ^ 2 * α) ^ (2 / 3 : ℝ) * rodWell (x 0) (x 1)

/-! ## 8. The lists -/

/-- The results of Part III. -/
def FourthTargets : Prop :=
  GaussianHalfOrder ∧ GaussianEveryCoefficient ∧ Atomic.GaussianAtomic ∧ DiscsThirdOrder ∧
  RodsEveryCoefficient ∧ OneVariable

/-- The facts that give the definitions of this file their meaning. -/
def FourthAuxiliary : Prop :=
  LaplacianAgrees ∧ HodgesThree ∧ HodgesVanishes ∧ HodgesFinite ∧ HodgesGaussian ∧ HodgesScaling ∧
  HodgesAtomic ∧ InParticleNumbers ∧ SecondOrderMeans ∧ OrderBelowFour ∧ OrderFour ∧
  SecondOrderFirst ∧ IntegersSuffice ∧ RodsExplicit

end NextOrder.Fourth
