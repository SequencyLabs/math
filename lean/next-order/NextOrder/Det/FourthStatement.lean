/-
The fourth-order term for Slater determinants: the statement file.  Definitions and `Prop`s only.
Nothing is proved here and nothing is assumed.
-/
module

public import NextOrder.Det.Definitions
public import NextOrder.Fourth.Statement

/-!
# The fourth-order term for determinants: definitions and statements

`NextOrder/Fourth/Statement.lean` treats the coefficient of `h⁴` in the expansion of `T_h(ρ)` for
mixed states (Theorems G, R, E).  This file states what is proved for the energy `T_{S,h}(ρ)` of
determinants (`semiTDet`).

| Object | Here | For mixed states |
|---|---|---|
| `T_{S,h}(ρ) - B(ρ) - h² β_d P(ρ)` | `restDet` | `rest` |
| the expansion through `h⁴` with the coefficient `c` | `FourthOrderDet` | `FourthOrder` |
| no coefficient of `h⁴` is right | `EveryCoefficientFailsDet` | `EveryCoefficientFails` |
| `limsup h^{-κ} (…)` | `limsupOrderDet` | `limsupOrder` |

The limit `h ↓ 0` is `detNhdsZero`: in the whole space it runs through the `h` for which the number
of particles `h^{-d} ∫ρ` is an integer, in the periodic case through all `h > 0`.

## What is stated

* **Theorem G** (`GaussianDet`, `GaussianOrbitals`, `Atomic.GaussianAtomicDet`): for Gaussian
  densities no coefficient of `h⁴` is right for determinants, and the error of the first two terms
  is at least of the order `h^{5/2}`.  This follows from `T ≤ T_S`.
* **Theorems R and E** (`DiscsDet`, `RodsDet`, `OneVariableDet`): for periodic densities, per cell,
  all statements for `T` are true for determinants, because `T_S = T` (`PeriodicEquality`).

## Not stated here: the second term for Gaussian densities

For mixed states Theorem G contains that the **second** term is right for Gaussian densities
(`ExpectedTerm`).  **For determinants this is not a part of the statements of this file.**  It is
proved in `NextOrder/OneTheorem/`: `ExpectedTermDet .whole (gaussDensity d a)` is a part of
`OneTheorem.GaussianAndPowerDet`.  It needs an upper bound for `T_S`, and nothing here uses it.

This matters for the reading of the result.  If the second term were wrong for determinants, then
every coefficient of `h⁴` would be wrong for a trivial reason (`SecondOrderFirstDet`).  So Theorem G
for determinants, as it stands here, says: the expansion through `h⁴` is false, whatever is true for
the second term.  That the first two terms are right *and* no third one is, is the statement
`OneTheorem.GaussianTwoOrders`.

## Infinite energies

An infinite energy has the real value `0`.  For `T_S` this could not help a proof of a lower bound
such as `0 < limsup`, and it does not happen: `T_S` is finite for the `h` and `N` of the limits
(part 1 of `GaussianDet` and of `GaussianAtomicDet`).  For `B` and `P` the value `0` **would** help.
So it is essential that they are finite for these densities.  This is contained in `Expansion`, and
for atomic units in part 1 of `GaussianAtomic`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NextOrder.Fourth

open Kinetic (Pos OneBody dirichlet)

/-! ## 1. The expansion and the size of the error -/

section Expansions

variable {d : ℕ}

/-- `T_{S,h}(ρ) - B(ρ) - h² β_d P(ρ)`, as `rest`. -/
noncomputable def restDet (g : Geom) (ρ : Pos d → ℝ) (h : ℝ) : ℝ :=
  semiTDet g h ρ - (energyB g ρ + h ^ 2 * (expectedCoeff d * energyP g ρ))

/-- **The expansion through fourth order for determinants, with the coefficient `c`**:
`T_{S,h}(ρ) = B(ρ) + h² β_d P(ρ) + c h⁴ + o(h⁴)` as `h ↓ 0` through the `h` for which there are
determinants, as `FourthOrder`. -/
def FourthOrderDet (g : Geom) (ρ : Pos d → ℝ) (c : ℝ) : Prop :=
  (fun h : ℝ => restDet g ρ h - c * h ^ 4) =o[detNhdsZero g ρ] fun h : ℝ => h ^ 4

/-- No coefficient of `h⁴` is right for determinants.

This says something about the fourth order only together with `ExpectedTermDet g ρ`
(`SecondOrderFirstDet`). -/
def EveryCoefficientFailsDet (g : Geom) (ρ : Pos d → ℝ) : Prop :=
  ∀ c : ℝ, ¬ FourthOrderDet g ρ c

/-- `limsup h^{-κ} (T_{S,h}(ρ) - B(ρ) - h² β_d P(ρ))` in `[-∞,∞]`, as `limsupOrder`, for `h ↓ 0`
through the `h` for which there are determinants. -/
noncomputable def limsupOrderDet (g : Geom) (ρ : Pos d → ℝ) (κ : ℝ) : EReal :=
  limsup (fun h : ℝ => ((restDet g ρ h / h ^ κ : ℝ) : EReal)) (detNhdsZero g ρ)

end Expansions

/-! ## 2. Theorem G for determinants -/

/-- **Theorem G for determinants.**  Let `d ≥ 2`, `a > 0` and `ρ = e^{-a|x|²}` on `ℝ^d`.  Let
`h ↓ 0` through the numbers for which `h^{-d} ∫ρ` is an integer.

1. There are such `h`, and `T_{S,h}(ρ)` is finite for them.
2. `limsup h^{-5/2} ( T_{S,h}(ρ) - B(ρ) - h² β_d P(ρ) ) > 0`.
3. For **no** real number `c` is `T_{S,h}(ρ) = B(ρ) + h² β_d P(ρ) + c h⁴ + o(h⁴)`.

**Not claimed here**: that the second term is right for determinants, that is
`T_{S,h}(ρ) = B(ρ) + h² β_d P(ρ) + o(h²)`.  For `T` this is a part of Theorem G
(`GaussianEveryCoefficient`).  For determinants it is proved in `NextOrder/OneTheorem/`;
`OneTheorem.GaussianTwoOrders` contains it together with 2. and 3.  If it were false, then 3. would
be true for a trivial reason (`SecondOrderFirstDet`).

Sanity check: 2. implies 3., since `5/2 < 4`. -/
def GaussianDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a →
    ((detNhdsZero .whole (gaussDensity d a)).NeBot ∧
      ∀ h : ℝ, 0 < h → Geom.whole.IntegerMass (mult (h ^ d)⁻¹ (gaussDensity d a)) →
        kineticDetE .whole (mult (h ^ d)⁻¹ (gaussDensity d a)) ≠ ⊤) ∧
    0 < limsupOrderDet .whole (gaussDensity d a) (5 / 2) ∧
    EveryCoefficientFailsDet .whole (gaussDensity d a)

/-- **Theorem G for determinants, without `T_S`.**  Let `ρ = e^{-a|x|²}` on `ℝ^d`, `d ≥ 2`, `a > 0`,
and `ρ_N(x) = ρ(N^{-1/d}x)` with `N = n/∫ρ`, so that `∫ρ_N = n`.  There is `c > 0` such that for
infinitely many particle numbers `n` **every** determinant with the density `ρ_N` has a kinetic
energy larger than `B(ρ_N) + β_d P(ρ_N) + c N^{1-5/(2d)}`; the last term is `c N^{1/6}` for `d = 3`.
And for every `n ≥ 1` there is a determinant with the density `ρ_N` and with finite energy. -/
def GaussianOrbitals : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a →
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, ∀ N : ℝ, N = n / ∫ x, gaussDensity d a x →
      ∀ u : Fin n → OneBody d 1, IsDeterminant u (slow (gaussDensity d a) N) →
        ENNReal.ofReal (energyB .whole (slow (gaussDensity d a) N) +
          expectedCoeff d * energyP .whole (slow (gaussDensity d a) N) +
            c * N ^ (1 - 5 / (2 * d) : ℝ)) < ∑ i, dirichlet (u i)) ∧
    ∀ n : ℕ, 1 ≤ n → ∃ u : Fin n → OneBody d 1,
      IsDeterminant u (slow (gaussDensity d a) (n / ∫ x, gaussDensity d a x)) ∧
        ∑ i, dirichlet (u i) ≠ ⊤

namespace Atomic

/-! ### Atomic units: the Kohn-Sham kinetic energy -/

/-- `u_1, …, u_n` are orthonormal in `L²(ℝ³; ℂ²)`, and the sum of the `|u_i|²`, summed over the two
spin states, is `ρ` almost everywhere: the spin orbitals of a determinant with density `ρ`. -/
def IsSpinDeterminant {n : ℕ} (u : Fin n → OneBody 3 2) (ρ : Pos 3 → ℝ) : Prop :=
  Orthonormal ℂ u ∧ ∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x

/-- `T_S[ρ] = inf { ½ ∑ ∫|∇u_i|² }` in `[0,∞]` over all determinants of spin orbitals with the
density `ρ`, for the kinetic operator `-½Δ`.  This is the Kohn-Sham kinetic energy, as an infimum
over determinants.

Only `n = ∫ρ` contributes (`Det.spin_count`); if `∫ρ` is not an integer, the value is `∞`.  The
relation `T[ρ] = T(ρ/2)` between mixed states with and without spin has no analogue here, because
`∫ρ/2` need not be an integer.  It is not used. -/
noncomputable def TSInf (ρ : Pos 3 → ℝ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (u : Fin n → OneBody 3 2) (_ : IsSpinDeterminant u ρ), ∑ i, 2⁻¹ * dirichlet (u i)

/-- `T_S[ρ]` as a real number. -/
noncomputable def TS (ρ : Pos 3 → ℝ) : ℝ := (TSInf ρ).toReal

/-- `T_S[ρ_N] - N c_TF ∫ρ^{5/3} - N^{1/3} (1/72) ∫|∇ρ|²/ρ`, as `restN`. -/
noncomputable def restNDet (ρ : Pos 3 → ℝ) (N : ℝ) : ℝ :=
  TS (scaled ρ N) - (N * cTF * bulkInt ρ + N ^ (1 / 3 : ℝ) * (1 / 72 * gradInt ρ))

/-- **The expansion through fourth order for determinants**, integers `N`:
`T_S[ρ_N] = N c_TF ∫ρ^{5/3} + N^{1/3} (1/72) ∫|∇ρ|²/ρ + c N^{-1/3} + o(N^{-1/3})`. -/
def FourthOrderNatDet (ρ : Pos 3 → ℝ) (c : ℝ) : Prop :=
  (fun N : ℕ => restNDet ρ N - c * (N : ℝ) ^ (-(1 / 3) : ℝ))
    =o[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 / 3) : ℝ)

/-- **Theorem G for determinants in atomic units.**  Let `ρ = (a/π)^{3/2} e^{-a|x|²}` on `ℝ³`, with
`∫ρ = 1`, so that `ρ_N` has `N` electrons.  Here `N = 1, 2, 3, …`.

1. `T[ρ_N] ≤ T_S[ρ_N] < ∞`.
2. `limsup N^{-1/6} ( T_S[ρ_N] - N c_TF ∫ρ^{5/3} - N^{1/3}(1/72)∫|∇ρ|²/ρ ) > 0`.
3. For **no** real number `c` is
   `T_S[ρ_N] = N c_TF ∫ρ^{5/3} + N^{1/3} (1/72) ∫|∇ρ|²/ρ + c N^{-1/3} + o(N^{-1/3})`.

**Not claimed here**: that the first two terms are right for `T_S`, that is, with an error
`o(N^{1/3})`.  For `T` this is a part of `GaussianAtomic`; for `T_S` it is proved in
`NextOrder/OneTheorem/` (`OneTheorem.Atomic.GaussianAtomicNat`). -/
def GaussianAtomicDet : Prop :=
  ∀ a : ℝ, 0 < a →
    (∀ N : ℕ, 1 ≤ N → TInf (scaled (gaussian a) N) ≤ TSInf (scaled (gaussian a) N) ∧
      TSInf (scaled (gaussian a) N) ≠ ⊤) ∧
    0 < limsup (fun N : ℕ =>
      ((restNDet (gaussian a) N / (N : ℝ) ^ (1 / 6 : ℝ) : ℝ) : EReal)) atTop ∧
    ∀ c : ℝ, ¬ FourthOrderNatDet (gaussian a) c

end Atomic

/-! ## 3. Theorems R and E for determinants: periodic densities, per cell

As in `PeriodicEquality` a determinant is here a projection that commutes with the lattice.  This is
a statement about an infinite system, and says nothing about `n` orbitals. -/

/-- **Theorem R for determinants, discs in the plane** (`DiscsThirdOrder`).  Not claimed: that the
second term is right.  This is not known for mixed states either. -/
def DiscsDet : Prop :=
  ∀ α : ℝ, 0 < α → InClass (.periodic 6) (discDensity α) ∧
    0 < limsupOrderDet (.periodic 6) (discDensity α) 3

/-- **Theorem R for determinants, parallel rods** (`RodsEveryCoefficient`): the second term is right
for determinants, the error is at least of the order `h^{7/2}`, and every coefficient of `h⁴` is
wrong. -/
def RodsDet : Prop :=
  ∀ α : ℝ, 0 < α → InClass (.periodic 6) (rodDensity α) ∧
    ExpectedTermDet (.periodic 6) (rodDensity α) ∧
    0 < limsupOrderDet (.periodic 6) (rodDensity α) (7 / 2) ∧
    EveryCoefficientFailsDet (.periodic 6) (rodDensity α)

/-- **Theorem E for determinants** (`OneVariable`).  Let `d ≥ 2`, and let `ρ > 0` be smooth,
periodic and a function of one coordinate.  Then
`T_{S,h}(ρ) = B(ρ) + h² β_d P(ρ) + h⁴ T₄(ρ) + O(h⁵)` as `h ↓ 0`, per cell, with the coefficient `T₄`
of Hodges; and `T₄(ρ)` is the only right coefficient of `h⁴` for determinants. -/
def OneVariableDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (Λ : ℝ) (ρ : Pos d → ℝ), InClass (.periodic Λ) ρ →
    (∃ (i : Fin d) (r : ℝ → ℝ), ∀ x, ρ x = r (x i)) →
      ((fun h : ℝ => semiTDet (.periodic Λ) h ρ -
          (energyB (.periodic Λ) ρ + h ^ 2 * (expectedCoeff d * energyP (.periodic Λ) ρ) +
            h ^ 4 * hodgesCoeff (.periodic Λ) ρ))
        =O[𝓝[>] 0] fun h : ℝ => h ^ 5) ∧
      ∀ c : ℝ, FourthOrderDet (.periodic Λ) ρ c ↔ c = hodgesCoeff (.periodic Λ) ρ

/-! ## 4. Facts about the definitions -/

/-- **The second term.**  `ExpectedTermDet g ρ` says the same as `restDet g ρ h = o(h²)`, as
`SecondOrderMeans` for `T`. -/
def SecondOrderMeansDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ →
    (ExpectedTermDet g ρ ↔ restDet g ρ =o[detNhdsZero g ρ] fun h : ℝ => h ^ 2)

/-- If the second term is wrong for determinants, then every coefficient of `h⁴` is wrong for them,
for a trivial reason, as `SecondOrderFirst` for `T`. -/
def SecondOrderFirstDet : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (g : Geom) (ρ : Pos d → ℝ), InClass g ρ → ∀ c : ℝ,
    FourthOrderDet g ρ c → ExpectedTermDet g ρ

/-- An error of an order `κ < 4` excludes every coefficient, as `OrderBelowFour` for `T`. -/
def OrderBelowFourDet : Prop :=
  ∀ (d : ℕ) (g : Geom) (ρ : Pos d → ℝ) (κ : ℝ), κ < 4 → 0 < limsupOrderDet g ρ κ →
    EveryCoefficientFailsDet g ρ

/-! ## 5. The lists -/

/-- The results on the fourth-order term for determinants.  They do not contain that the second term
is right for Gaussian densities; for this see `OneTheorem.GaussianTwoOrders`. -/
def FourthDetTargets : Prop :=
  GaussianDet ∧ GaussianOrbitals ∧ Atomic.GaussianAtomicDet ∧ DiscsDet ∧ RodsDet ∧ OneVariableDet

/-- The facts that give the definitions of this file their meaning. -/
def FourthDetAuxiliary : Prop := SecondOrderMeansDet ∧ SecondOrderFirstDet ∧ OrderBelowFourDet

end NextOrder.Fourth
