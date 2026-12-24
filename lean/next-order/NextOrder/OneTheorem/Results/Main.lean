module

public import NextOrder.OneTheorem.Results.Section11
public import NextOrder.OneTheorem.Checks.Targets
public import NextOrder.OneTheorem.Stub.A1
public import NextOrder.OneTheorem.Stub.A2
public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Stub.B1
public import NextOrder.OneTheorem.Stub.B2
public import NextOrder.OneTheorem.Stub.B3
public import NextOrder.OneTheorem.Stub.B4
public import NextOrder.OneTheorem.Stub.B5
public import NextOrder.OneTheorem.Stub.B6
public import NextOrder.OneTheorem.Stub.B7
public import NextOrder.OneTheorem.Stub.B8
public import NextOrder.OneTheorem.Stub.C1
public import NextOrder.OneTheorem.Stub.C2
public import NextOrder.OneTheorem.Stub.C3
public import NextOrder.OneTheorem.Stub.C4
public import NextOrder.OneTheorem.Stub.C5
public import NextOrder.OneTheorem.Stub.C6
public import NextOrder.OneTheorem.Stub.C7
public import NextOrder.OneTheorem.Stub.D1
public import NextOrder.OneTheorem.Stub.D2
public import NextOrder.OneTheorem.Stub.E1
public import NextOrder.OneTheorem.Stub.E2
public import NextOrder.OneTheorem.Stub.E3
public import NextOrder.OneTheorem.Stub.E4
public import NextOrder.OneTheorem.Stub.E5
public import NextOrder.OneTheorem.Stub.E6
public import NextOrder.OneTheorem.Stub.F1
public import NextOrder.OneTheorem.Stub.F2
public import NextOrder.OneTheorem.Stub.F3
public import NextOrder.OneTheorem.Stub.F4
public import NextOrder.OneTheorem.Stub.F5
public import NextOrder.OneTheorem.Stub.F6

/-!
# One theorem for mixed states and determinants: the final deduction

`mainUpperBound`: for `ρ` in the class `ClassD` and `d ≥ 2`,
`semiTDet .whole h ρ ≤ semiT .whole h ρ + o(h²)`, from Lemmas 1, 2, 3, 5, 6, 10, 15 and 17.
`oneTargets`: all statements of `OneTargets` in `NextOrder/OneTheorem/Statement.lean`.  The facts
about the definitions are `oneAuxiliary`, in `NextOrder/OneTheorem/Checks/Targets.lean`.

One theorem for each statement, all without hypothesis.  The numbers are those of the printed text,
`writeup/one-theorem/main.pdf`:

| Printed | Theorem |
|---|---|
| Theorem 1.3 | `theoremOne`; part (b) alone: `mainUpperBound`, `orbitalsExist` |
| Corollary 1.4, pure states | `pureStates`, `energyB_lt_energyTPure`, `pureBetween` |
| Corollary 1.5, limit points | `limitPointsWholeDet` |
| Corollary 1.6, criterion | `criterionWholeDet` |
| Corollary 1.7, examples | `gaussianAndPowerDet`, `fishEyeDet`, `converseDet` |
| Corollary 1.8, atomic units | `Atomic.expansionAtomicDet` |
| two examples in atomic units | `Atomic.gaussianAtomicNat`, `Atomic.powerAtomicNat` |
| Corollary 1.9, bounds for `N ≥ N₀(ρ)` | `uniformBoundsDet` |
| Gaussian densities: second and fourth order | `gaussianTwoOrders` |

For periodic densities the corollaries are in `NextOrder.detPeriodicTargets`.  Corollary 1.10 (`n`
orbitals on a fixed torus) is not in Lean.

The modules `NextOrder/OneTheorem/Stub/*` only import finished modules, see `Nodes.lean`.  All of
them are imported here, also those that the deduction does not use directly.
-/

set_option autoImplicit false

@[expose] public section

open Kinetic (Pos)

namespace NextOrder.OneTheorem

/-- **Part (b)**, the upper bound for determinants on the whole space. -/
theorem mainUpperBound : MainUpperBound :=
  Upper.mainUpperBound_of_nodes Upper.n5_6 Upper.n7 Upper.n8 Upper.n10 Upper.n10w Upper.n10g
    Upper.n13 Upper.n14 Upper.n19 Upper.n21

/-- **The theorem and its corollaries**, `NextOrder/OneTheorem/Statement.lean`. -/
theorem oneTargets : OneTargets := oneTargets_of_main mainUpperBound

/-! ## One theorem for each statement -/

/-- **The theorem**, parts (a), (b) and (c). -/
theorem theoremOne : TheoremOne := theoremOne_of_main mainUpperBound

/-- **Part (b) in terms of orbitals**: `n` orthonormal orbitals with the density `ρ_N` and an energy
`≤ T(ρ_N) + ε N^{1-2/d}`. -/
theorem orbitalsExist : OrbitalsExist := orbitalsExist_of_main mainUpperBound

/-- **Pure states** have the same expansion. -/
theorem pureStates : PureStates := pureStates_of_main mainUpperBound

/-- **`T_pure(ρ_N) > B(ρ_N)`** for `d ≥ 3`, `ρ ∈ 𝒟` and all large `N` for which `∫ρ_N` is an
integer. -/
theorem energyB_lt_energyTPure {d : ℕ} (hd : 3 ≤ d) {ρ : Pos d → ℝ} (h : ClassD ρ) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → Geom.whole.IntegerMass (slow ρ N) →
      energyB .whole (slow ρ N) < energyTPure (slow ρ N) :=
  energyB_lt_energyTPure_of_pureStates pureStates hd h

/-- **Limit points** for determinants in the whole space. -/
theorem limitPointsWholeDet : LimitPointsWholeDet := limitPointsWholeDet_of_main mainUpperBound

/-- **The criterion** for determinants in the whole space. -/
theorem criterionWholeDet : CriterionWholeDet := criterionWholeDet_of_main mainUpperBound

/-- **Gaussians and powers**: the expected term is right for determinants. -/
theorem gaussianAndPowerDet : GaussianAndPowerDet := gaussianAndPowerDet_of_main mainUpperBound

/-- **The density `(1+|x|²)^{-d}` and its cut-offs**: all limit points for determinants. -/
theorem fishEyeDet : FishEyeDet := fishEyeDet_of_main mainUpperBound

/-- **Closed orbits of positive measure** and the expected term, for determinants. -/
theorem converseDet : ConverseDet := converseDet_of_main mainUpperBound converseInClassD

/-- **Gaussian densities**: for determinants the second term is right, and no coefficient of `h⁴`
is. -/
theorem gaussianTwoOrders : GaussianTwoOrders := gaussianTwoOrders_of_main mainUpperBound

/-- **Atomic units**: the expansion for electrons with two spin states, even and odd numbers. -/
theorem Atomic.expansionAtomicDet : Atomic.ExpansionAtomicDet :=
  Atomic.expansionAtomicDet_of_main mainUpperBound

/-- **Gaussian densities in atomic units**, `N = 1, 2, 3, …` electrons. -/
theorem Atomic.gaussianAtomicNat : Atomic.GaussianAtomicNat :=
  Atomic.gaussianAtomicNat_of_main mainUpperBound

/-- **The density `(4/π²)(1+|x|²)^{-3}` in atomic units**, `N = 1, 2, 3, …` electrons. -/
theorem Atomic.powerAtomicNat : Atomic.PowerAtomicNat :=
  Atomic.powerAtomicNat_of_main mainUpperBound

/-- **`B + (d-3)/(3d) P < T_S < B + P/3`** for `N ≥ N₀(ρ)`. -/
theorem uniformBoundsDet : UniformBoundsDet := uniformBoundsDet_of_main mainUpperBound

end NextOrder.OneTheorem
