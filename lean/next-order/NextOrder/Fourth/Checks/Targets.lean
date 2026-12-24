module

public import NextOrder.Fourth.Checks.Gaussian
public import NextOrder.Fourth.Checks.Rods
public import NextOrder.Fourth.Checks.OneVariable

/-!
# The two lists of `NextOrder/Fourth/Statement.lean`

* `fourthAuxiliary : FourthAuxiliary` is proved.
* `fourthTargets_of`: `FourthTargets` follows from the three statements `GaussianCore`, `RodsCore`
  and `OneVariable`.  The first two are defined here.  They are lower bounds for the error for one
  density in each dimension; everything else in `FourthTargets` follows from them by scaling, by the
  convexity of `s ↦ T(sρ)` and by the results of Parts I and II.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder.Fourth.Checks

open Kinetic (Pos)

/-- **The facts about the definitions.** -/
theorem fourthAuxiliary : FourthAuxiliary :=
  ⟨laplacianAgrees, hodgesThree, hodgesVanishes, hodgesFinite, hodgesGaussian, hodgesScaling,
    hodgesAtomic, inParticleNumbers, secondOrderMeans, orderBelowFour, orderFour, secondOrderFirst,
    integersSuffice, rodsExplicit⟩

/-- The inequality behind Theorem G, for `ρ = e^{-|x|²}`:
`limsup_{h ↓ 0} h^{-5/2} ( T_h(ρ) - B(ρ) - h² β_d P(ρ) ) > 0`. -/
def GaussianCore : Prop :=
  ∀ d : ℕ, 2 ≤ d → 0 < limsupOrder .whole (gaussDensity d 1) (5 / 2)

/-- The inequality behind Theorem R, for one factor `α` in each of the dimensions `2` and `3`:
`limsup_{h ↓ 0} h^{-(2+d/2)} ( T_h(ρ) - B(ρ) - h² β_d P(ρ) ) > 0` for `ρ = α W^{d/2}`. -/
def RodsCore : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 → ∃ α : ℝ, 0 < α ∧
    0 < limsupOrder (.periodic 6) (crystal d α) (2 + d / 2)

/-- **The list of targets follows from three statements.** -/
theorem fourthTargets_of (h1 : GaussianCore) (h2 : RodsCore) (h3 : OneVariable) : FourthTargets :=
  have G := gaussianHalfOrder_of_one h1
  have R := rods_of_crystal h2
  ⟨G, gaussianEveryCoefficient_of_halfOrder G, Atomic.gaussianAtomic_of_halfOrder G, R.1, R.2, h3⟩

/-- Nothing was lost: the three statements are contained in the targets. -/
theorem fourthTargets_iff : FourthTargets ↔ GaussianCore ∧ RodsCore ∧ OneVariable := by
  refine ⟨fun ⟨h1, _, _, h4, h5, h6⟩ => ⟨fun d hd => h1 d hd 1 one_pos, ?_, h6⟩,
    fun ⟨h1, h2, h3⟩ => fourthTargets_of h1 h2 h3⟩
  rintro d (rfl | rfl)
  · refine ⟨1, one_pos, ?_⟩
    rw [← discDensity_eq, show (2 + (2 : ℕ) / 2 : ℝ) = 3 by norm_num]
    exact (h4 1 one_pos).2
  · refine ⟨1, one_pos, ?_⟩
    rw [← rodDensity_eq, show (2 + (3 : ℕ) / 2 : ℝ) = 7 / 2 by norm_num]
    exact (h5 1 one_pos).2.2.1

end NextOrder.Fourth.Checks
