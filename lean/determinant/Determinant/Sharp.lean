/-
The sharp bound for Slater determinants.
-/
module

public import Determinant.Sharp.One
public import Determinant.Sharp.Spin

/-!
# The sharp bound

* `sharpOne`: one spin state, by a first state, four rounding steps and the last step.
* `sharpHeadline`: any number of spin states, and `d ≥ 3` without the second error term.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

/-- **The sharp bound for one spin state.** -/
theorem sharpOne {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≤ ENNReal.ofReal (B 1 ρ + C * errJ N ρ G) :=
  exists_slater_one hd

/-- **The sharp bound.** -/
theorem sharpHeadline : SharpHeadline :=
  ⟨fun _ hd => sharpBound hd, fun _ hd => sharpBoundThree hd⟩

end Determinant
