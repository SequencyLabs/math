/-
The two-sided bound for the kinetic energy: the two halves put together.
-/
module

public import Kinetic.Statement
public import Kinetic.Sanity.Infimum
public import Kinetic.Lower.Main
public import Kinetic.Upper.Main

/-!
# The two-sided bound

`Kinetic.lowerHeadline` bounds the kinetic energy of every admissible operator from below,
`Kinetic.upperHeadline` gives one admissible operator with small energy.  Together they bound the
infimum from both sides, with one constant that depends on the dimension only.
-/

set_option autoImplicit false

@[expose] public section

namespace Kinetic

/-- **The kinetic energy theorem.**  For every `d ≥ 2` there is a finite constant `C`, depending on
`d` only, such that for every `q ≥ 1` and every `ρ ≥ 0` with `√ρ ∈ H¹` the least kinetic energy at
density `ρ` differs from the Thomas–Fermi term by at most `C ∫ |∇√ρ|²`. -/
theorem twoSidedHeadline : TwoSidedHeadline :=
  .of_lower_of_upper lowerHeadline upperHeadline

end Kinetic
