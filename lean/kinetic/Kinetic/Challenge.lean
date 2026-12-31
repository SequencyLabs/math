/-
Challenge file: the main theorems of this project, stated without proofs.

The kinetic energy of fermions with a prescribed density differs from the Thomas-Fermi value by at
most `C ∫ |∇√ρ|²`, with `C` depending on the dimension `d ≥ 2` only.  The theorem is stated twice, with
two independent sets of definitions.

The proofs are elsewhere in the project.  `lake comparator --paranoid` reads `comparator.json`, builds
the project, and accepts only if every theorem below is proved with exactly this statement and these
definitions, uses no axiom except `propext`, `Classical.choice` and `Quot.sound`, and passes Lean's
kernel and the other proof checkers that come with Lean.  The last section of `README.md` says how to
run it; it does not work in every folder.

Whether the definitions mean what the papers say has to be judged by a reader.  For this the files to
read are this one and the files it imports:

* `Kinetic/Statement.lean`: the first formulation, with density matrices as operators
* `Kinetic/Textbook/Statement.lean`: the second formulation, with eigenfunctions and occupation numbers

They contain definitions and propositions, no proofs, and import nothing else except Mathlib.
Do not import this file: `Kinetic.lean` does not.
-/
module

public import Kinetic.Statement
public import Kinetic.Textbook.Statement

set_option autoImplicit false

public section

/-! ### First formulation: lower bound, upper bound, both together -/

theorem Kinetic.lowerHeadline : Kinetic.LowerHeadline := sorry

theorem Kinetic.upperHeadline : Kinetic.UpperHeadline := sorry

theorem Kinetic.twoSidedHeadline : Kinetic.TwoSidedHeadline := sorry

/-! ### Second formulation -/

theorem Kinetic.Textbook.mainTheorem : Kinetic.Textbook.MainTheorem := sorry

end
