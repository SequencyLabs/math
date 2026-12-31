module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Smoke test

Mathlib loads against the pinned toolchain, under the module system. This file follows the
header that `notes/PROVER-RULES.md` prescribes and the gate (`gate.py`) enforces.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

/-- Smoke test: `0 ≤ x²` for every real number `x`. -/
theorem smoke (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x

end D69N
