module

public import NextOrder.Assembly.TrialDensity
public import NextOrder.Assembly.Correction
public import NextOrder.Assembly.Upper

/-!
# Interface of the package A-7 (finished)

* `NextOrder/Assembly/TrialDensity.lean`: `Asm.trial_density` (A18);
* `NextOrder/Assembly/Correction.lean`: `Asm.correction` (A19), from a trial family with a density
  close to `h^{-d}ρ` to the density `h^{-d}ρ`;
* `NextOrder/Assembly/Upper.lean`: `Asm.upper` (A20), and for one potential `Asm.upper_one`.
-/
