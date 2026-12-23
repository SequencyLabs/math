module

public import NextOrder.Assembly.EnergyFormulas
public import NextOrder.Assembly.Lower

/-!
# Interface of the package A-6 (finished)

* `NextOrder/Assembly/EnergyFormulas.lean`: `Asm.energy_minus`, `Asm.energy_plus` (A16), with the
  integral over the cell for band limited functions of the energy, `Asm.tendsto_integral_dens`;
* `NextOrder/Assembly/Lower.lean`: `Asm.lower` (A17), and for one potential `Asm.lower_one`.
-/
