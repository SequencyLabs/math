module

public import NextOrder.Assembly.Derivative
public import NextOrder.Assembly.UpperFixed

/-!
# Interface of the package A-4

The package is finished: the densities `dens h m U χ f` are `C¹`, with a bound of the gradient
(`Assembly/Derivative`, node A13), and the trial family at fixed `V`, `η`, `h` with the kinetic
energy of the true Laplacian (`Assembly/UpperFixed`, node A14: `Asm.upper_fixed`).
-/
