module

public import NextOrder.Op.PointVec
public import NextOrder.Op.Decay

/-!
# Interface of the package O-3

The package is finished: the vectors `f(hD)δ_x` (`Op/PointVec`: `inner_pt_opP`, `hasFDerivAt_pt`), and
the values at a point of vectors in the weighted balls (`Op/Decay`: `inner_pt_decay`,
`inner_pt_interp`).
-/
