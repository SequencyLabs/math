module

public import NextOrder.OneTheorem.Moser.InteriorC2
public import NextOrder.OneTheorem.Moser.Poincare

/-!
# Interface of the package F2: an elliptic estimate at the centre of a ball (Lemma 14, (9.3b))

The package is finished:

* `interior_C2` (`OneTheorem/Moser/InteriorC2`): the estimate of `∇z(0)` and `D²z(0)` for
  `div(a∇z) = r` in the unit ball;
* `poincare_ball` (`OneTheorem/Moser/Poincare`): Poincaré's inequality on balls.

No theorem about singular integrals is used: `u(x) = ∫ u(x+Sy)G(y)dy - ∫_0^S s∫ Δu(x+sy)H(y)dy ds`
with `∇H = -yG`, as for the heat kernel (`s² = 2t`), but `G` and `H` have compact support
(`OneTheorem/Moser/HeatKernel`).
-/
