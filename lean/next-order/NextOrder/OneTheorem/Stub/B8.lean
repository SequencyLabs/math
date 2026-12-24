module

public import NextOrder.OneTheorem.Local.Interpolate
public import NextOrder.OneTheorem.Local.KineticWindow
public import NextOrder.OneTheorem.Local.UnitWeyl

/-!
# Interface of the package B8: ground states in local units (Lemma 5.1 to 5.3 for one point)

The package is finished: `unit_weyl` in `OneTheorem/Local/UnitWeyl.lean`.  As in B4 the constant `C`
comes *before* the bounds `B` of the derivatives of the potential.  The statement is at the centre
`z` of the unit ball.

Helpers in the namespace `NextOrder.OneTheorem.B8` that other packages can use:
* `Interpolate`: `gradient_le` (symmetric difference quotient), `second_le` (five-point formula),
  `taylor_line`, `abs_iteratedDeriv_line`;
* `KineticWindow`: `sum_deriv_le`, `dens_deriv_le` (weighted sums of `|k^pD^pφ_i|²` and derivatives
  of densities near `z`, for all `p`, with constants before `B`), `exists_wt_rapid`,
  `exists_weight_integral`, `exists_count`;
* `UnitWeyl`: `lapl_add`, `lapl_const_mul`, `abs_lapl_le`, `exists_tf_bound` (`L₀u^{d/2}`).
-/
