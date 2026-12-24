module

public import NextOrder.Fourth.Gauss.PathRoot
public import NextOrder.Fourth.Gauss.PeriodBound
public import NextOrder.Fourth.Gauss.PeriodDeriv

/-!
# Interface of the package G2: the root on the path and the periods (Q1, F1, F2)

The package is finished.  The statements are proved, under the same names, in
`Fourth/Gauss/PathRoot.lean` (`rp_sq`, `pp_div_mem_slitPlane`, `re_pp_div_pos`, `pp_lower`),
`Fourth/Gauss/PeriodBound.lean` (`perAt_eq_per`, `act_eq`, `jac_eq`, `xi_eq`, `per_bound`) and
`Fourth/Gauss/PeriodDeriv.lean` (`per_deriv`, `per_cont`, `act2_eq`, `xi_deriv`).

Helpers that other packages can use, all with the prefix `G2.`: rules for `side` and `perAt`
(`side_add`, `side_const_mul`, `side_deriv`, `norm_side_le`, `perAt_comb`, `perAt_eq_of_analytic`),
the derivatives of `√p` (`hasDerivAt_rp`, `hasDerivAt_rp_kappa`, `hasDerivAt_rp_lam`), the size of
`p` on the path (`path_bounds`), integrals with a parameter (`side_continuousOn`,
`side_hasDerivAt`).
-/
