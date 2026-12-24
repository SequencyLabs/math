module

public import NextOrder.OneTheorem.Moser.WeightedEquation
public import NextOrder.OneTheorem.Moser.Hardy
public import NextOrder.OneTheorem.Moser.SecondDerivatives

/-!
# Interface of the package F1: the weighted equation, solution, `L²` bounds (Lemma 14, part 1)

The package is finished: `exists_solution` in `OneTheorem/Moser/WeightedEquation.lean`,
`weighted_bounds` in `OneTheorem/Moser/SecondDerivatives.lean`, for `a = aC d f j = f^{2-2/d} j^d
M^{-1/4}`.

Helpers that other packages can use, all with the prefix `F1.`:
* partial derivatives and the cell: `smooth_pd`, `per_pd`, `pd_mul`, `pd_sum`, `pd_sub`, `pd_comm`,
  `integral_pd`, `ibp`, `energy`, `eq_zero_of_integral`, `lapl_eq` (`lapl` is the Laplacian of
  Mathlib), `norm_grad`, `sum_pd_sq`;
* `hardy`: Hardy's inequality along rays, by Tonelli's theorem without polar coordinates;
* `second_identity`, `second_le`: the global identity for second derivatives with a weight;
* `aC_eq`, `weights`: the identities between the weights of (9.1); `opNorm_sq_le`, `field_deriv`.
-/
