module

public import NextOrder.OneTheorem.Moser.Pointwise
public import NextOrder.OneTheorem.Moser.WeightedField

/-!
# Interface of the package F3: the weighted equation (Lemma 14)

The package is finished (it uses B5, F1, F2): `n17_18 : N17_18` is proved in
`OneTheorem/Moser/WeightedField.lean`.

Helpers that other packages can use, all with the prefix `F3.`:
* `norm_iteratedFDeriv_scale`, `norm_fderiv_scale`, `pd_scale`, `div_scale`, `integral_ball_scale`:
  the substitution `y ↦ x + ly`;
* `holder_mul`: the Hölder norm of `r` from the one of `r/f`; `C2_ball`: (9.3b) on `B(x,l)`;
* `norm_fderiv_gradient`, `norm_fderiv_div`, `norm_field_le`: the derivative of `f⁻¹a∇z`;
* `weight_eq`, `weight_le`: `a^{1/2}f⁻¹l^{-1-d/2} ≤ C h^{-7/8}`;
* `ball_le_cell`, `energy_ball`: integrals over a ball of radius `≤ ℓ/2` and over the cell;
* `sv_ball`: the derivatives of a slowly varying function on `B(x, c₀ s(x))`; `per_aC`.
-/
