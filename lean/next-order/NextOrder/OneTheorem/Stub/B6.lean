module

public import NextOrder.OneTheorem.Local.UnitScale
public import NextOrder.OneTheorem.Local.LocalWeyl

/-!
# Interface of the package B6: the local Weyl law on the torus (Lemma 5.1 to 5.3)

The package is finished: `n10 : N10` in `OneTheorem/Local/LocalWeyl.lean` (it uses the packages A3,
B5, B7 and B8).

Helpers that other packages can use, all in the namespace `Upper.B6`:
* `exists_unit` (`Local/UnitScale.lean`): the setting `LocalAt` of Lemma 4 in local units, at every
  point `x₀` of the centred cell, for one frame that does not depend on the test space;
* `exists_pert`: bounds for `hV` and its derivatives in local units; `pot_far`, `pot_near`;
* `cbB_cut_mul`, `cut2`: products with `cb(·/2)` need the derivatives for `|y| < 2` only;
* `rhoT_dil`, `lapl_dil`, `pd_dil`, `kin_dil`: densities under the dilation `x = x₀ + ly`;
  `contDiff_rhoT`, `fderiv_rT`, `lapl_rT`, `abs_lapl_le`;
* `planck_eq`, `f_mul_rpow`: `k = (L₀^{1/d}/c₀) h M^{-1/d-δ}`, `f M^{-1/d-δ} = M^{1-1/d-δ} j^{-d}`;
* `absorb`: `L₀(W+hV)^{d/2} = f + hn₀V` up to `h M^{1-1/d-δ} j^{-d}`.
-/
