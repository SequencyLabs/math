module

public import NextOrder.OneTheorem.Cell.EigTools
public import NextOrder.OneTheorem.Cell.EigCount
public import NextOrder.OneTheorem.Cell.EigSmooth

/-!
# Interface of the package A3: tools for eigenbases on the torus

The package is finished: `lintegral_ball_le`, `Eig.ball_le`, `Eig.hasSum_inner`, `Eig.hasSum_ball`,
`Eig.ec_Kop`, `Eig.hasSum_form`, `Eig.neg_le`, `Eig.lapl_sq`, `Eig.dilate` in
`OneTheorem/Cell/EigTools.lean`; `eig_weight`, `Eig.summable_weight` in
`OneTheorem/Cell/EigCount.lean`; `Eig.deriv_poly`, `Eig.ec_rapid`, `Eig.contDiff_dens`,
`Eig.tker_facts`, `Eig.solve` in `OneTheorem/Cell/EigSmooth.lean`.

`(e, φ)` is an eigenbasis of `K = -k²Δ - u` on the torus of side `ℓ` (`Eig ℓ k u e φ`), with a
smooth, periodic, real function `u`.  `ec ℓ φ f i = ⟨φ_i, f⟩`, `Kop k u w = Kw`.

Helpers that other packages can use, all with the prefix `A3.`:
* cells: `isBounded_tcell`, `measurableSet_tcell`, `intC` and `memC` (continuous functions are
  integrable and in `L²` on the cell), `integrable_conj_mul`, `exists_rep` (the representative in
  another cell; it preserves the measure), `setIntegral_cell_eq` (integrals of periodic functions
  over any cell), `isTiling_around`, `isBounded_around`, `ball_subset` (the cell around a point),
  `exists_mem_cell`, `exists_norm_le` (continuous periodic functions are bounded);
* expansions: `hasSum_cell` (Parseval on any cell, for functions that need not be periodic),
  `integrable_ec`, `ec_self`, `ec_le`, `eq_of_ec` (a continuous periodic function is given by its
  coefficients), `hasSum_exp` (`∑ ⟨φ_i, w⟩ φ_i(x) = w(x)` at every point), `eigSeries` (series of
  eigenfunctions with rapidly decreasing coefficients);
* the form: `form_self` (`e_i` as the value of the form), `hasSum_dirichlet` (the Dirichlet
  integral as a sum over plane waves), `card_le`, `card_le_rpow` (the number of eigenvalues `≤ E`);
* smoothness: `lapl_apply`, `continuous_lapl`, `contDiff_lapl`, `per_lapl`, `continuous_Kop`,
  `contDiff_Kop`, `per_Kop`, `lapl_eq_iterated`, `PolyB`, `PolyB.normSq`, `RapidE`,
  `summable_rapid`, `series`, `wnorm_eig_le`;
* dilations: `integral_dilate`, `memLp_dilate`, `lapl_dilate`.
-/
