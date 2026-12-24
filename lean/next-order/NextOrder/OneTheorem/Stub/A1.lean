module

public import NextOrder.OneTheorem.Cell.Fourier
public import NextOrder.OneTheorem.Cell.Weighted

/-!
# Interface of the package A1: Fourier series on the cell

The package is finished: `integral_pw_mul`, `fco_hasSum`, `fco_hasSum_sq`, `fco_fderiv`,
`fco_lapl`, `fco_rapid`, `contDiff_fser`, `hasSum_fser`, `ae_eq_fser`, `integral_lapl_mul` in
`OneTheorem/Cell/Fourier.lean`; `rapidCo_of_wnorm`, `wnorm_mul_le`, `deriv_le_wnorm` in
`OneTheorem/Cell/Weighted.lean`.

The torus of side `ℓ` is described by periodic functions on `ℝ^d`; `pw ℓ n` are the plane waves,
`fco ℓ f n` the Fourier coefficients (with the factor `ℓ^{-d}`), `wn n = 1 + ∑ |n_i|`.  The base is
Mathlib's `UnitAddTorus.mFourierBasis`; `PerDet.chr ℓ n x = pw ℓ n x` by `rfl`.

Helpers that other packages can use, all with the prefix `A1.`:
* continuous functions on the cell: `exists_bound`, `memLp_cont`, `intg`, `isFiniteMeasure_cm`,
  `measurableSet_tcell`, `eq_of_ae` (equal almost everywhere on the cell implies equal);
* derivatives: `per_fderiv`, `contDiff_dir`, `contDiff_dir_top`, `integral_dir` (the integral of a
  derivative over the cell is `0`), `laplacian_eq`, `continuous_laplacian`;
* plane waves: `continuous_pw`, `norm_pw`, `conj_pw`, `pw_add`, `per_pw`, `contDiff_pw`,
  `hasFDerivAt_pw`, `norm_iteratedFDeriv_pw_le`;
* series: `one_le_wn`, `wn_add_le`, `tsum_wn_lt_top`, `summable_wn`, `summable_of_rapid`,
  `iteratedFDeriv_fser`, `fco_sub`, `norm_fco_le`, `hasSum_conv` (coefficients of a product);
* sums in `[0,∞]`: `tsum_mul_sq_le`, `tsum_mul_sq_le'` (Cauchy and Schwarz), `wnorm_eq`.
-/
