module

public import NextOrder.Returns.Lagrangian
public import NextOrder.Returns.Root
public import NextOrder.Returns.Gaussian
public import NextOrder.Returns.GaussianBound

/-!
# Interface of the package R-1

The package is finished: this file only passes on its modules.  The names in `RETURNS.md`,
Appendix A, and here (namespace `NextOrder.Ret`, `IsLagr.*` and `IsSympl.*` in `NextOrder`):

* `L1_isLagr_corner`, `L1_isUnit`, `L1_symm`, `L1_im`, `L1_inv_transpose`: `IsSympl.isLagr`,
  `IsLagr.isUnit`, `IsLagr.symm_gamma`, `IsLagr.im_quad`, `IsLagr.inv_transpose`;
* `ROOT_exists`, `ROOT_unique`: `root_exists`, `root_unique`; for `IsRootAlong`:
  `exists_isRootAlong`, `isRootAlong_unique`, `isRootAlong_hasDerivAt`;
* `gau_init`, `G2_space`, `G2_laplacian`, `G2_time`: `gau_one`, `hasLineDerivAt_gau`,
  `laplacian_gau`, `hasDerivAt_gau` (and `hasDerivAt_gau_path` for APPROX and META);
* `G3_bound`: `gau_bound`; Fourier side: `gau_fourier_bound`, `gau_fourier_integral_bound`.
-/
