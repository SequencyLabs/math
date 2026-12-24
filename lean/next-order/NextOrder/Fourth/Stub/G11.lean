module

public import NextOrder.Fourth.Gauss.SphereIntegral
public import NextOrder.Fourth.Gauss.HarmonicBasis

/-!
# Interface of the package G11: spherical harmonics (A3a, A3b)

The package is finished.  `exists_harmonics` is proved in `Fourth/Gauss/HarmonicBasis.lean`.

Helpers that other packages can use, all with the prefix `G11.`:
* polynomials as functions: `ev_add`, `ev_mul`, `ev_X`, `ev_sum`, `continuous_ev`, `hasFDerivAt_ev`,
  `hasLineDerivAt_ev`, `ev_smul_of_homogeneous`, `euler`;
* polar coordinates for homogeneous times radial functions: `integral_homog_mul_radial`;
* the sphere: `sph_mul_eq_zero` (different degrees are orthogonal), `eq_zero_of_sph`;
* `lap`, `r2` (`|x|²`), `HM d n` (homogeneous harmonic polynomials), `psi_mem` (every homogeneous
  polynomial is on the sphere a sum of harmonic ones).
-/
