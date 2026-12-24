module

public import NextOrder.Fourth.Gauss.HarmonicCount
public import NextOrder.Fourth.Gauss.SphereGreen
public import NextOrder.Fourth.Gauss.Separation

/-!
# Interface of the package G12: separation of variables (A3c, A3d, A3)

The package is finished: `Harmonics.D_le` in `Fourth/Gauss/HarmonicCount.lean`, `radial_codim` in
`Fourth/Gauss/Separation.lean`.

Helpers that other packages can use, all with the prefix `G12.`:
* rules for the integral over the sphere: `integrable_sph`, `sph_add`, `sph_sub`, `sph_sum`,
  `sph_const_mul`, `sph_congr`, `continuous_sph`, `hasDerivAt_sph`;
* polar coordinates with the radius outside: `integral_polar_sph`, `integral_polar_exp`;
* `green` (Green's formula on the sphere for a harmonic polynomial), `gram`, `bessel_gradient`;
* `radial_codim_of_harmonics`: `radial_codim` for a given basis of harmonics.
-/
