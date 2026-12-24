module

public import NextOrder.OneTheorem.Cell.Resolvent
public import NextOrder.OneTheorem.Cell.Eigenbasis

/-!
# Interface of the package A2: an eigenbasis on the torus (N3)

The package is finished: `n3` in `OneTheorem/Cell/Eigenbasis.lean`.

Helpers that other packages can use, all with the prefix `A2.`:
* in any Hilbert space (`OneTheorem/Cell/Resolvent.lean`): `ext_basis`, `exists_diag` (a bounded
  family of numbers defines a diagonal operator), `isSelfAdjoint_diag`, `isCompactOperator_diag`,
  `tendsto_eigenvalue`, `exists_basis` (an eigenbasis of `diag(m) - W`, `m → ∞`, `W` bounded);
* on the cell (`OneTheorem/Cell/Eigenbasis.lean`): `LC d ℓ` (`L²` of the cell), `inner_eq`,
  `norm_sq_eq`, `pwBasis` (the normalised plane waves as a Hilbert basis), `inner_pwL`, `memLp_mul`,
  `exists_mul` (multiplication by a real continuous function), `fco_congr`, `fco_add`,
  `fco_const_mul`, `nsq_nonneg`, `exists_wn_le`, `finite_wn_le`, `tendsto_nsq`;
* `exists_smooth`: an `L²` function whose Fourier coefficients satisfy the equation of an
  eigenfunction is almost everywhere equal to a smooth periodic eigenfunction.
-/
