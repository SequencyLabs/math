module

public import NextOrder.OneTheorem.Map.MixedState

/-!
# Interface of the package E5: the mixed state for comparison (Lemma 3)

The package is finished: `n8 : N8` in `OneTheorem/Map/MixedState.lean`, with
`OneTheorem/Map/{LatticeCount,FormBound}.lean`.

Helpers that other packages can use, all with the prefix `E5.`:
* cells: `exists_ext` (the periodic extension of a smooth function that vanishes outside a ball in
  the open cell, equal to it near every point of the centred cell; any normed space of values),
  `integral_cell_ext` (the integral over the cell as an integral over `ℝ^d`), `ball_subset_cell`,
  `setIntegral_le_of`, `br_le` (`(1+|x|)^{-d}` is integrable over the cell up to `h^{-c}`);
* plane waves with a real weight: `box`, `pw_energy`, `pw_bessel`, `pw_form`;
* the form: `sum_le_form` (sums over a finite set with all negative eigenvalues), `form_cpt`,
  `form_H1` (the same for `χ g`, `g ∈ H¹(ℝ^d)`), `bessel_le`, `bessel_form` (Bessel families);
* `h1_approx_complex`: test functions are dense in the complex `H¹(ℝ^d)`;
* the variational principle: `ground_le`;
* gradients and cut-offs: `gradSq_weight`, `gradSq_congr`, `gradSq_le`, `sin_energy`, `tht`,
  `tht_bound`, `cell_bounds`, `M0_pow`, `exists_N`.
-/
