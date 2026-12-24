module

public import NextOrder.OneTheorem.Local.Duhamel
public import NextOrder.OneTheorem.Local.CompareBand
public import NextOrder.OneTheorem.Local.CompareStep

/-!
# Interface of the package B3: comparison of the kernels on the torus and on `ℝ^d` (Lemma 4)

`tker k e φ F` is the kernel of `F(K/k)` on the torus, `wker k m u' χ F` the kernel of `F(K'/k)` on
`ℝ^d` between the vectors `χ(kD)δ_x`.  `Q` is band-limited with the band `|t| < t₀` of the frame;
the shift `E ≤ 1/4` of the energy comes after the constant `A`.  "Far" means a distance `≥ 1/16`.

The package is finished: `ker_near` in `OneTheorem/Local/CompareBand.lean`, `ker_near_gSm`,
`ker_far`, `wker_far` in `OneTheorem/Local/CompareStep.lean`.

Helpers that other packages can use, all with the prefix `B3.`:
* `sum_sq_le_of_dual`, `tsum_mul_le`: duality and Cauchy-Schwarz in `ℓ²`, for finite sums;
* `duhamel_dual`: Duhamel's formula for coefficients; `Cmp`, `cmp_band`, `cmp_gSm`: from the
  propagator to band-limited functions (uniformly under translations) and to `gSm κ`;
* `band_shift`, `hatR_shift`: translations of band-limited functions; `norm_comp_band`: a bound of
  `P e^{itA}v` in the band gives a bound of `P Q(A-c)v`;
* `cof`, `hasSum_cof`, `sum_cof_sq_le`: the coefficients `⟨cb(·-z)φ_i, v⟩`, Parseval, Bessel;
* `Adm`, `near_of`: the comparison near the centre for a class of functions of the energy;
* `smooth_diff_le`: `F(e_i/k)(φ_i - smv)` is `O(k^∞)(1+|e_i|)^{-(d+1)}`; `weight_le`, `norm_pt_le'`;
* `norm_cut_sq`, `far_small`, `far_sum`: norms and coefficients far from the diagonal.
-/
