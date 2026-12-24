module

public import NextOrder.OneTheorem.Map.PullBack
public import NextOrder.OneTheorem.Map.PullBackEnergy

/-!
# Interface of the package E4: pull-back of orbitals to `ℝ^d` (Lemma 2)

The package is finished: `n7 : N7` is proved in `OneTheorem/Map/PullBackEnergy.lean`.

Helpers that other packages can use, all with the prefix `E4.`:
* `isWeakGradient_of_contDiff_one`: the classical gradient of a `C¹` function in `H¹` is its weak
  gradient, for functions with values in any real normed space;
* `semiTDet_le_of_orbitals`: orthonormal `C¹` functions with the density `h^{-d}ρ` bound
  `T_{S,h}(ρ)`;
* `orb`, `norm_orb_sq`, `dens_orb`, `integral_orb`, `dir_orb_le`, `kin_orb_le`: the pulled back
  orbitals `(ρ/f(F))^{1/2} v_i(F)` and formula (5.7) as an inequality;
* `norm_apply_sq_le`: `|Lu|² ≤ |u|² ∑_b |L e_b|²`;
* `ball_in_interior`, `mem_closure_out`, `out_bounds`: the region `{M_ρ ≤ M₀}`.
-/
