module

public import NextOrder.OneTheorem.Fermi.Majorant
public import NextOrder.OneTheorem.Fermi.Reduction
public import NextOrder.OneTheorem.Fermi.CompactFermi

/-!
# Interface of the package C7: compactness for the ground states (Lemmas 6 and 7)

The package is finished: `exists_band_majorant` in `OneTheorem/Fermi/Majorant.lean`, `n11 : N11` in
`OneTheorem/Fermi/Reduction.lean`, `n13 : N13` in `OneTheorem/Fermi/CompactFermi.lean`.

Helpers that other packages can use, all with the prefix `C7.`:
* `Fermi/Majorant`: `rapid_pow`, `band_of_rapid`, `hatR_sq_eq_zero`, `band_sq` (squares of
  band-limited functions), `exists_unit`;
* `Fermi/KernelSums`: the kernels `kq φ a x y = ∑ a_i φ_i(x) conj φ_i(y)`, `hs_identity`,
  `reduction_core`;
* `Fermi/KernelCell`: `rapid_eig`, `exists_beta` (bounds of the eigenfunctions), `pset`,
  `hasSum_on`, `coef_kq`, `norm_sq_LR`, `sq_integral_abs_le`;
* `Fermi/Reduction`: `Setting`, `exists_setting`, `window_ball`, `far_ball`, `torus_facts`;
* `Fermi/CompactFermi`: `schur`, `setIntegral_ball_le`, `continuous_wker`, `compare_forms`.
-/
