module

public import NextOrder.OneTheorem.Local.WindowWhole
public import NextOrder.OneTheorem.Local.WindowTorus
public import NextOrder.OneTheorem.Local.WeylStep

/-!
# Interface of the package B4: windows and the smoothed ground state in local units (Lemma 5)

The package is finished (it uses A3, B2, B3): `window_whole`, `LFrame.step`,
`Rapid.exists_window` in `OneTheorem/Local/WindowWhole.lean`, `unit_window` in `WindowTorus.lean`,
`unit_step` in `WeylStep.lean`.

**The order of the constants** is the point of this package: in `unit_window` and `window_whole` the
constant `C` depends on `d, K, v₀, t₀, m, χ, κ`, it comes *before* the bounds `B` of the higher
derivatives of the potential and before the window; these decide only how small `k` has to be.

Helpers that other packages can use, all with the prefix `B4.`:
* `win κ`, the basic window `g(·-1) - g`: `band_win`, `rapid_win`, `win_nonneg`, `win_ge`;
* `dens_shift`: adding `ch` to the potential shifts `H/h` by `-c`; `dens_win_le`, `torus_win_le`;
* `rapid_of_band`, `rapid_shift`, `rapid_energy`; `dens_mono_all`, `dens_const`, `dens_finset_sum`;
* `tker_diag`, `abs_dens_sub_le`: densities and kernels on the diagonal; `summable_window`;
* `weight_le` (`eig_weight` in local units), `far_le` (the energies far from the Fermi level).
-/
