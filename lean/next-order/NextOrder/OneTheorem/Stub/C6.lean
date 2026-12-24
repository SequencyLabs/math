module

public import NextOrder.OneTheorem.Fermi.ShortTimes
public import NextOrder.OneTheorem.Fermi.Equicontinuity
public import NextOrder.OneTheorem.Fermi.Compactness

/-!
# Interface of the package C6: the limit of the operators `KK_h` (Lemma 9)

The package is finished: `kernel_limit` in `OneTheorem/Fermi/Compactness.lean` (it uses the packages
B4, B7, C1, C3, C4, C5).

Helpers that other packages can use, all with the prefix `C6.`:
* functions on the line: `exists_band` (a function in `C_c^∞` with `w(-t) = conj w(t)` is the
  transform of a real function), `band_sq`, `hatR_sq_eq_zero` (the band of `Q²`), `rapid_mul`,
  `rapid_sq`, `hatR_neg`;
* kernels: `bd_inner` (`∫ |⟨χ(hD)δ_x, v⟩|² dx ≤ sup|χ|² ‖v‖²`), `bd_wker` (the same for
  `wker h m U χ F` in terms of `dens h m U χ F²`), `kerT_symm`, `continuous_kerT`, `norm_fcal_sq`,
  `wker_sub`, `exists_bound_χ`;
* quadratic forms on `L²(B_R;ℝ)`: `frm`, `abs_frm_le` (Schur's test (C6.1)), `frm_error_small`,
  `exists_symmOp`;
* `Setup`, `Setup.pot`, `Setup.window`: windows for `W + hV`, uniform for `V` in a bounded set;
* `norm_prop_sub_le`, `norm_fcal_sub_le`: `‖Q(A) - Q(A')‖ ≤ L ‖A - A'‖` for band limited `Q`;
* `opNorm_le_of_form`: the norm of a symmetric operator from its quadratic form.
-/
