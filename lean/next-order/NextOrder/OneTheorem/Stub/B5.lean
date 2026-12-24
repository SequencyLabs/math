module

public import NextOrder.OneTheorem.Local.SlowlyVarying
public import NextOrder.OneTheorem.Local.TorusSV

/-!
# Interface of the package B5: slowly varying functions; the functions of Section 5

The package is finished.  `SV s C g`: `g > 0` is smooth and `|D^n g| ≤ C_n s^{-n} g`.  On the torus
of Lemma 1 the scale is `s = j M^δ`, and all weights of the proof are monomials `c f^r j^p`; e.g.
`W = L₀^{-2/d} f^{2/d}`, `M = f j^d`, `s = f^δ j^{1+dδ}`, `a = f^{7/4-2/d} j^{3d/4}`.

* `OneTheorem/Local/SlowlyVarying.lean`: `SV.mul`, `SV.rpow`, `SV.const_mul`, `SV.mono_scale`,
  `SV.exists_ball`.
* `OneTheorem/Local/TorusSV.lean`: `TorusD.sv`, `TorusD.sv'`, `TorusD.scales`.

Helpers that other packages can use, all with the prefix `B5.`:
* `norm_iteratedFDeriv_const_mul`, `abs_bound`, `mono_const`, `norm_fderiv_le`: for `SV`;
* `Mt_pos`, `Mt_le`, `Mt_ge`, `Mt_rpow`, `s_pos`, `j_bounds`, `sv_f`, `sv_j`: for `TorusD`;
* `sqrt_mul_len`: `√W l = c₀ L₀^{-1/d} M^{1/d+δ}`; `exponent_lt`; `eventually_rpow_le`.
-/
