module

public import NextOrder.OneTheorem.Local.Amplitude
public import NextOrder.OneTheorem.Local.LowMomenta
public import NextOrder.OneTheorem.Local.Reproducing

/-!
# Interface of the package B2: eigenfunctions of low energy have no high momenta near `z`

The package is finished: `sub_smv_le` and `deriv_crude` in `OneTheorem/Local/LowMomenta.lean`,
`deriv_le_avg` in `OneTheorem/Local/Reproducing.lean`.

Setting: `LocalAt B K v₀ q ℓ k z u u' e φ`.  On the closed unit ball around `z` every `φ_i` solves
`-k²Δφ - u'φ = e_iφ`, and `|p|² - u' - e_i ≥ 3/2` for `|p| ≥ K` and `e_i ≤ 1/2`.  By repeated
integration by parts against `e^{-ip·x/k}a(x)`, `a ∈ C_c^∞`, the transform of `cb(·-z)φ_i` is
`O(k^∞)` for `|p| ≥ K`, with every power of `(1+|p|+|e_i|)^{-1}`.  No propagation and no operator
on the torus is used. `smv k χ z φ y = (χ(kD) cb(·-z)φ)(y)` is the smoothed value.

Helpers that other packages can use, all with the prefix `B2.`:
* `isSol`: `φ_i` is a solution in the unit ball around `z`, with norm at most `1` (`IsSol`);
* `wS z φ`: the Schwartz function `cb(·-z)φ`; `wS_apply`, `wS_eq_nhds`, `deriv_wS_eq`;
* `Sm k χ w`: the Schwartz function `χ(kD)w`; `smv_eq`: `smv k χ z φ y = Sm k χ (wS z φ) y`;
* `tail_deriv`, `low_deriv`, `crude_deriv`: `sub_smv_le` and `deriv_crude` with all derivatives and
  at all points `y`;
* `kernel_le`, `deriv_Sm_le`: the kernel of `χ(kD)` and the derivatives of `χ(kD)w`;
* `integrable_I1`, `integral_weight`: the weights `(1+|x-y|/k)^{-(d+1)}`.
-/
