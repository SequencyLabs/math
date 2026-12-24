module

public import NextOrder.OneTheorem.Local.Frames
public import NextOrder.OneTheorem.Local.FixedScale
public import NextOrder.OneTheorem.Local.OnBall

/-!
# Interface of the package B7: frames; the estimates on `B_R` at the scale `1`

The package is finished: `exists_lframe`, `LFrame.mono` in `OneTheorem/Local/Frames.lean`;
`exists_extension`, `fixed_local` in `OneTheorem/Local/FixedScale.lean`; `n10w : N10w`,
`n10g : N10g` in `OneTheorem/Local/OnBall.lean` (these two use the packages A3 and B4).

On `B_{R+3}` the torus potential `W = (f/L₀)^{2/d}` is `potential ρ` for small `h`, and no dilation
is needed: `k = h`.

Helpers that other packages can use, all with the prefix `B7.`:
* `exists_setting`: `exists_extension`, `exists_lframe` and `fixed_local` in one statement: one
  frame, and a comparison potential on `ℝ^d`, for all test spaces;
* `exists_test_bounds`: common bounds for the derivatives of all `∑ c_i ψ_i`, `|c_i| ≤ A₁`;
  `exists_cbB_of_compact`, `cbB_sum`;
* `contDiff_pot`, `per_pot`, `pot_le`, `pot_eq`: the potential `pot d f h V'` on the torus is
  smooth, periodic, bounded, and equal to `potential ρ + hV` on balls that lie in `Ω`;
  `side_ge`: `8 ≤ ℓ`;
* `rapid_step`: `g(e_i/h)` decreases faster than every power of `e_i`;
* `exists_density_taylor`: `L₀(W+s)^{d/2} = f + n₀ s + O(s²)`;
* `exists_smoother_pos`: smoothers whose kernel is `≥ 0`, and `≥ c > 0` on `[-1,1]`.
-/
