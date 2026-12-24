module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Map.TorusMap

/-!
# Interface of the package E3: the map from `ℝ^d` to the torus (Lemma 1.5)

The package is finished: `n5_6 : N5_6` in `OneTheorem/Map/TorusMap.lean`.

Helpers that other packages can use, all with the prefix `E3.`:
* `OneTheorem/Map/RayMap.lean`: `tail g x θ = ∫_θ^∞ g(sx) s^{d-1} ds` and its derivatives in `θ` and
  in `x ≠ 0` (`Dec.hasDerivAt_tail`, `Dec.hasFDerivAt_tail`, `Dec.contDiffAt_tail₂`, `tail_smul`);
  `Pair ρ f S c`: the radial map `x ↦ thG ρ f x • x` between two densities with the same integral
  over every ray is injective and of class `C¹`, its determinant is `ρ/f(F)` (`Pair.injective_map`,
  `Pair.contDiff_map`, `Pair.det_map`), and it takes `ρ dx` to `f dy` (`Pair.integral_map`);
* `OneTheorem/Map/RayMapDeriv.lean`: `zetC_deriv` (`|z||Dζ(z)v| ≤ C|v|(-z·∇ζ(z))`), `rho_dtail_le`,
  `rho_tail_ge` (masses on a ray), `Out.deriv` (`|x||∇θ| ≤ C M_ρ^{-3δ}θ` outside `Ω`);
* `OneTheorem/Map/TorusMap.lean`: `integral_unfold` (`∫ φ = ∫_cell ∑_a φ(x + v a)`), `star_Omega`,
  `exists_rep`, `norm_le_j`, `torusD_mono`.
-/
