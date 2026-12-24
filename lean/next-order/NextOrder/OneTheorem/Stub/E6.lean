module

public import NextOrder.OneTheorem.DefsTorus
public import NextOrder.OneTheorem.Map.DistanceFunction
public import NextOrder.OneTheorem.Map.TorusDensity

/-!
# Interface of the package E6: the density on the torus (Lemma 1.1 to 1.4)

The package is finished: `exists_torusD` in `OneTheorem/Map/TorusDensity.lean`: `ftor ρ h ℓ`, the
sum of the translates of `f1` (package E2), `ℓ = h^{-C₃}`, with a suitable distance function `j`
satisfies `TorusD`.

Helpers that other packages can use, all with the prefix `E6.`:
* `OneTheorem/Map/DistanceFunction.lean`: `pz ℓ u x = ∑_a u(x + ℓa)` (`ftor ρ h ℓ` is
  `pz ℓ (f1 ρ h ℓ)` by definition), `pz_per`, `pz_eq` (a finite sum near the centred cell),
  `pz_eq_self` (one term in the middle of the cell), `pz_contDiff`, `iteratedFDeriv_pz`,
  `integral_pz` (`∫_cell pz ℓ u = ∫ u`), `far`, `exists_mem`, `forall_of_cell`; `exists_G`,
  `exists_sqrt_bound`, `exists_dist` (the distance function);
* `OneTheorem/Map/TorusDensity.lean`: `integral_eq_of_rayInt` (functions with equal ray integrals
  have equal integrals), `integrable_classD`, and the structure `Data` with the bounds for one `h`.
-/
