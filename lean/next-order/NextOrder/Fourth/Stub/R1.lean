module

public import NextOrder.Fourth.Rods.CutRadial
public import NextOrder.Fourth.Rods.LocalisationMul
public import NextOrder.Fourth.Rods.OneOrbital
public import NextOrder.Fourth.Rods.LowerWindow

/-!
# Interface of the package R1: duality with the exact negative part (D1, D2, D3)

The package is finished.

* `exists_cut_radial` (`Fourth/Rods/CutRadial`): cut-offs that are functions of `|p|`;
* `lower_window` (`Fourth/Rods/LowerWindow`), D3: the duality, uniform in the window
  `|s| ≤ h^{-1/2}`;
* inside: `R1.localisation_of_bound` (D1, `Fourth/Rods/LocalisationMul`) and
  `R1.one_orbital_of_bound` (D2, `Fourth/Rods/OneOrbital`).  These are bounds for a class of
  potentials, so that they can be used for all `s` at once.  Their special cases `localisation_mul`
  and `one_orbital_neg` for the potentials `aW` are not used in the proof.
-/
