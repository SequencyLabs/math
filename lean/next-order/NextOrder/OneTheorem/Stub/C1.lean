module

public import NextOrder.OneTheorem.Fermi.ShortOrbits
public import NextOrder.OneTheorem.Fermi.Reversal
public import NextOrder.OneTheorem.Fermi.PhaseCurve

/-!
# Interface of the package C1: short orbits of energy `0` between two points

The package is finished: `exists_isLog`, `IsLog.spec`, `IsLog.measurable` in
`OneTheorem/Fermi/ShortOrbits.lean`, `IsLog.symm` in `OneTheorem/Fermi/Reversal.lean`, `IsLog.phase`
in `OneTheorem/Fermi/PhaseCurve.lean`.

`W` is a potential on `ℝ^d` (smooth, positive, bounded).  `IsLog W R s lg`: for `‖y‖ ≤ R` the map
`Dyn.expMap W y` is injective on the ball `|w| < s`, and `lg y` is its inverse.
`Th W lg y x` = action, `Iv W V lg y x` = integral of `V` over the orbit from `y` to `x`.

Helpers that other packages can use, all with the prefix `C1.`:
* `exists_anti`: the anti-Lipschitz bound of `expR W r y` for `|y| ≤ M'` and all `r` in `[m, M]`;
* `norm_lg_lt`: `|lg y x| < s` always; `flow_zero`, `expMap_zero`, `expMap_eq`;
* `measurable_dirz`, `measurable_expMap_uncurry`, `continuous_act`, `continuous_orbInt`;
* `norm_dirz_snd`, `norm_flow_snd` (energy `0`), `dirz_smul`, `dirz_smul'`;
* `lg_eq`: an orbit of energy `0` that is at `x` at a time `0 < t < s` is the short orbit;
* `lg_reverse`: the initial point of the reversed orbit;
* `contDiffAt_lg`: `y ↦ lg x y` is `C¹` where it is not `0`, and not `0` in a neighbourhood;
* `hasFDerivAt_Th`: the derivative of `y ↦ Th W lg x y` is the momentum `endp W lg x y` at `y`;
* `volume_orbit`: an orbit has measure `0` in the position space if `d ≥ 2`.
-/
