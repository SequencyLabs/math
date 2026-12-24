module

public import NextOrder.OneTheorem.Saddle.DualFunction
public import NextOrder.OneTheorem.Saddle.Solutions

/-!
# Interface of the package D2: solutions of (8.3) (Lemma 10)

The package is finished: `n14 : N14` is in `OneTheorem/Saddle/Solutions.lean`.

Helpers that other packages can use, with the prefix `D2.`:
* `DualFunction.lean`: `DualData` and its consequences `DualData.exists_sol`, `DualData.between`,
  `DualData.closed`, the saddle point argument in a space of finite dimension without a minimax
  theorem;
* `Solutions.lean`: `eq_of_cell` (periodic functions that agree on the centred cell are equal),
  `exists_extension` (the smooth periodic extension of a function in `C_c^∞(B_R)`),
  `Ctx.integral_pV`, `Ctx.pot_smooth`, `Ctx.pot_per`, `Ctx.exists_gd` (a ground state for every
  potential `∑ c_i ψ_i`), `Ctx.norm_sq` (`∫ V² = |c|²`), `Ctx.sphere_pos` (the a priori bound).
-/
