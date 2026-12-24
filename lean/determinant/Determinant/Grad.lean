/-
Gradients in L² as limits of difference quotients, and the chain rule for Lipschitz functions.
-/
module

public import Determinant.Grad.Basic
public import Determinant.Grad.Energy
public import Determinant.Grad.Chain
public import Determinant.Grad.Homogeneous

/-!
# Gradients in `L²`

`HasGrad V G`: `V : ℝ^d → E` and `G_1, …, G_d` are in `L²`, and `t⁻¹ (V(x + t e_j) - V(x)) → G_j` in
`L²` as `t → 0`.  This file only collects the parts.

* `Determinant/Grad/Basic.lean`: definition, uniqueness, linear operations, components, pairs.
* `Determinant/Grad/Energy.lean`: `V` in `L²` of finite energy has a gradient (`exists_hasGrad`),
  and `energy V = ∑_j ∫ |G_j|²` (`HasGrad.energy_eq`).
* `Determinant/Grad/Chain.lean`: the chain rule for Lipschitz functions (`HasGrad.comp`), and
  `∇V = 0` almost everywhere on `{V = 0}` (`HasGrad.ae_eq_zero`).
* `Determinant/Grad/Homogeneous.lean`: positively homogeneous functions
  (`exists_lipschitzWith_of_homogeneous`, `HasGrad.comp_homogeneous`).
-/
