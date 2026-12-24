module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Map.ClassM
public import NextOrder.OneTheorem.Map.ErrorNorm

/-!
# Interface of the package E1: the class in terms of `M_ρ`; size of the density errors (Lemma 15)

Finished.  Files: `OneTheorem/Map/{ClassM,RayBounds,ErrorNorm}.lean`.

* `Mr ρ x = ⟨x⟩^d ρ(x)`, `⟨x⟩ = jb x`.  Formulas (4.2) and (4.3) of `PROOF.md`: `Mr_ray`,
  `Mr_bounds`, `Mr_deriv`; the powers of `⟨x⟩`: `jb_deriv` (`Map/ClassM.lean`).
* `n19 : N19` (Lemma 15; `Map/ErrorNorm.lean`).
-/
