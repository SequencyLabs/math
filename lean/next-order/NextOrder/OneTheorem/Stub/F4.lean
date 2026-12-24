module

public import NextOrder.OneTheorem.Moser.MoserFlow
public import NextOrder.OneTheorem.Moser.MoserMap
public import NextOrder.OneTheorem.Moser.MoserNorm

/-!
# Interface of the package F4: the change of variables (Lemma 16)

The package is finished: `n20 : N20` in `OneTheorem/Moser/MoserNorm.lean`.

Helpers that other packages can use, all with the prefix `F4.`:
* `TFlow`, `exists_tflow`: the flow of a smooth bounded field that depends on time, its inverse
  maps, its derivative, and its translations;
* `hasDerivAt_det`: `M' = B M` implies `(det M)' = tr(B) det M` (no condition on `det M`);
  `trace_eq_sum`, `exists_det`;
* `boot`, `norm_sq_le_integral`: two lemmas on curves;
* `integral_flow_le`: integrals of `G(ψ_t(y))` over the cell and the time.
-/
