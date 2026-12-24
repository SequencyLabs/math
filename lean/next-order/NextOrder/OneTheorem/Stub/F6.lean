module

public import NextOrder.OneTheorem.Moser.EnergyTerms
public import NextOrder.OneTheorem.Moser.AfterWeights
public import NextOrder.OneTheorem.Moser.AfterMap

/-!
# Interface of the package F6: the energy after the map (Lemma 17)

The package is finished (it uses B5, B6, F3, F4, F5): `n21 : N21` is proved in
`OneTheorem/Moser/AfterMap.lean`.

Helpers that other packages can use, all with the prefix `F6.`:
* `taylor2`, `exists_det_bound`: Taylor's formula with a remainder of second order, for functions
  and for `det(1 - B)`; `exists_Q_bound`: the remainder `Q_w` of Lemma 17;
* `cs`, `integral_div`, `integral_ibp`, `integral_kinD`: Cauchy-Schwarz and integration by parts on
  the cell `[0,ℓ)^d`;
* `exists_energy_bound`: Lemma 17 with the weights as hypotheses;
* `Wts`, `exists_wts`: the weights `s = j M^δ`, `W`, `κ = h M^{-1/d-δ}` and the bounds that Lemma 17
  uses, with constants before `R`; `exists_pot`: the test potential is absorbed for small `h`;
* `exists_facts`: Lemma 5 for a projection in terms of these weights; `exists_map`: Lemmas 14 and 16
  for its density error.
-/
