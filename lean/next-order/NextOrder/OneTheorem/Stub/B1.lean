module

public import NextOrder.OneTheorem.Local.PointNear
public import NextOrder.OneTheorem.Local.PointLocal

/-!
# Interface of the package B1: a localised point under the propagator on `ℝ^d`

`ψ(t) = e^{itH/h} χ(hD)δ_y`, `H = m(hD) - U`, `|t| ≤ t₀`.  In the time `t₀` positions and momenta
change by at most `1/64` (`LFrame.slow`), so `ψ(t)` stays near `y` and has only momenta `|p| <
K+2`, where `m(p) = |p|²`.

The package is finished: `prop_pt_near`, `pt_tail`, `norm_pt_le` in
`OneTheorem/Local/PointNear.lean`, `prop_pt_weak` in `OneTheorem/Local/PointLocal.lean`.

Helpers that other packages can use, all with the prefix `B1.`:
* `norm_le_of_weight`, `norm_le_of_weight_fourier`: norms of functions that are dominated by a power
  of the distance from the centre times an element of a ball `InW`;
* `norm_apply_pt_le`: a bound for an operator on the packets gives a bound on the point vector;
* `far_le`, `far_opX`: `F(x) f(hD) ψ(t) = O(h^∞)` for `F = 0` in the ball `|x-y| < 1/32`;
* `high_le`: `ψ(t)` has no momenta `|p| ≥ K+2`, up to `O(h^∞)`;
* `exists_mult`: `G(hD)ψ(t) = O(h^∞)` in `L²`, if `|G| ≤ 1+|p|²` and `G = 0` for `|p| < K+2`;
* `exists_momenta`: `hD_jψ(t)` and `(hD_j)²ψ(t)` in the weak sense;
* `weak_form`: the commutator of `-h²Δ` with a cut-off function in weak form, for every `ψ ∈ L²`
  with `hD_jψ`, `(hD_j)²ψ ∈ L²`; `laplacian_eq`: the Laplacian in coordinates.
-/
