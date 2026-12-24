module

public import NextOrder.OneTheorem.Saddle.FiniteRank
public import NextOrder.OneTheorem.Saddle.Minimise
public import NextOrder.OneTheorem.Saddle.StateLimit

/-!
# Interface of the package D1: ground states of `-k²Δ - u` on the torus as finite sums

Proved in `OneTheorem/Saddle/{FiniteRank,Minimise,StateLimit}.lean`: `states_min`, `states_convex`,
`states_compact`, `Eig.state_facts`.

A state is given by an eigenbasis `(e, φ)` of `K = -k²Δ - u` and occupation numbers `θ` with `Occ e
θ`; its density is `rhoT φ θ`, its trace `∑ θ_i`, its energy `Tr Kγ = ∑ θ_i e_i`.  There are no
trace class operators here: only finitely many `θ_i` are not `0`, because `e_i → ∞`.
-/
