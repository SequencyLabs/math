module

public import NextOrder.OneTheorem.DefsOrbit
public import NextOrder.OneTheorem.Fermi.ArrivalPhase
public import NextOrder.OneTheorem.Fermi.Arrival

/-!
# Interface of the package C2: one packet that arrives at the point `x`

The package is finished: this file only passes on its modules `OneTheorem/Fermi/{ArrivalPhase,
Arrival}.lean`.  The statement is `NextOrder.OneTheorem.Upper.arrival`.

`z = (y,ξ₀)` is a point of the energy shell whose orbit is at `x` at the time `τ` and at no other
time of `[-b,b]`.  Packets start at `(y, ξ₀ + √h η)`.  This is `Ret.pointwise` for `x ≠ y`: near
the arrival `Ret.return_replace` replaces the evolved packet by an explicit Gaussian.

Helpers that other packages can use, in the namespace `NextOrder.OneTheorem.C2`:
* `orbInt_add`, `flow_after`: the orbit after the time `τ`;
* `phase_arrival`, `tendsto_position_arrival`, `arrival_limit`: the limit on the scale `√h` in time;
* `arrG`: the function `G` of `arrival`; `arrival_aux`: the statement with this `G`, for `w` that is
  only continuous;
* `pkf_shift`: the packet at `(y, ξ₀ + √h η)` is the one at `(y,ξ₀)` with the profile `gau0 η`.
-/
