module

public import NextOrder.OneTheorem.Fermi.Dominate
public import NextOrder.OneTheorem.Fermi.KernelLimit

/-!
# Interface of the package C4: the kernel at positive distance (Lemma 8, pointwise)

The package is finished: `Dk_limit` in `OneTheorem/Fermi/KernelLimit.lean`.  For `w` supported on
one side of `0` and `x ≠ y` in the closed ball `B_R`, `Dk(x,y) = c(x,y) e^{iσ(Th/h + Iv)} + o(1)` as
`h → 0`, with a bounded measurable function `c` that does not depend on `V`.

Helpers that other packages can use, all with the prefix `C4.`:
* `flow_eq_expR`: positions on an orbit as values of `expR`, for both signs of the time;
  `flow_neg_fst`, `flow_sign`, `flow_arrives`, `arrives_once`, `phase_eq`;
* `traj_flow`: orbits of `|p|² - W` with an energy `< 4` are trajectories of `m(p) - W`;
* `lower_near`, `lower_far`: lower bounds for the energy plus the distance from `x`;
* `majorant_near`, `majorant_far`: bounds of `Fk` for fixed `x ≠ y`;
* `Dk_eq`: `Dk = (2π)^{-(d+1)} h^{-d/2} ∫ Fk`; `continuous_Dk`: joint continuity in `(x,y)`;
* `limit_point`: the limit at one pair of points.
-/
