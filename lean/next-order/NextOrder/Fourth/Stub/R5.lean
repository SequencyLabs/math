module

public import NextOrder.Fourth.Rods.NearbyOrbits
public import NextOrder.Fourth.Rods.LocalPotential
public import NextOrder.Fourth.Rods.LocalityOrbit
public import NextOrder.Fourth.Rods.LocalFilter

/-!
# Interface of the package R5: the local form of the filter (F1, F2, F3)

The package is finished: this file only passes on its modules.

* `Rods.traj_close` (`Rods/NearbyOrbits`): trajectories of nearby potentials;
* `R5.local_pot` (`Rods/LocalPotential`): a potential that is nearly constant and equal to `W` near
  a point;
* `Rods.locality` (`Rods/LocalityOrbit`): only the potential near the orbit counts;
* `Rods.local_filter_InW` (`Rods/LocalFilter`): the local action filter.
-/
