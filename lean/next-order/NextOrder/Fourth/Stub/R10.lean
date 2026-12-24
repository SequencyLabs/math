module

public import NextOrder.Fourth.Rods.CircleTube
public import NextOrder.Fourth.Rods.SymmetryAverage
public import NextOrder.Fourth.Rods.NearReduction

/-!
# Interface of the package R10: the reduction near the circles (T8a)

The package is finished: this file only passes on its modules (namespace `NextOrder.Fourth.Rods`).

* `integral_circTube` (`Rods/CircleTube`): polar coordinates around the axis, for a function with
  the symmetries;
* `R10.avgR_rotate`, `R10.avgR_translate`, `R10.continuous_avgR` (`Rods/SymmetryAverage`): the
  symmetries and the continuity of `avgR`;
* `near_reduction` (`Rods/NearReduction`): near the circles the crystal can be replaced by one rod,
  and then all the symmetries are used.
-/
