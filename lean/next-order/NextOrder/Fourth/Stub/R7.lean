module

public import NextOrder.Fourth.Rods.FlowOfCut
public import NextOrder.Fourth.Rods.UniformApprox
public import NextOrder.Fourth.Rods.CriticalPhase

/-!
# Interface of the package R7: packets near the energy surface (T3, T4a)

The package is finished (namespace `NextOrder.Fourth.Rods`):

* `traj_flow` (`Rods/FlowOfCut`), with `R7.energyH_flow`, `R7.norm_sq_flow`;
* `approx_packet_uniform` (`Rods/UniformApprox`), with `R7.norm_linFlow_le`,
  `R7.exists_orbGau_uniform`, and `R7.exists_approx_shell`, the same estimate on the energy surface
  with one constant for a whole class of potentials;
* `phaseF_critical` (`Rods/CriticalPhase`), with the derivative of the phase at every point and
  time, `R7.fderiv_phaseF`, and the smoothness of `actG`, `phaseF` and of the flow in `(z,t)`.
-/
