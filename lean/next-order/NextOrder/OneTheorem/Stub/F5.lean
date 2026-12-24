module

public import NextOrder.OneTheorem.Moser.TorusChange
public import NextOrder.OneTheorem.Moser.Transport
public import NextOrder.OneTheorem.Moser.EnergyIdentity

/-!
# Interface of the package F5: exact identities for orbitals after a change of variables

The package is finished.  Setting: `n` smooth orthonormal functions `u_i` on the torus with
`h^d ∑|u_i|² = g > 0`; a diffeomorphism `ψ = id - w` of the torus with the inverse `φ'` and
`f(ψ) det Dψ = g`, `f > 0`.  Then the functions `v_i = f^{1/2}(u_i/g^{1/2}) ∘ φ'` are orthonormal,
and `h^d ∑|v_i|² = f`.  Formulas (5.7), (10.2) to (10.5).

* `TMap.integral_comp` (`Moser/TorusChange.lean`): change of variables on the torus;
* `transport_orb` (`Moser/Transport.lean`): the orbitals after the map;
* `transport_energy` (`Moser/EnergyIdentity.lean`): their energy.

Helpers that other packages can use, all in the namespace `Upper.F5`:
* `setIntegral_eq`, `isTiling_image`, `per_phi`: cells, and the image of a cell under `ψ`;
* `integral_pull`: `∫ (f/g(φ')) K(φ') dx = ∫ K dy` for continuous periodic `K`;
* `mul_fderiv_phi`, `fderiv_phi_eq`, `norm_fderiv_phi`: the derivative of `φ'`;
* `kinD_vT`, `cross_sq`, `cross_le`: the exact density of the kinetic energy of the `v_i`;
* `exists_log_det`: `|log det(1-B)| ≤ C|B|`; `sum_sq_expand`: (10.3);
* `div_flux`, `integral_linear`: (10.4) and (10.5) for one eigenfunction; `lapl_dens`.
-/
