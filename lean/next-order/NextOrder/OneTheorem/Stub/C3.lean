module

public import NextOrder.OneTheorem.Fermi.PacketSum
public import NextOrder.OneTheorem.Fermi.TimeWindow
public import NextOrder.OneTheorem.Fermi.ShortOrbitVolume

/-!
# Interface of the package C3: decay of the contributions of packets; uniform bound of the kernel

The package is finished: `integral_Fk` in `Fermi/PacketSum.lean`, `Fk_decay` in
`Fermi/TimeWindow.lean`, `Dk_bound` in `Fermi/ShortOrbitVolume.lean`.

`w` is supported in `J = {a ≤ |t| ≤ b}` with `a > 0`.  Compared with `Op.packet_time_decay` the
integral over the time is restricted to `J`; without this the bound near `x = y` is false.

Helpers that other packages can use, all with the prefix `C3.`:
* `Win a b = J`, `packet_window_decay` (`Op.packet_time_decay` with `J`, free exponents);
* `Fk_enorm_le`: the bound for one packet, energies near `0` and other energies;
* `near_facts`: for `|m(ξ) - W(y)| ≤ min (v₀/2) 1` one has `m(ξ) = |ξ|²`, `√W/2 ≤ |ξ| ≤ 2√W`;
* `measurable_expR`, `expR_smul`, `continuous_flow_pos`, `flow_neg_pos`;
* `angle_le`, `forward_le`, `window_le`: integrals over directions, momenta and times;
* `lintegral_scaled`, `lintegral_weight_lt_top`, `lintegral_wgt`, `lintegral_wgt1`: weights.
-/
