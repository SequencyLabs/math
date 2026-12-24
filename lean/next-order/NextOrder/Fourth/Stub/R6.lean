module

public import NextOrder.Fourth.Rods.TraceCell
public import NextOrder.Fourth.Rods.PacketDecay
public import NextOrder.Fourth.Rods.PacketTimeDecay

/-!
# Interface of the package R6: the trace with packets, decay of matrix elements (T1, T2, T2')

The package is finished; the namespace is `NextOrder.Fourth.Rods`.

* `trace_cell_packets` (T1): `Fourth/Rods/TraceCell.lean`.
* `pkf_mem_InW`, `inner_pkf_InW` (T2), `pkf_sub_pk`: `Fourth/Rods/PacketDecay.lean`.
* `time_pkf_decay` (T2'): `Fourth/Rods/PacketTimeDecay.lean`.
-/
