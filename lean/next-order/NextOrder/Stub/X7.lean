module

public import NextOrder.Defs
public import NextOrder.Examples.ActionMeasure
public import NextOrder.Examples.OnePhase
public import NextOrder.Examples.Criterion

/-!
# Interface of the package X-7

The package is finished: this module only passes on its files.

* `NextOrder/Examples/OnePhase.lean`: `Ex.mh_onePhase` (X13, Corollary 8.3);
* `NextOrder/Examples/Criterion.lean`: `Ex.mh_tendsto_of_actRaj`, `Ex.actRaj_of_mh_le`,
  `Ex.actionGap_periodic` (X14, Theorem 9.1);
* `NextOrder/Examples/ActionMeasure.lean`: `Ex.isRajchman_iff`.
-/
