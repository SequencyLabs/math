module

public import NextOrder.Fourth.Results.Gauss
public import NextOrder.Fourth.Results.Rods
public import NextOrder.Fourth.Stub.E

/-!
# All results of the fourth-order part

The statements are in `NextOrder/Fourth/Statement.lean`.

* `fourthTargets : FourthTargets`: the six results together;
* `fourthAuxiliary : FourthAuxiliary`: the facts that give the definitions their meaning.

Each result is also a theorem of its own, without hypotheses:

| Theorem | Statement | Proof |
|---|---|---|
| G | `GaussianHalfOrder` | `Gauss.gaussianHalfOrder` (in `Results/Gauss.lean`) |
| G | `GaussianEveryCoefficient` | `gaussianEveryCoefficient` |
| G | `Atomic.GaussianAtomic` | `gaussianAtomic` |
| R | `DiscsThirdOrder` | `discsThirdOrder` |
| R | `RodsEveryCoefficient` | `rodsEveryCoefficient` |
| E | `OneVariable` | `oneVariable` (in `OneVariable/Main.lean`) |

`Results/Further.lean` contains Theorem G along integer particle numbers for every `d ≥ 2`, and
`T₄ > 0` for `d = 3` and every periodic density that is not constant.

The modules `NextOrder/Fourth/Stub/*.lean` were interfaces while the proof was being written.  Now
each of them contains no statement and only imports the modules that contain the proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace NextOrder.Fourth

/-- **Theorems G, R and E.** -/
theorem fourthTargets : FourthTargets :=
  Checks.fourthTargets_of Gauss.gaussianCore Rods.rodsCore oneVariable

/-- **The facts about the definitions.** -/
theorem fourthAuxiliary : FourthAuxiliary := Checks.fourthAuxiliary

/-- **Theorem G, every coefficient**: for Gaussian densities the second term is right, and every
coefficient of `h⁴` is wrong. -/
theorem gaussianEveryCoefficient : GaussianEveryCoefficient := fourthTargets.2.1

/-- **Theorem G in atomic units**: `d = 3`, two spin states, real and integer `N`. -/
theorem gaussianAtomic : Atomic.GaussianAtomic := fourthTargets.2.2.1

/-- **Theorem R, discs in the plane**: the error is at least of the order `h³`. -/
theorem discsThirdOrder : DiscsThirdOrder := fourthTargets.2.2.2.1

/-- **Theorem R, parallel rods**: the second term is right, the error is at least of the order
`h^{7/2}`, and every coefficient of `h⁴` is wrong. -/
theorem rodsEveryCoefficient : RodsEveryCoefficient := fourthTargets.2.2.2.2.1

end NextOrder.Fourth
