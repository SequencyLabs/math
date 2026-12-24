module

public import NextOrder.Fourth.Gauss.MomentArea
public import NextOrder.Fourth.Gauss.MomentSecond

/-!
# Interface of the package G7: the constants (S4)

The package is finished: `moment_area` is proved in `Fourth/Gauss/MomentArea.lean`, `moment_second`
in `Fourth/Gauss/MomentSecond.lean`.

Helpers that other packages can use, in the namespace `NextOrder.Fourth.G7`: the action and the area
as integrals over the half line, also for `λ = 0` (`act_half`, `aa_half`), all moments of the area
(`moment`, `moment_zero`) and of `Ξ` (`moment_xi`), `aa 0 0` (`aa_zero_zero`), the periods with the
power `-1/2` of `p` as real integrals for almost every `L` (`per_singular`).
-/
