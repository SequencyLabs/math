module

public import NextOrder.Fourth.Gauss.TestDensity
public import NextOrder.Fourth.Gauss.CountingDuality

/-!
# Interface of the package G13: duality with a counting bound (A1, A2)

The package is finished.  The statements are proved, under the same names, in
`Fourth/Gauss/TestDensity.lean` (`h1_approx`: test functions are dense in `H¹(ℝ^d)`) and
`Fourth/Gauss/CountingDuality.lean` (`dual_count`).

Helpers that other packages can use, all with the prefix `G13.`: continuity of translations in `L²`
(`translate_small`), mollifiers (`mollify_close`, `fderiv_mollify`), quadratic forms with a bounded
weight (`quad_comb`, `quad_close`), Gram matrices (`gram_le`), the bound for finitely many real
functions of `H¹` (`family_bound`) and for one admissible operator (`admissible_bound`).
-/
