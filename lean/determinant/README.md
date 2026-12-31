# Uniform kinetic energy bounds for Slater determinants

Lean 4 formalization (pinned to Mathlib `v4.37.0`) of uniform and sharp semiclassical kinetic energy upper bounds for Slater determinants with a prescribed density $\rho$ on $\mathbb{R}^d$ ($d \ge 2$, $q \ge 1$ spin states, $N \ge 1$ particles):

$$T_{\mathrm{S}}(\rho) \le q^{-2/d} B(\rho) + C(d)\Bigl(\int_{\mathbb{R}^d} |\nabla\sqrt{\rho}|^2 + \Bigl(\frac{q}{N}\Bigr)^{2/3} q^{-2/d} B(\rho)\Bigr),$$

where $B(\rho) = c_{\mathrm{TF}} \int \rho^{1+2/d}$ is the spinless Thomas–Fermi energy and the $(q/N)^{2/3}$ term can be dropped for $d \ge 3$.

## Main results proved

1. **Bound with a tolerance** (`Determinant.toleranceHeadline`): for every $d \ge 2$ and $\varepsilon > 0$, $T_{\mathrm{S}}(\rho) \le (1+\varepsilon) q^{-2/d} B(\rho) + C(d,\varepsilon) \int |\nabla\sqrt{\rho}|^2$, uniformly in $q, N \ge 1$.
2. **Sharp bound** (`Determinant.sharpHeadline`): uniform sharp upper bound for all $d \ge 2$, and without the $(q/N)^{2/3}$ remainder for all $d \ge 3$.
3. **Standalone Mathlib-only statements** (`Determinant.PC5584.statement_holds`, `Determinant.PC5584.sharpStatement_holds`): independent restatements in `Determinant/SecondStatement.lean`.
4. **Slowly varying densities** (`Determinant.leadingOrder`, `Determinant.leadingOrder_dilate`, `Determinant.leadingOrder_rate`): leading-order Thomas–Fermi asymptotics for $d \ge 2$ and the $O(\lambda^{-2/d})$ rate for $d \ge 3$.

## Statement files

To audit what is proved, only the statement files need to be read:

- [`Determinant/Statement.lean`](Determinant/Statement.lean): definitions (`IsSlater`, `slaterInf`, `ToleranceHeadline`, `SharpHeadline`), proved in [`Determinant/Tolerance.lean`](Determinant/Tolerance.lean) and [`Determinant/Sharp.lean`](Determinant/Sharp.lean).
- [`Determinant/SecondStatement.lean`](Determinant/SecondStatement.lean): standalone statements importing only Mathlib, proved in [`Determinant/Sanity/PC5584.lean`](Determinant/Sanity/PC5584.lean) and [`Determinant/Sanity/SharpSecond.lean`](Determinant/Sanity/SharpSecond.lean).
- [`Determinant/Leading.lean`](Determinant/Leading.lean) and [`Determinant/LeadingRate.lean`](Determinant/LeadingRate.lean): slowly varying density asymptotics and rate.

## Verification

From this directory (do not run `lake update`):

```sh
lake exe cache get
lake build
```

To verify that all headline theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`, run `#print axioms` on `Determinant.{toleranceHeadline,sharpHeadline,leadingOrder,leadingOrder_rate}` and `Determinant.PC5584.{statement_holds,sharpStatement_holds}`.

## Comparison with the challenge file

[`Determinant/Challenge.lean`](Determinant/Challenge.lean) states the main theorems without proofs (`comparator.json` configures `lake comparator`). On Linux with `bubblewrap` as a non-root user, clone outside `/home`, `/root`, `/tmp`, `/run`, and `/var` (e.g., `/srv`) so the sandbox can see `../kinetic`:

```sh
lake exe cache get && lake build Kinetic && rm -rf .lake/build && lake comparator --paranoid
```

Downloaded Mathlib files and `../kinetic` (which has its own challenge file) are trusted here.
