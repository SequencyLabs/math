# Two-sided semiclassical kinetic energy bounds for fermions

Lean 4 formalization (pinned to Mathlib `v4.37.0`) of the $\varepsilon$-free two-sided Thomas--Fermi kinetic energy bound with gradient error for fermions in dimensions $d \ge 2$:

$$\left|T_{\mathrm{GC}}(\rho) - c_{\mathrm{TF}}\,q^{-2/d}\int_{\mathbb{R}^d}\rho(x)^{1+2/d}\,dx\right| \le C_d \int_{\mathbb{R}^d}|\nabla\sqrt{\rho}(x)|^2\,dx,$$

where $T_{\mathrm{GC}}(\rho)$ is the infimum of $\operatorname{Tr}(-\Delta\gamma)$ over trace-class density matrices $0 \le \gamma \le 1$ on $L^2(\mathbb{R}^d;\mathbb{C}^q)$ with spin-summed density $\rho$, and $c_{\mathrm{TF}} = \frac{d}{d+2}\frac{(2\pi)^2}{|B_1|^{2/d}}$.

## Statement files

To audit what is proved, only the statement files need to be read:

- [`Kinetic/Statement.lean`](Kinetic/Statement.lean): operator-theoretic formulation (`LowerHeadline`, `UpperHeadline`, `TwoSidedHeadline`), importing only Mathlib.
- [`Kinetic/Textbook/Statement.lean`](Kinetic/Textbook/Statement.lean): independent eigenfunction/occupation-number formulation (`Kinetic.Textbook.MainTheorem`), importing only Mathlib.

The proved theorems are:

- `Kinetic.lowerHeadline` in [`Kinetic/Lower/Main.lean`](Kinetic/Lower/Main.lean)
- `Kinetic.upperHeadline` in [`Kinetic/Upper/Main.lean`](Kinetic/Upper/Main.lean)
- `Kinetic.twoSidedHeadline` in [`Kinetic/TwoSided.lean`](Kinetic/TwoSided.lean)
- `Kinetic.Textbook.mainTheorem` in [`Kinetic/Textbook/Main.lean`](Kinetic/Textbook/Main.lean)

## Verification

From this directory:

```sh
lake exe cache get
lake build
```

To check axioms (`propext`, `Classical.choice`, `Quot.sound`), run `#print axioms` on `Kinetic.{lowerHeadline,upperHeadline,twoSidedHeadline}` and `Kinetic.Textbook.mainTheorem` via `lake env lean --stdin`.

## Comparison with the challenge file

[`Kinetic/Challenge.lean`](Kinetic/Challenge.lean) states the main theorems without proofs (`comparator.json` configures `lake comparator`). On Linux with `bubblewrap` as a non-root user:

```sh
lake exe cache get && rm -rf .lake/build && lake comparator --paranoid
```

Downloaded Mathlib `.olean` files are not rebuilt inside the sandbox and are trusted here.
