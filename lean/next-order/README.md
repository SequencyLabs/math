# Closed orbits, Slater determinants, and the fourth-order term

Lean 4 formalization (pinned to Mathlib `v4.37.0`, building on `../kinetic`) of three results on the semiclassical kinetic energy at fixed density $\rho_N(x) = \rho(N^{-1/d} x)$ ($h = N^{-1/d}$, $d \ge 2$):

1. **Next-order expansion for mixed states (`NextOrder.targets`, `NextOrder.auxiliary`):** $T(\rho_N) = B(\rho_N) + N^{1-2/d}\bigl(\beta_d P(\rho) + m_h(\rho)\bigr) + o(N^{1-2/d})$, failure of Kirzhnits $\beta_d P$ for $(1+|x|^2)^{-d}$ and Gaussian-decay densities, exact limit-point interval $[\frac{7}{135}, \frac{31}{135}]$ in $d=3$, and the Rajchman criterion with smooth converse.
2. **Next-order equality for Slater determinants (`NextOrder.OneTheorem.oneTargets`):** $T_{\mathrm{S}}(\rho_N) = T(\rho_N) + o(N^{1-2/d})$ on $\mathbb{R}^d$ for the class $\mathcal{D}$ (including radial Gaussians, $(1+|x|^2)^{-d}$, and Gaussian-decay counterexamples), plus exact equality $T_{\mathrm{S}}(\rho) = T(\rho)$ per cell for periodic densities.
3. **Fourth-order term (`NextOrder.Fourth.fourthTargets`, `fourthDetTargets`):** failure of any $h^4$ coefficient for radial Gaussians ($d \ge 2$, error $\ge c h^{5/2}$) and for a 3D crystal of parallel rods (error $\ge c h^{7/2}$), and validity of Hodges's $h^4 T_4$ expansion (with $O(h^5)$ remainder) for smooth positive one-variable periodic densities, for both mixed states and Slater determinants.

## Statement files

To audit what is proved, only the statement files need to be read:

- [`NextOrder/Plain/Definitions.lean`](NextOrder/Plain/Definitions.lean) & [`NextOrder/Statement.lean`](NextOrder/Statement.lean): mixed-state next-order theorems (`NextOrder.Plain.*`, `NextOrder.targets`, `NextOrder.auxiliary`).
- [`NextOrder/OneTheorem/Plain/Definitions.lean`](NextOrder/OneTheorem/Plain/Definitions.lean) & [`NextOrder/OneTheorem/Statement.lean`](NextOrder/OneTheorem/Statement.lean): Slater determinant next-order theorems (`NextOrder.OneTheorem.oneTargets`, `MainWhole`).
- [`NextOrder/Fourth/Plain/Definitions.lean`](NextOrder/Fourth/Plain/Definitions.lean) & [`NextOrder/Fourth/Statement.lean`](NextOrder/Fourth/Statement.lean): fourth-order theorems for mixed states and determinants (`fourthTargets`, `fourthDetTargets`).

## Verification

From this directory (do not run `lake update`):

```sh
lake exe cache get
lake build
```

To verify that all headline theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`, run `#print axioms` on `NextOrder.{targets,auxiliary}`, `NextOrder.OneTheorem.oneTargets`, and `NextOrder.Fourth.{fourthTargets,fourthDetTargets}`.

## Comparison with the challenge file

[`NextOrder/Challenge.lean`](NextOrder/Challenge.lean) states the main theorems without proofs (`comparator.json` configures `lake comparator`). On Linux with `bubblewrap` as a non-root user, clone outside `/home`, `/root`, `/tmp`, `/run`, and `/var` (e.g., `/srv`) so the sandbox can see `../kinetic`:

```sh
lake exe cache get && lake build Kinetic && rm -rf .lake/build && lake comparator --paranoid
```

Downloaded Mathlib files and `../kinetic` (which has its own challenge file) are trusted here.
