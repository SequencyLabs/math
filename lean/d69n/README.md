# Shared quantum-chemistry foundations (`D69N`)

Lean 4 library (pinned to Mathlib `v4.37.0`) providing shared analytic foundations used by [`../results/`](../results/README.md): Coulomb potentials, Newton's theorem, Hardy inequalities, Sobolev spaces, Slater determinants, cutoffs, mollifiers, and hydrogen-atom spectral estimates.

## Verification

From this directory (do not run `lake update`):

```sh
lake exe cache get
lake build
```
