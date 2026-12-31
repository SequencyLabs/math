# Lean formalizations

This directory contains self-contained Lean 4 formalizations of results in this repository. Each subdirectory is an independent Lake project pinned to a specific Lean and Mathlib release.

## Projects

| Directory | Result | Lean / Mathlib |
|---|---|---|
| [`kinetic/`](kinetic/README.md) | Two-sided $\varepsilon$-free semiclassical kinetic energy bounds for fermions ($d \ge 2$) | `v4.37.0` |
| [`next-order/`](next-order/README.md) | Closed orbits, Slater-determinant next-order equality, and the fourth-order term at fixed density ($d \ge 2$) | `v4.37.0` |
| [`determinant/`](determinant/README.md) | Uniform and sharp semiclassical kinetic energy bounds for Slater determinants ($d \ge 2$) | `v4.37.0` |
| [`d69n/`](d69n/README.md) | Shared analytic and quantum-chemistry foundations for `results/` | `v4.37.0` |
| [`results/`](results/README.md) | Slater-determinant barrier for large molecules, $\mathrm{H}_2/\mathrm{H}_3$ exchange splitting, and 3D dilute electron gas | `v4.37.0` |

## Verifying a project

Install [elan](https://github.com/leanprover/elan), then from inside a project directory (for example `lean/kinetic/`):

```sh
lake exe cache get
lake build
```

Do not run `lake update`, which would unpin Mathlib from `lake-manifest.json`.
