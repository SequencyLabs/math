# Closed orbits and the gradient correction

Lean 4 formalization (pinned to Mathlib `v4.37.0`) of the next-order semiclassical asymptotics for the grand-canonical fermionic kinetic energy $T(\rho)$ at fixed density in dimensions $d \ge 2$:

$$T(\rho_N) = B(\rho_N) + N^{1-2/d}\bigl(\beta_d P(\rho) + m_h(\rho)\bigr) + o(N^{1-2/d}), \qquad \rho_N(x) = \rho(N^{-1/d}x),\ h = N^{-1/d},$$

where $B(\rho) = c_{\mathrm{TF}}\int\rho^{1+2/d}$, $P(\rho) = \int|\nabla\sqrt\rho|^2$, $\beta_d = \frac{d-2}{3d}$, and $m_h(\rho)$ is the oscillating correction from closed classical orbits on the Fermi surface.

## Main results proved

1. The Kirzhnits correction $\beta_d P(\rho_N)$ fails for $(1+|x|^2)^{-d}$ and for smooth, strictly positive densities with Gaussian decay.
2. Exact next-order expansion with $-\frac{1}{24}\mathcal{A}(\rho) \le m_h(\rho) \le \frac{1}{12}\mathcal{A}(\rho)$ for smooth, bounded, strictly positive $\rho$ with $\sqrt\rho \in H^1(\mathbb{R}^d)$ and for smooth positive periodic densities.
3. Exact limit-point interval $\bigl[\beta_d - \frac{1}{2}q_d, \beta_d + q_d\bigr]$ for $(1+|x|^2)^{-d}$ ($\bigl[\frac{7}{135}, \frac{31}{135}\bigr]$ vs. $\beta_3 = \frac{15}{135}$ in $d=3$).
4. Rajchman criterion on the weighted closed-orbit action distribution, including radial Gaussians, generic smooth periodic densities, and a smooth converse with positive-measure closed orbits.

## Statement files

To audit what is proved, only the statement files need to be read:

- [`NextOrder/Plain/Definitions.lean`](NextOrder/Plain/Definitions.lean): standalone statements of the main theorems importing only Mathlib (proved in [`NextOrder/Plain/Theorems.lean`](NextOrder/Plain/Theorems.lean)).
- [`NextOrder/Statement.lean`](NextOrder/Statement.lean): full definitions and statements (`Targets`, `Auxiliary`), proved in [`NextOrder/Results/Main.lean`](NextOrder/Results/Main.lean).
- [`NextOrder/AtomicUnits.lean`](NextOrder/AtomicUnits.lean) and [`NextOrder/Propagators.lean`](NextOrder/Propagators.lean): atomic-unit formulation and metaplectic propagator existence/uniqueness.

## Verification

From this directory (do not run `lake update`):

```sh
lake exe cache get
lake build
```

To check that the headline theorems depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```sh
lake env lean --stdin <<'EOF'
import NextOrder
#print axioms NextOrder.targets
#print axioms NextOrder.auxiliary
#print axioms NextOrder.Plain.expectedTermFails
#print axioms NextOrder.Plain.fishEyeLimitPoints
#print axioms NextOrder.Plain.expansion
#print axioms NextOrder.Plain.criterion
#print axioms NextOrder.Plain.genericPeriodic
#print axioms NextOrder.Plain.converseFails
#print axioms NextOrder.AtomicUnits.atomicUnits
EOF
```
