# Slater-determinant wall, hydrogen exchange splitting, and dilute electron gas

Lean 4 formalization (pinned to Mathlib `v4.37.0`, building on `../d69n`, `../kinetic`, and `../determinant`) of three results in mathematical quantum chemistry:

1. **Exponential Slater-determinant barrier for large molecules (`Results.Wall`):** for molecules with bounded nuclear charges, minimum internuclear separation, bounded net charge, and total spanning-tree length at most $LN$, every linear combination of at most $e^{cN}$ Slater determinants (even allowing $cN$-fold excitations) has overlap at most $e^{-dN}$ with the low-energy subspace within $bN$ of the ground-state energy (`Results.Wall.target`), yielding four consequences for Hartree--Fock, multi-determinant spans, ground-state overlaps, and fixed-rank configuration interaction (`Results.Wall.correlationEnergy`, `spanOfDeterminants`, `groundStateOverlap`, `ciFixed`).
2. **Asymptotic exchange splitting of $\mathrm{H}_2$ and equilateral $\mathrm{H}_3$ (`Results.Exchange`):** as the internuclear distance $a \to \infty$, $(E_{\mathrm{triplet}} - E_{\mathrm{singlet}}) / (a^{5/2} e^{-2a}) \to \gamma$ for $\mathrm{H}_2$ and $(E_{\mathrm{quartet}} - E_{\mathrm{doublet}}) / (a^{5/2} e^{-2a}) \to \frac{3}{2}\gamma$ for equilateral $\mathrm{H}_3$ (`Results.Exchange.target`).
3. **Second-order quantum correction for the 3D dilute electron gas (`Results.DiluteGas`):** the thermodynamic energy per volume of 3D jellium at density $\rho \to 0$ expands as $A\rho^{4/3} + B\rho^{3/2} + o(\rho^{3/2})$ uniformly in spin multiplicity, with variational harmonic characterization of $B \ge \sqrt{2\pi}$ (`Results.DiluteGas.target`) and a finite-$N$ comparison bound (`Results.DiluteGas.finiteTarget`).

## Statement and challenge files

- [`Results/Wall/Definitions.lean`](Results/Wall/Definitions.lean), [`Results/Wall/HartreeFock.lean`](Results/Wall/HartreeFock.lean), [`Results/Wall/Challenge.lean`](Results/Wall/Challenge.lean), [`Results/Wall/ChallengeConsequences.lean`](Results/Wall/ChallengeConsequences.lean)
- [`Results/Exchange/Defs.lean`](Results/Exchange/Defs.lean), [`Results/Exchange/Statement.lean`](Results/Exchange/Statement.lean), [`Results/Exchange/Challenge.lean`](Results/Exchange/Challenge.lean)
- [`Results/DiluteGas/Definitions.lean`](Results/DiluteGas/Definitions.lean), [`Results/DiluteGas/Statement.lean`](Results/DiluteGas/Statement.lean), [`Results/DiluteGas/Challenge.lean`](Results/DiluteGas/Challenge.lean)

## Verification

From this directory (do not run `lake update`):

```sh
lake exe cache get
lake build
```

## Comparison with the challenge files

The JSON configs in `challenges/` (`determinant-wall.json`, `determinant-wall-consequences.json`, `exchange-splitting.json`, `dilute-gas.json`) configure `lake comparator` against the corresponding `Challenge*.lean` modules. On Linux with `bubblewrap` as a non-root user, clone outside `/home`, `/root`, `/tmp`, `/run`, and `/var`, build the sibling dependencies (`d69n`, `kinetic`, `determinant`), and run:

```sh
lake comparator --paranoid challenges/dilute-gas.json
```

(and similarly for the other three JSON files in `challenges/`).
