module

public import NextOrder.OneTheorem.DefsOrbit
public import NextOrder.OneTheorem.Fermi.RiemannLebesgue
public import NextOrder.OneTheorem.Fermi.RealKernel
public import NextOrder.OneTheorem.Fermi.Oscillating

/-!
# Interface of the package C5: operators with bounded kernels, oscillating kernels (for Lemma 9)

The package is finished: `tendsto_integral_exp_phase` in `OneTheorem/Fermi/RiemannLebesgue.lean`,
`exists_kernelOp` in `OneTheorem/Fermi/RealKernel.lean`, `osc_form_small` in
`OneTheorem/Fermi/Oscillating.lean`.  No statement was changed.

Helpers that other packages can use, all with the prefix `C5.`:
* `exists_nhds_null`, `map_absolutelyContinuous`: the preimage of a null set of the line under a
  `C¹` function with a non-zero derivative has measure `0`;
* `isCompactOperator_of_hilbertSchmidt`: the criterion of Hilbert and Schmidt on a real space;
* `kerOp`, `kerOp_ae`, `inner_kerOp`, `isCompactOperator_kerOp`: the operator with a bounded kernel
  on `L²(μ; ℝ)`, `μ` finite;
* `norm_integral_mul_sq_le`: the inequality of Cauchy and Schwarz; `form_pow_four_le`,
  `abs_form_re_le`: the bound of a form by the norm of `∫ K(x,y) conj K(x',y) dy`;
* `ae_ne`: the diagonal of `B_R × B_R` has measure `0` for `d ≥ 1`.
-/
