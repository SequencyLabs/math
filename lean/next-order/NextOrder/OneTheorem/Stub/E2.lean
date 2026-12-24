module

public import NextOrder.OneTheorem.Map.SpreadBounds

/-!
# Interface of the package E2: ray integrals, the functions `ϖ` and `f₁` (Section 5.1)

The package is finished: `vpi_bounds`, `f1_facts`, `f1_bounds` are in
`OneTheorem/Map/SpreadBounds.lean`.  The explicit functions `tauC, zetC, rayInt, vpi, f1, ftor` are
defined in `OneTheorem/DefsTorus.lean`.  The side of the torus is `ℓ = h^{-C₃}`.

Helpers that other packages can use, all with the prefix `E2.`:
* `Dat ρ ε r₀` (hypotheses on `ρ`, from `exists_dat`) and `Small ρ r₀ C₃ h` (what is used of a small
  `h`; `Dat.eventually_small`: for `C₃ ≥ C₀` all small `h` have it).  Every estimate below holds for
  all `h` with `Small ρ r₀ C₃ h`, so one condition on `h` serves all orders and all `δ`;
* `rayM m g x = ∫_0^∞ s^m g(sx) ds` for vector-valued `g`: `hasFDerivAt_rayM`, `contDiffAt_rayM`,
  `norm_iteratedFDeriv_rayM_le`; `rayInt_smul`; `integrableOn_ray`;
* `Dat.vpi_deriv`: `|x|^n|D^nϖ(x)| ≤ C_n M₀^{1-δ}` for all `n`; `vpi_smul`, `vpi_nonneg`,
  `Dat.vpi_pos`, `Dat.vpi_upper`, `Dat.vpi_lower`, `Dat.contDiffAt_vpi`;
* `Dat.sym_f1`: all derivatives of `f₁` where `M_ρ ≤ M₀`; `Dat.f1_upper`, `Dat.f1_lower`,
  `Dat.contDiff_f1`, `Dat.f1_nonneg`, `Dat.f1_pos_iff`, `f1_eq_rho`, `jb_mul_f1`;
* `Dat.integrable_rho`, `Dat.integrable_f1`, `Dat.rayInt_f1`: integrals over rays;
* `Sym S w f`: families `f_h` with `⟨x⟩^n|D^n f_h(x)| ≤ C_{n,δ}M₀^{-δ}w(h,x)` for `(h,x) ∈ S`;
  closed under `mul`, `add`, `comp`, `inv`;
* `tauC_eq_one`, `tauC_eq_zero`, `contDiff_tauC`; `zetC_pos_iff`, `zetC_eq_one`, `zetC_eq_zero`,
  `contDiff_zetC`, `zetC_deriv` (`|x|^n|D^nζ| ≤ C_n`, uniformly in `ℓ`).
-/

set_option autoImplicit false
