/-
D69N formalization: the dilation law relating the three unit conventions (sanity target S6).
Everything in this file is proved; nothing here is used by `D69N/Statement.lean`.
-/
module

public import D69N.StatementTargets
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The dilation law relating the unit conventions (sanity target `S6`)

The papers use `−Δ + I_N` (AL, `κ = 1`, `g = 1`) and `−Δ/2 + α I_N` (AOZ, `κ = 1/2`, `g = α`); the
D69N argument is carried out in hartree units `−Δ/2 + I_N` (`κ = 1/2`, `g = 1`).  This file proves
that the three conventions are related by a dilation of the positions, as a theorem about the
definitions of `D69N/Statement.lean`: nothing is rescaled silently.

## The unitary dilation

For `μ > 0` and a state `Φ` of the form domain, `H1State.dilate μ hμ Φ` is the state

`(U_μ Φ)(s, x) = μ^{3N/2} Φ(s, μ x)`,  with weak gradient  `μ^{3N/2} · μ · (∂_{j,a} Φ)(s, μ x)`.

It is again an `H1State`: square integrability, antisymmetry and the Coulomb integrability are
preserved, and the weak derivative is obtained by changing variables in the definition of
`HasWeakPartial` (test functions are stable under dilation: `HasWeakPartial.dilate`).  Then

* `H1State.normSq_dilate` : `‖U_μ Φ‖² = ‖Φ‖²`;
* `H1State.kinetic_dilate` : `T(U_μ Φ) = μ² T(Φ)`;
* `H1State.potential_dilate` : `V_{Y,Z}(U_μ Φ) = μ · V_{μY,Z}(Φ)`, where `μY` is `mol.scale μ`
  (`coulomb_scale`: `I_N(μY,Z)(μx) = μ⁻¹ I_N(Y,Z)(x)`, including the constant nuclear repulsion);
* `energy_dilate` : `⟨U_μ Φ, (κ(−Δ) + g I_N(Y,Z)) U_μ Φ⟩ = κ μ² T(Φ) + g μ V_{μY,Z}(Φ)`.

## The dilation law

* `energySet_scale`, `groundEnergy_scale` : for every `μ > 0` and all real `κ`, `g`, the
  conventions `(κ, g)` with nuclei `Y` and `(κ μ², g μ)` with nuclei `μ Y` have the same energies.
* `energySet_homogeneous`, `groundEnergy_homogeneous` : multiplying `κ` and `g` by `c ≥ 0`
  multiplies the energies by `c`.
* `energySet_dilation`, `energySet_eq_smul_hartree`, `S6_holds` : with `μ = g/(2κ)`,
  `E^{κ,g}_N(Y,Z) = (g²/(2κ)) · E^{hartree}_N((g/(2κ)) Y, Z)` for all `κ, g > 0`.
* `E_AL_eq_hartree` : `E^{AL}_N(Y,Z) = (1/2) E^{hartree}_N(Y/2, Z)`;
  `E_AOZ_eq_hartree` : `E^{AOZ,α}_N(Y,Z) = α² E^{hartree}_N(αY, Z)`.

## Remarks on Lean's conventions

No hypothesis on the molecule (validity) or on `N` is needed, and no integrability has to be
checked: the change of variables `Measure.integral_comp_smul` holds for every function (both
sides are `0` for a non-integrable one), `a / ‖μ u − μ v‖ = μ⁻¹ (a / ‖u − v‖)` also holds when
`u = v` (both sides are `0`), and `Real.sInf_smul_of_nonneg` holds for every set of reals (also
when the infimum is the junk value `0` of an empty or unbounded set).  So `S6_holds` is true
with Lean's conventions exactly as stated.  The identity of sets `energySet_eq_smul_hartree`
also transports nonemptiness and boundedness below between the conventions
(`bddBelow_energySet_dilation`), so the junk values occur on both sides or on neither.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace D69N

/-! ## Change of variables `x ↦ μ x` on `(ℝ³)^N` -/

/-- The real dimension of `(ℝ³)^N` is `3N`. -/
theorem Dilation.finrank_pos (N : ℕ) : Module.finrank ℝ (Pos N) = 3 * N := by
  simp [Module.finrank_pi_fintype, mul_comm]

/-- Change of variables under the dilation `x ↦ μ x` of `(ℝ³)^N`, `μ > 0`:
`∫ f(μ x) dx = μ^{−3N} ∫ f(y) dy`.  No integrability is needed. -/
theorem Dilation.integral_comp_smul {N : ℕ} {μ : ℝ} (hμ : 0 < μ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Pos N → F) :
    ∫ x, f (μ • x) = (μ ^ (3 * N))⁻¹ • ∫ x, f x := by
  have h := Measure.integral_comp_smul (volume : Measure (Pos N)) f μ
  rwa [Dilation.finrank_pos, abs_of_pos (by positivity)] at h

/-- `∫ μ^{3N} F(μ x) dx = ∫ F(y) dy` for `μ > 0` and every real function `F` on `(ℝ³)^N`. -/
theorem Dilation.integral_pow_mul_comp_smul {N : ℕ} {μ : ℝ} (hμ : 0 < μ) (F : Pos N → ℝ) :
    ∫ x, μ ^ (3 * N) * F (μ • x) = ∫ x, F x := by
  rw [integral_const_mul, Dilation.integral_comp_smul hμ, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

/-- `(μ^{3N/2})² = μ^{3N}`, where `μ^{3N/2}` is written `(√μ)^{3N}`. -/
theorem Dilation.sq_sqrt_pow {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    (Real.sqrt μ ^ (3 * N)) ^ 2 = μ ^ (3 * N) := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hμ.le]

/-- The normalization factor `(√μ)^{3N}` of `H1State.dilate` is the real power `μ^{3N/2}`. -/
theorem Dilation.sqrt_pow_eq_rpow {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    Real.sqrt μ ^ (3 * N) = μ ^ ((3 * N : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ.le]
  congr 1
  push_cast
  ring

/-- Dilation by `μ ≠ 0` preserves `L^p((ℝ³)^N)`. -/
theorem Dilation.memLp_comp_smul {N : ℕ} {μ : ℝ} (hμ : μ ≠ 0) {p : ENNReal} {f : Pos N → ℂ}
    (hf : MemLp f p volume) : MemLp (fun x => f (μ • x)) p volume := by
  have h1 : MemLp f p (Measure.map (μ • ·) (volume : Measure (Pos N))) := by
    rw [Measure.map_addHaar_smul volume hμ]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h1.comp_of_map (measurable_const_smul μ).aemeasurable

/-- `|μ u − μ v| = μ |u − v|` for `μ > 0`, in the form used for the Coulomb terms:
`a / |μ u − μ v| = μ⁻¹ (a / |u − v|)`.  This also holds when `u = v`, where both sides are `0`
by Lean's `a / 0 = 0`. -/
theorem Dilation.div_norm_smul_sub {μ : ℝ} (hμ : 0 < μ) (a : ℝ) (u v : E3) :
    a / ‖μ • u - μ • v‖ = μ⁻¹ * (a / ‖u - v‖) := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hμ.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-! ## Test functions and weak derivatives under dilation -/

/-- Test functions are stable under dilation: if `φ` is a test function and `c ≠ 0`, then so is
`x ↦ φ(c x)`. -/
theorem IsTestFunction.dilate {N : ℕ} {φ : Pos N → ℂ} (hφ : IsTestFunction φ) {c : ℝ}
    (hc : c ≠ 0) : IsTestFunction (fun x => φ (c • x)) :=
  ⟨hφ.1.comp (contDiff_const_smul c), hφ.2.comp_smul hc⟩

/-- Chain rule for a dilation: `∂_{j,a} (φ(c ·)) (x) = c (∂_{j,a} φ)(c x)`.  No differentiability
is assumed: where `φ` is not differentiable both sides are `0` (Mathlib's `fderiv_comp_smul`). -/
theorem partialDeriv_dilate {N : ℕ} (φ : Pos N → ℂ) (c : ℝ) (j : Fin N) (a : Fin 3)
    (x : Pos N) :
    partialDeriv (fun x => φ (c • x)) j a x = (c : ℂ) * partialDeriv φ j a (c • x) := by
  simp only [partialDeriv]
  rw [fderiv_comp_smul]
  simp

/-- Weak derivatives under dilation: if `g = ∂f/∂x_{j,a}` weakly, then for `μ > 0` and every
constant `c`,  `∂/∂x_{j,a} (c f(μ ·)) = c μ g(μ ·)` weakly.  The proof changes variables
`y = μ x` in both integrals of the definition, applied to the test function `φ(μ⁻¹ ·)`. -/
theorem HasWeakPartial.dilate {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h : HasWeakPartial f g j a) {μ : ℝ} (hμ : 0 < μ) (c : ℂ) :
    HasWeakPartial (fun x => c * f (μ • x)) (fun x => c * (μ : ℂ) * g (μ • x)) j a := by
  intro φ hφ
  have key := h _ (hφ.dilate (inv_ne_zero hμ.ne'))
  simp only [partialDeriv_dilate] at key
  have hμμ : (μ : ℂ) * ((μ⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hμ.ne', Complex.ofReal_one]
  have e1 : ∫ x, c * f (μ • x) * partialDeriv φ j a x
      = (μ ^ (3 * N))⁻¹ • ∫ y, c * f y * partialDeriv φ j a (μ⁻¹ • y) := by
    have := Dilation.integral_comp_smul hμ
      (fun y : Pos N => c * f y * partialDeriv φ j a (μ⁻¹ • y))
    simpa only [inv_smul_smul₀ hμ.ne'] using this
  have e2 : ∫ x, c * (μ : ℂ) * g (μ • x) * φ x
      = (μ ^ (3 * N))⁻¹ • ∫ y, c * (μ : ℂ) * g y * φ (μ⁻¹ • y) := by
    have := Dilation.integral_comp_smul hμ
      (fun y : Pos N => c * (μ : ℂ) * g y * φ (μ⁻¹ • y))
    simpa only [inv_smul_smul₀ hμ.ne'] using this
  have e3 : ∫ y, c * f y * partialDeriv φ j a (μ⁻¹ • y)
      = c * (μ : ℂ) * ∫ y, f y * (((μ⁻¹ : ℝ) : ℂ) * partialDeriv φ j a (μ⁻¹ • y)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    linear_combination (-(c * f y * partialDeriv φ j a (μ⁻¹ • y))) * hμμ
  have e4 : ∫ y, c * (μ : ℂ) * g y * φ (μ⁻¹ • y)
      = c * (μ : ℂ) * ∫ y, g y * φ (μ⁻¹ • y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [e1, e2, e3, e4, key, mul_neg, smul_neg]

/-! ## The Coulomb potential under dilation -/

/-- The nuclear repulsion of the scaled system of nuclei:
`Σ_{l<m} z_l z_m / |μ y_l − μ y_m| = μ⁻¹ Σ_{l<m} z_l z_m / |y_l − y_m|` for `μ > 0`. -/
theorem nuclearRepulsion_scale {μ : ℝ} (hμ : 0 < μ) (mol : Molecule) :
    nuclearRepulsion (mol.scale μ) = μ⁻¹ * nuclearRepulsion mol := by
  change ∑ l : Fin mol.M, ∑ m : Fin mol.M with l < m,
      ((mol.charge l : ℝ) * (mol.charge m : ℝ)) / ‖μ • mol.pos l - μ • mol.pos m‖
    = μ⁻¹ * ∑ l : Fin mol.M, ∑ m : Fin mol.M with l < m,
      ((mol.charge l : ℝ) * (mol.charge m : ℝ)) / ‖mol.pos l - mol.pos m‖
  simp only [Dilation.div_norm_smul_sub hμ, Finset.mul_sum]

/-- The Coulomb potential is homogeneous of degree `−1` under a simultaneous dilation of the
electrons and of the nuclei: `I_N(μY, Z)(μ x) = μ⁻¹ I_N(Y, Z)(x)` for `μ > 0`.  This holds at
every `x`, including the configurations where a denominator vanishes, and for every system of
nuclei. -/
theorem coulomb_scale {μ : ℝ} (hμ : 0 < μ) (mol : Molecule) (N : ℕ) (x : Pos N) :
    coulomb (mol.scale μ) N (μ • x) = μ⁻¹ * coulomb mol N x := by
  change -(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖μ • x j - μ • mol.pos m‖)
      + (∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖μ • x j - μ • x k‖)
      + nuclearRepulsion (mol.scale μ)
    = μ⁻¹ * (-(∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - mol.pos m‖)
      + (∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖x j - x k‖)
      + nuclearRepulsion mol)
  simp only [Dilation.div_norm_smul_sub hμ, nuclearRepulsion_scale hμ, mul_add, mul_neg,
    Finset.mul_sum]

/-! ## The dilated state -/

/-- The dilated state `(U_μ Φ)(s, x) = μ^{3N/2} Φ(s, μ x)`.

Here `μ^{3N/2}` is written `(√μ)^{3N}` (`Dilation.sqrt_pow_eq_rpow`: it is the real power
`μ^{3N/2}`; `Dilation.sq_sqrt_pow`: its square is `μ^{3N}`), and the weak gradient of the dilated
state is `μ^{3N/2} · μ · (∂_{j,a} Φ)(s, μ x)`.  The field `coulomb_integrable` at the centre `y`
follows from that of `Φ` at the centre `μ y`. -/
noncomputable def H1State.dilate {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (Φ : H1State N) : H1State N where
  ψ := fun s x => ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * Φ.ψ s (μ • x)
  grad := fun j a s x => ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * (μ : ℂ) * Φ.grad j a s (μ • x)
  ψ_memLp := fun s => (Dilation.memLp_comp_smul hμ.ne' (Φ.ψ_memLp s)).const_mul _
  grad_memLp := fun j a s => (Dilation.memLp_comp_smul hμ.ne' (Φ.grad_memLp j a s)).const_mul _
  weak := fun j a s => (Φ.weak j a s).dilate hμ _
  antisymm := fun π s x => by
    have h := Φ.antisymm π s (μ • x)
    change _ * Φ.ψ (s ∘ π) ((μ • x) ∘ π) = _
    rw [h]
    ring
  coulomb_integrable := fun s => by
    have hsq : ∀ x : Pos N, ‖((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * Φ.ψ s (μ • x)‖ ^ 2
        = μ ^ (3 * N) * ‖Φ.ψ s (μ • x)‖ ^ 2 := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Dilation.sq_sqrt_pow hμ]
    refine ⟨fun j y => ?_, fun j k hjk => ?_⟩
    · have h := (((Φ.coulomb_integrable s).1 j (μ • y)).comp_smul hμ.ne').const_mul
        (μ ^ (3 * N) * μ)
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [hsq, Pi.smul_apply, Dilation.div_norm_smul_sub hμ]
      rw [mul_div_assoc]
      linear_combination
        (μ ^ (3 * N) * (‖Φ.ψ s (μ • x)‖ ^ 2 / ‖x j - y‖)) * mul_inv_cancel₀ hμ.ne'
    · have h := (((Φ.coulomb_integrable s).2 j k hjk).comp_smul hμ.ne').const_mul
        (μ ^ (3 * N) * μ)
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [hsq, Pi.smul_apply, Dilation.div_norm_smul_sub hμ]
      rw [mul_div_assoc]
      linear_combination
        (μ ^ (3 * N) * (‖Φ.ψ s (μ • x)‖ ^ 2 / ‖x j - x k‖)) * mul_inv_cancel₀ hμ.ne'

/-- The wavefunction of the dilated state: `(U_μ Φ)(s, x) = μ^{3N/2} Φ(s, μ x)`. -/
theorem H1State.dilate_ψ {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (Φ : H1State N) (s : Spin N)
    (x : Pos N) :
    (Φ.dilate μ hμ).ψ s x = ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * Φ.ψ s (μ • x) :=
  rfl

/-- The weak gradient of the dilated state:
`(∂_{j,a} U_μ Φ)(s, x) = μ^{3N/2} · μ · (∂_{j,a} Φ)(s, μ x)`. -/
theorem H1State.dilate_grad {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (Φ : H1State N) (j : Fin N)
    (a : Fin 3) (s : Spin N) (x : Pos N) :
    (Φ.dilate μ hμ).grad j a s x
      = ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * (μ : ℂ) * Φ.grad j a s (μ • x) :=
  rfl

/-- The density of the dilated state: `|U_μ Φ|²(s, x) = μ^{3N} |Φ|²(s, μ x)`. -/
theorem H1State.norm_sq_dilate_ψ {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (Φ : H1State N) (s : Spin N)
    (x : Pos N) :
    ‖(Φ.dilate μ hμ).ψ s x‖ ^ 2 = μ ^ (3 * N) * ‖Φ.ψ s (μ • x)‖ ^ 2 := by
  rw [H1State.dilate_ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Dilation.sq_sqrt_pow hμ]

/-- `|∂_{j,a} U_μ Φ|²(s, x) = μ² · μ^{3N} |∂_{j,a} Φ|²(s, μ x)`. -/
theorem H1State.norm_sq_dilate_grad {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (Φ : H1State N) (j : Fin N)
    (a : Fin 3) (s : Spin N) (x : Pos N) :
    ‖(Φ.dilate μ hμ).grad j a s x‖ ^ 2
      = μ ^ 2 * (μ ^ (3 * N) * ‖Φ.grad j a s (μ • x)‖ ^ 2) := by
  rw [H1State.dilate_grad, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    Dilation.sq_sqrt_pow hμ]
  ring

/-- Dilation is unitary: `‖U_μ Φ‖² = ‖Φ‖²`. -/
theorem H1State.normSq_dilate {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (Φ : H1State N) :
    (Φ.dilate μ hμ).normSq = Φ.normSq := by
  simp only [H1State.normSq, H1State.norm_sq_dilate_ψ]
  exact Finset.sum_congr rfl fun s _ =>
    Dilation.integral_pow_mul_comp_smul hμ fun y => ‖Φ.ψ s y‖ ^ 2

/-- The kinetic energy is homogeneous of degree `2` under dilation: `T(U_μ Φ) = μ² T(Φ)`. -/
theorem H1State.kinetic_dilate {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (Φ : H1State N) :
    (Φ.dilate μ hμ).kinetic = μ ^ 2 * Φ.kinetic := by
  simp only [H1State.kinetic, H1State.norm_sq_dilate_grad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul,
    Dilation.integral_pow_mul_comp_smul hμ fun y => ‖Φ.grad j a s y‖ ^ 2]

/-- The potential energy under dilation: `⟨U_μ Φ, I_N(Y,Z) U_μ Φ⟩ = μ · ⟨Φ, I_N(μY,Z) Φ⟩`, where
`μY` (`mol.scale μ`) is the system of nuclei with all positions multiplied by `μ`. -/
theorem H1State.potential_dilate {N : ℕ} (μ : ℝ) (hμ : 0 < μ) (mol : Molecule)
    (Φ : H1State N) :
    (Φ.dilate μ hμ).potential mol = μ * Φ.potential (mol.scale μ) := by
  simp only [H1State.potential, H1State.norm_sq_dilate_ψ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Dilation.integral_pow_mul_comp_smul hμ
    fun y => coulomb (mol.scale μ) N y * ‖Φ.ψ s y‖ ^ 2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [coulomb_scale hμ]
  linear_combination
    (-(coulomb mol N x * (μ ^ (3 * N) * ‖Φ.ψ s (μ • x)‖ ^ 2))) * mul_inv_cancel₀ hμ.ne'

/-- The energy of the dilated state, for all real `κ`, `g` and `μ > 0`:
`⟨U_μ Φ, (κ·Σ_j(−Δ_j) + g·I_N(Y,Z)) U_μ Φ⟩ = κ μ² T(Φ) + g μ ⟨Φ, I_N(μY,Z) Φ⟩`. -/
theorem energy_dilate {N : ℕ} (κ g μ : ℝ) (hμ : 0 < μ) (mol : Molecule) (Φ : H1State N) :
    energy κ g mol (Φ.dilate μ hμ)
      = κ * μ ^ 2 * Φ.kinetic + g * μ * Φ.potential (mol.scale μ) := by
  rw [energy, H1State.kinetic_dilate, H1State.potential_dilate]
  ring

/-! ## Scaling of the energy sets and of the ground state energy -/

/-- For every `μ > 0`, the Hamiltonian `κ·Σ_j(−Δ_j) + g·I_N(Y,Z)` and the Hamiltonian
`κμ²·Σ_j(−Δ_j) + gμ·I_N(μY,Z)` have the same set of energies of normalized states (they are
unitarily equivalent by `U_μ`).  Here `κ` and `g` are arbitrary real numbers. -/
theorem energySet_scale (κ g : ℝ) {μ : ℝ} (hμ : 0 < μ) (N : ℕ) (mol : Molecule) :
    energySet κ g N mol = energySet (κ * μ ^ 2) (g * μ) N (mol.scale μ) := by
  ext e
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    refine ⟨Φ.dilate μ⁻¹ (inv_pos.2 hμ), by rw [H1State.normSq_dilate, hΦ], ?_⟩
    rw [energy_dilate, Molecule.scale_scale, inv_mul_cancel₀ hμ.ne', Molecule.scale_one, energy]
    field_simp
  · rintro ⟨Φ, hΦ, rfl⟩
    exact ⟨Φ.dilate μ hμ, by rw [H1State.normSq_dilate, hΦ], energy_dilate κ g μ hμ mol Φ⟩

/-- `E^{κ,g}_N(Y,Z) = E^{κμ²,gμ}_N(μY,Z)` for every `μ > 0` and all real `κ`, `g`. -/
theorem groundEnergy_scale (κ g : ℝ) {μ : ℝ} (hμ : 0 < μ) (N : ℕ) (mol : Molecule) :
    groundEnergy κ g N mol = groundEnergy (κ * μ ^ 2) (g * μ) N (mol.scale μ) := by
  rw [groundEnergy, groundEnergy, energySet_scale κ g hμ]

/-- The energy form is homogeneous of degree one in the pair `(κ, g)`:
`⟨Φ, (cκ·Σ_j(−Δ_j) + cg·I_N) Φ⟩ = c ⟨Φ, (κ·Σ_j(−Δ_j) + g·I_N) Φ⟩` for every real `c`. -/
theorem energy_homogeneous {N : ℕ} (c κ g : ℝ) (mol : Molecule) (Φ : H1State N) :
    energy (c * κ) (c * g) mol Φ = c * energy κ g mol Φ := by
  simp only [energy]
  ring

/-- Multiplying `κ` and `g` by `c` multiplies every energy by `c`:
`energySet (cκ) (cg) N mol = c • energySet κ g N mol`, for every real `c`. -/
theorem energySet_homogeneous (c κ g : ℝ) (N : ℕ) (mol : Molecule) :
    energySet (c * κ) (c * g) N mol = c • energySet κ g N mol := by
  ext e
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    exact ⟨_, ⟨Φ, hΦ, rfl⟩, (energy_homogeneous c κ g mol Φ).symm⟩
  · rintro ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
    exact ⟨Φ, hΦ, energy_homogeneous c κ g mol Φ⟩

/-- `E^{cκ,cg}_N(Y,Z) = c · E^{κ,g}_N(Y,Z)` for `c ≥ 0` (also with Lean's conventions for `sInf`
of an empty or unbounded set). -/
theorem groundEnergy_homogeneous {c : ℝ} (hc : 0 ≤ c) (κ g : ℝ) (N : ℕ) (mol : Molecule) :
    groundEnergy (c * κ) (c * g) N mol = c * groundEnergy κ g N mol := by
  rw [groundEnergy, energySet_homogeneous, Real.sInf_smul_of_nonneg hc, smul_eq_mul,
    groundEnergy]

/-! ## The dilation law -/

/-- The energies in the convention `(κ, g)`, `κ, g > 0`, are `g²/(2κ)` times the energies in
hartree units for the nuclei dilated by `g/(2κ)`, as an identity of sets:
`energySet κ g N mol = (g²/(2κ)) • energySet (1/2) 1 N (mol.scale (g/(2κ)))`. -/
theorem energySet_eq_smul_hartree (κ g : ℝ) (hκ : 0 < κ) (hg : 0 < g) (N : ℕ)
    (mol : Molecule) :
    energySet κ g N mol
      = (g ^ 2 / (2 * κ)) • energySet (1 / 2) 1 N (mol.scale (g / (2 * κ))) := by
  have hμ : 0 < g / (2 * κ) := by positivity
  have h1 : κ * (g / (2 * κ)) ^ 2 = g ^ 2 / (2 * κ) * (1 / 2) := by
    field_simp
  have h2 : g * (g / (2 * κ)) = g ^ 2 / (2 * κ) * 1 := by
    ring
  rw [energySet_scale κ g hμ, h1, h2, energySet_homogeneous]

/-- `energySet κ g N mol = (g²/(2κ)) • energySet (1/2) 1 N (mol.scale (g/(2κ)))`, elementwise. -/
theorem energySet_dilation (κ g : ℝ) (hκ : 0 < κ) (hg : 0 < g) (N : ℕ) (mol : Molecule)
    (e : ℝ) :
    e ∈ energySet κ g N mol ↔
      ∃ e' ∈ energySet (1 / 2) 1 N (mol.scale (g / (2 * κ))), e = g ^ 2 / (2 * κ) * e' := by
  rw [energySet_eq_smul_hartree κ g hκ hg, Set.mem_smul_set]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact ⟨e', he', rfl⟩
  · rintro ⟨e', he', rfl⟩
    exact ⟨e', he', rfl⟩

/-- The energies in the convention `(κ, g)` are bounded below if and only if the energies in
hartree units for the dilated nuclei are. -/
theorem bddBelow_energySet_dilation (κ g : ℝ) (hκ : 0 < κ) (hg : 0 < g) (N : ℕ)
    (mol : Molecule) :
    BddBelow (energySet κ g N mol) ↔
      BddBelow (energySet (1 / 2) 1 N (mol.scale (g / (2 * κ)))) := by
  rw [energySet_eq_smul_hartree κ g hκ hg]
  exact bddBelow_smul_iff_of_pos (by positivity)

/-- **The dilation law (S6).**  For all `κ, g > 0`, every electron number `N` and every system
of nuclei `(Y, Z)`,

`E^{κ,g}_N(Y, Z) = (g²/(2κ)) · E^{hartree}_N((g/(2κ)) Y, Z)`,

where `E^{κ,g}_N` is the ground state energy of `κ·Σ_j(−Δ_j) + g·I_N` and hartree units are
`κ = 1/2`, `g = 1`.  No assumption on the nuclei is needed, and the identity holds with Lean's
conventions for `sInf` (if one side is the junk value of an empty or unbounded set, so is the
other). -/
theorem S6_holds : S6 := by
  intro κ g hκ hg N mol
  rw [groundEnergy, energySet_eq_smul_hartree κ g hκ hg,
    Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul, groundEnergy]

/-- AL units versus hartree units: `E^{AL}_N(Y, Z) = (1/2) · E^{hartree}_N(Y/2, Z)`. -/
theorem E_AL_eq_hartree (N : ℕ) (mol : Molecule) :
    E_AL N mol = 1 / 2 * E_hartree N (mol.scale (1 / 2)) := by
  have h1 : (1 : ℝ) ^ 2 / (2 * 1) = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) / (2 * 1) = 1 / 2 := by norm_num
  rw [E_AL, E_hartree, S6_holds 1 1 one_pos one_pos N mol, h1, h2]

/-- AOZ units versus hartree units, for a coupling constant `α > 0`:
`E^{AOZ,α}_N(Y, Z) = α² · E^{hartree}_N(αY, Z)`. -/
theorem E_AOZ_eq_hartree {α : ℝ} (hα : 0 < α) (N : ℕ) (mol : Molecule) :
    E_AOZ α N mol = α ^ 2 * E_hartree N (mol.scale α) := by
  have h : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [E_AOZ, E_hartree, S6_holds (1 / 2) α (by norm_num) hα N mol, h, div_one, div_one]

end D69N
