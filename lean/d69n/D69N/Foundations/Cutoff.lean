/-
D69N formalization, foundations: the product rule for weak derivatives and symmetric cutoffs.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.StatementSanity0
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Product rule for weak derivatives and permutation-invariant cutoffs

Tools for the hand-rolled `H¹` of `D69N/Statement.lean` (`HasWeakPartial`, `H1State`).

1. **Algebra of weak derivatives.**  `HasWeakPartial` is stable under addition
   (`HasWeakPartial.add`), multiplication by a constant (`HasWeakPartial.const_mul`),
   multiplication by a smooth function, with the Leibniz rule (`HasWeakPartial.smooth_mul`), and
   relabelling of the electrons (`HasWeakPartial.comp_perm`).
2. **The cutoff.**  `cutoff N R x = ∏_j θ(x_j / R)` for a fixed smooth radial profile
   `θ : ℝ³ → [0,1]` (`cutoffProfile`) with `θ = 1` on `|y| ≤ 1` and `θ = 0` on `|y| ≥ 2`.  It is
   smooth, compactly supported, invariant under permutations of the electrons, equal to `1`
   where all `|x_j| ≤ R`, and its gradient is `O(1/R)` uniformly in `N`
   (`exists_cutoff_deriv_bound`).
3. **Two limits in `L²`.**  For `f ∈ L²((ℝ³)^N)`, `cutoff N (n+1) · f → f` and
   `∂(cutoff N (n+1)) · f → 0` in `L²` as `n → ∞` (`tendsto_eLpNorm_cutoff_mul_sub`,
   `tendsto_eLpNorm_cutoff_deriv_mul`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-! ## Preliminaries on `partialDeriv` and integrability -/

/-- A locally integrable function times a continuous compactly supported function is
integrable. -/
private theorem integrable_mul_of_locallyIntegrable {N : ℕ} {f ψ : Pos N → ℂ}
    (hf : LocallyIntegrable f volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => f x * ψ x) := by
  have := hf.integrable_smul_left_of_hasCompactSupport hψ hψc
  simpa only [smul_eq_mul, mul_comm] using this

/-- The partial derivatives of a smooth function are continuous. -/
private theorem continuous_partialDeriv {N : ℕ} {φ : Pos N → ℂ} (hφ : ContDiff ℝ ∞ φ) (j : Fin N)
    (a : Fin 3) : Continuous (partialDeriv φ j a) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The partial derivatives of a compactly supported function are compactly supported. -/
private theorem hasCompactSupport_partialDeriv {N : ℕ} {φ : Pos N → ℂ} (hφ : HasCompactSupport φ)
    (j : Fin N) (a : Fin 3) : HasCompactSupport (partialDeriv φ j a) :=
  hφ.fderiv_apply ℝ _

/-- Leibniz rule for the classical partial derivative:
`∂(χ φ)/∂x_{j,a} = χ · ∂φ/∂x_{j,a} + ∂χ/∂x_{j,a} · φ`. -/
theorem partialDeriv_mul {N : ℕ} {χ φ : Pos N → ℂ} {x : Pos N} (hχ : DifferentiableAt ℝ χ x)
    (hφ : DifferentiableAt ℝ φ x) (j : Fin N) (a : Fin 3) :
    partialDeriv (fun x => χ x * φ x) j a x
      = χ x * partialDeriv φ j a x + partialDeriv χ j a x * φ x := by
  simp only [partialDeriv]
  rw [fderiv_fun_mul hχ hφ]
  simp [mul_comm]

/-! ## Algebra of weak partial derivatives -/

/-- Product rule: a weak partial derivative times a smooth multiplier.  If `g = ∂f/∂x_{j,a}`
weakly, with `f`, `g` locally integrable, and `χ` is smooth, then
`∂(χ f)/∂x_{j,a} = χ g + (∂χ/∂x_{j,a}) f` weakly. -/
theorem HasWeakPartial.smooth_mul {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (χ : Pos N → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : HasWeakPartial f g j a) :
    HasWeakPartial (fun x => χ x * f x)
      (fun x => χ x * g x + partialDeriv χ j a x * f x) j a := by
  intro φ hφ
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hχφ : IsTestFunction (fun x => χ x * φ x) := ⟨hχ.mul hφ.1, hφ.2.mul_left⟩
  have key := h _ hχφ
  simp only [partialDeriv_mul (hχd _) (hφd _)] at key
  have i1 : Integrable (fun x => f x * (χ x * partialDeriv φ j a x)) :=
    integrable_mul_of_locallyIntegrable hf (hχ.continuous.mul (continuous_partialDeriv hφ.1 j a))
      (hasCompactSupport_partialDeriv hφ.2 j a).mul_left
  have i2 : Integrable (fun x => f x * (partialDeriv χ j a x * φ x)) :=
    integrable_mul_of_locallyIntegrable hf ((continuous_partialDeriv hχ j a).mul hφ.1.continuous)
      hφ.2.mul_left
  have i3 : Integrable (fun x => g x * (χ x * φ x)) :=
    integrable_mul_of_locallyIntegrable hg (hχ.continuous.mul hφ.1.continuous) hφ.2.mul_left
  have e1 : ∫ x, χ x * f x * partialDeriv φ j a x
      = ∫ x, f x * (χ x * partialDeriv φ j a x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have e2 : ∫ x, (χ x * g x + partialDeriv χ j a x * f x) * φ x
      = (∫ x, g x * (χ x * φ x)) + ∫ x, f x * (partialDeriv χ j a x * φ x) := by
    rw [← integral_add i3 i2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have e3 : ∫ x, f x * (χ x * partialDeriv φ j a x + partialDeriv χ j a x * φ x)
      = (∫ x, f x * (χ x * partialDeriv φ j a x))
        + ∫ x, f x * (partialDeriv χ j a x * φ x) := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [e3] at key
  rw [e1, e2]
  linear_combination key

/-- Weak partial derivatives are additive: if `g₁ = ∂f₁/∂x_{j,a}` and `g₂ = ∂f₂/∂x_{j,a}`
weakly (all four functions locally integrable), then `g₁ + g₂ = ∂(f₁ + f₂)/∂x_{j,a}` weakly. -/
theorem HasWeakPartial.add {N : ℕ} {f₁ g₁ f₂ g₂ : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (hf₁ : LocallyIntegrable f₁ volume) (hg₁ : LocallyIntegrable g₁ volume)
    (hf₂ : LocallyIntegrable f₂ volume) (hg₂ : LocallyIntegrable g₂ volume)
    (h₁ : HasWeakPartial f₁ g₁ j a) (h₂ : HasWeakPartial f₂ g₂ j a) :
    HasWeakPartial (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) j a := by
  intro φ hφ
  have hd := continuous_partialDeriv hφ.1 j a
  have hdc := hasCompactSupport_partialDeriv hφ.2 j a
  have i1 := integrable_mul_of_locallyIntegrable hf₁ hd hdc
  have i2 := integrable_mul_of_locallyIntegrable hf₂ hd hdc
  have i3 := integrable_mul_of_locallyIntegrable hg₁ hφ.1.continuous hφ.2
  have i4 := integrable_mul_of_locallyIntegrable hg₂ hφ.1.continuous hφ.2
  simp only [add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, h₁ φ hφ, h₂ φ hφ]
  ring

/-- Weak partial derivatives commute with multiplication by a constant: if
`g = ∂f/∂x_{j,a}` weakly then `c g = ∂(c f)/∂x_{j,a}` weakly. -/
theorem HasWeakPartial.const_mul {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3} (c : ℂ)
    (h : HasWeakPartial f g j a) : HasWeakPartial (fun x => c * f x) (fun x => c * g x) j a := by
  intro φ hφ
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h φ hφ]
  ring

/-! ## Relabelling the electrons -/

/-- Relabelling the electrons, `x ↦ x ∘ σ` (that is `(x ∘ σ)_k = x_{σ k}`), as a continuous
linear map of `(ℝ³)^N`. -/
def permCLM {N : ℕ} (σ : Equiv.Perm (Fin N)) : Pos N →L[ℝ] Pos N :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ k)

/-- `permCLM σ` is the map `x ↦ x ∘ σ`. -/
theorem permCLM_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Pos N) : permCLM σ x = x ∘ σ :=
  rfl

/-- Relabelling the electrons, `x ↦ x ∘ σ`, as a homeomorphism of `(ℝ³)^N`. -/
def permHomeomorph {N : ℕ} (σ : Equiv.Perm (Fin N)) : Pos N ≃ₜ Pos N where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext k : 1; simp
  right_inv x := by ext k : 1; simp
  continuous_toFun := (permCLM σ).continuous
  continuous_invFun := (permCLM σ.symm).continuous

/-- Relabelling the electrons preserves the Lebesgue measure of `(ℝ³)^N`. -/
theorem measurePreserving_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun x : Pos N => x ∘ σ) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) σ).symm

/-- Relabelling the electrons does not change integrals: `∫ F(x ∘ σ) dx = ∫ F(x) dx`. -/
theorem integral_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (F : Pos N → ℂ) :
    ∫ x, F (x ∘ σ) = ∫ x, F x :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) σ).symm.integral_comp' F

/-- Test functions are stable under relabelling the electrons. -/
theorem IsTestFunction.comp_perm {N : ℕ} {φ : Pos N → ℂ} (hφ : IsTestFunction φ)
    (σ : Equiv.Perm (Fin N)) : IsTestFunction (fun x => φ (x ∘ σ)) :=
  ⟨hφ.1.comp (permCLM σ).contDiff, hφ.2.comp_homeomorph (permHomeomorph σ)⟩

/-- Chain rule for `partialDeriv` under relabelling the electrons: the derivative of
`x ↦ ψ (x ∘ σ)` with respect to the coordinates of electron `σ j` is the derivative of `ψ` with
respect to the coordinates of electron `j`, evaluated at `x ∘ σ`.  (Example: if `ψ y = F (y j)`
depends on electron `j` only, then `ψ (x ∘ σ) = F (x (σ j))` depends on electron `σ j` only.) -/
theorem partialDeriv_comp_perm {N : ℕ} {ψ : Pos N → ℂ} (σ : Equiv.Perm (Fin N)) (x : Pos N)
    (hψ : DifferentiableAt ℝ ψ (x ∘ σ)) (j : Fin N) (a : Fin 3) :
    partialDeriv (fun x => ψ (x ∘ σ)) (σ j) a x = partialDeriv ψ j a (x ∘ σ) := by
  have h : HasFDerivAt (fun x => ψ (x ∘ σ)) ((fderiv ℝ ψ (x ∘ σ)).comp (permCLM σ)) x :=
    HasFDerivAt.comp x (g := ψ) (f := fun x : Pos N => x ∘ σ) hψ.hasFDerivAt
      (permCLM σ).hasFDerivAt
  have e : (permCLM σ) (Pi.single (σ j) (EuclideanSpace.single a (1 : ℝ)))
      = Pi.single j (EuclideanSpace.single a (1 : ℝ)) := by
    ext k : 1
    by_cases hk : k = j
    · subst hk; simp [permCLM_apply]
    · simp [permCLM_apply, hk]
  simp only [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, e]

/-- Weak partial derivatives are compatible with permuting the electrons: if
`g = ∂f/∂x_{j,a}` weakly, then `x ↦ g (x ∘ σ)` is the weak derivative of `x ↦ f (x ∘ σ)` with
respect to the coordinate `a` of electron `σ j`. -/
theorem HasWeakPartial.comp_perm {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (σ : Equiv.Perm (Fin N)) (h : HasWeakPartial f g j a) :
    HasWeakPartial (fun x => f (x ∘ σ)) (fun x => g (x ∘ σ)) (σ j) a := by
  intro φ hφ
  have hψ : IsTestFunction (fun y => φ (y ∘ σ.symm)) := hφ.comp_perm σ.symm
  have hφψ : ∀ x : Pos N, (x ∘ σ) ∘ σ.symm = x := fun x => by ext k : 1; simp
  have hd : ∀ x, partialDeriv φ (σ j) a x
      = partialDeriv (fun y => φ (y ∘ σ.symm)) j a (x ∘ σ) := fun x => by
    rw [← partialDeriv_comp_perm σ x (hψ.1.differentiable (by simp) _) j a]
    simp only [hφψ]
  calc ∫ x, f (x ∘ σ) * partialDeriv φ (σ j) a x
      = ∫ x, f (x ∘ σ) * partialDeriv (fun y => φ (y ∘ σ.symm)) j a (x ∘ σ) := by
        simp only [hd]
    _ = ∫ y, f y * partialDeriv (fun y => φ (y ∘ σ.symm)) j a y :=
        integral_comp_perm σ fun y => f y * partialDeriv (fun y => φ (y ∘ σ.symm)) j a y
    _ = -∫ y, g y * φ (y ∘ σ.symm) := h _ hψ
    _ = -∫ x, g (x ∘ σ) * φ ((x ∘ σ) ∘ σ.symm) := by
        rw [integral_comp_perm σ fun y => g y * φ (y ∘ σ.symm)]
    _ = -∫ x, g (x ∘ σ) * φ x := by simp only [hφψ]

/-- `HasWeakPartial.comp_perm` with the index of the differentiated electron prescribed: if
`g = ∂f/∂x_{σ⁻¹ j,a}` weakly, then `x ↦ g (x ∘ σ)` is the weak derivative of `x ↦ f (x ∘ σ)`
with respect to the coordinate `a` of electron `j`. -/
theorem HasWeakPartial.comp_perm_symm {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (σ : Equiv.Perm (Fin N)) (h : HasWeakPartial f g (σ.symm j) a) :
    HasWeakPartial (fun x => f (x ∘ σ)) (fun x => g (x ∘ σ)) j a := by
  have h' := h.comp_perm σ
  rwa [Equiv.apply_symm_apply] at h'

/-! ## The cutoff -/

/-- The one-electron profile of the cutoff, `θ(y) = s((4 − |y|²)/3)` with `s` the smooth step
`Real.smoothTransition` (`s = 0` on `(−∞,0]`, `s = 1` on `[1,∞)`): a smooth function on `ℝ³` with
values in `[0,1]`, equal to `1` where `|y| ≤ 1` and to `0` where `|y| ≥ 2`. -/
noncomputable def cutoffProfile (y : E3) : ℝ := Real.smoothTransition ((4 - ‖y‖ ^ 2) / 3)

/-- The profile is smooth. -/
theorem cutoffProfile_contDiff : ContDiff ℝ ∞ cutoffProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

/-- The profile is nonnegative. -/
theorem cutoffProfile_nonneg (y : E3) : 0 ≤ cutoffProfile y := Real.smoothTransition.nonneg _

/-- The profile is at most `1`. -/
theorem cutoffProfile_le_one (y : E3) : cutoffProfile y ≤ 1 := Real.smoothTransition.le_one _

/-- The profile equals `1` on the closed unit ball. -/
theorem cutoffProfile_eq_one {y : E3} (h : ‖y‖ ≤ 1) : cutoffProfile y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  linarith

/-- The profile vanishes outside the open ball of radius `2`. -/
theorem cutoffProfile_eq_zero {y : E3} (h : 2 ≤ ‖y‖) : cutoffProfile y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 4 ≤ ‖y‖ ^ 2 := by nlinarith
  linarith

/-- The profile has compact support. -/
theorem cutoffProfile_hasCompactSupport : HasCompactSupport cutoffProfile :=
  HasCompactSupport.intro (isCompact_closedBall 0 2) fun y hy => by
    apply cutoffProfile_eq_zero
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact hy.le

/-- The gradient of the profile is bounded. -/
theorem exists_fderiv_cutoffProfile_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E3, ‖fderiv ℝ cutoffProfile y‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (cutoffProfile_contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (cutoffProfile_hasCompactSupport.fderiv ℝ)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- A smooth cutoff on `(ℝ³)^N`: `1` where all `‖x j‖ ≤ R`, `0` unless all `‖x j‖ ≤ 2R`.

It is the product `∏_j θ(x_j / R)` of the one-electron profile `θ = cutoffProfile`, hence
invariant under permutations of the electrons.  (For `R = 0`, Lean's `0⁻¹ = 0` makes it the
constant `θ(0)^N = 1`; the theorems below about its support assume `0 < R`.) -/
noncomputable def cutoff (N : ℕ) (R : ℝ) : Pos N → ℝ :=
  fun x => ∏ j, cutoffProfile (R⁻¹ • x j)

/-- The cutoff in closed form: `cutoff N R x = ∏_j s((4 − |x_j|²/R²)/3)` with `s` the smooth
step `Real.smoothTransition`. -/
theorem cutoff_eq_prod_smoothTransition (N : ℕ) (R : ℝ) (x : Pos N) :
    cutoff N R x = ∏ j, Real.smoothTransition ((4 - ‖x j‖ ^ 2 / R ^ 2) / 3) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : ‖R⁻¹ • x j‖ ^ 2 = ‖x j‖ ^ 2 / R ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, div_eq_inv_mul]
  rw [cutoffProfile, e]

/-- The cutoff is smooth, for every `R`. -/
theorem cutoff_contDiff' (N : ℕ) (R : ℝ) : ContDiff ℝ ∞ (cutoff N R) :=
  contDiff_prod fun j _ =>
    cutoffProfile_contDiff.comp ((contDiff_apply ℝ (fun _ : Fin N => E3) j).const_smul R⁻¹)

/-- The cutoff is smooth.  (The hypothesis `0 < R` is not needed: `cutoff_contDiff'`.) -/
theorem cutoff_contDiff (N : ℕ) {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (cutoff N R) :=
  have _ := hR
  cutoff_contDiff' N R

/-- The cutoff takes values in `[0,1]`, for every `R`. -/
theorem cutoff_mem_Icc' (N : ℕ) (R : ℝ) (x : Pos N) : cutoff N R x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => cutoffProfile_nonneg _,
    Finset.prod_le_one₀ (fun _ _ => cutoffProfile_nonneg _) fun _ _ => cutoffProfile_le_one _⟩

/-- The cutoff takes values in `[0,1]`.  (The hypothesis `0 < R` is not needed:
`cutoff_mem_Icc'`.) -/
theorem cutoff_mem_Icc (N : ℕ) {R : ℝ} (hR : 0 < R) (x : Pos N) : cutoff N R x ∈ Set.Icc (0:ℝ) 1 :=
  have _ := hR
  cutoff_mem_Icc' N R x

/-- The cutoff equals `1` where every electron is within distance `R` of the origin. -/
theorem cutoff_eq_one (N : ℕ) {R : ℝ} (hR : 0 < R) (x : Pos N) (h : ∀ j, ‖x j‖ ≤ R) :
    cutoff N R x = 1 := by
  refine Finset.prod_eq_one fun j _ => cutoffProfile_eq_one ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_one]
  exact h j

/-- The cutoff vanishes as soon as one electron is farther than `2R` from the origin. -/
theorem cutoff_eq_zero (N : ℕ) {R : ℝ} (hR : 0 < R) (x : Pos N) (j : Fin N)
    (h : 2 * R < ‖x j‖) : cutoff N R x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) (cutoffProfile_eq_zero ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, le_inv_mul_iff₀ hR, mul_comm]
  exact h.le

/-- The cutoff has compact support (contained in the set where all `‖x j‖ ≤ 2R`). -/
theorem cutoff_hasCompactSupport (N : ℕ) {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff N R) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (2 * R)) fun x hx => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity), not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    exact cutoff_eq_zero N hR x j (not_le.1 hj)

/-- The cutoff is invariant under permutations of the electrons. -/
theorem cutoff_comp_perm (N : ℕ) (R : ℝ) (σ : Equiv.Perm (Fin N)) (x : Pos N) :
    cutoff N R (x ∘ σ) = cutoff N R x :=
  Equiv.prod_comp σ fun j => cutoffProfile (R⁻¹ • x j)

/-- The cutoff, viewed as a complex-valued function, is a test function. -/
theorem isTestFunction_cutoff (N : ℕ) {R : ℝ} (hR : 0 < R) :
    IsTestFunction (fun x => (cutoff N R x : ℂ)) :=
  isTestFunction_ofReal (cutoff_contDiff N hR) (cutoff_hasCompactSupport N hR)

/-- The cutoff is bounded by `1` in absolute value. -/
theorem norm_cutoff_le_one (N : ℕ) (R : ℝ) (x : Pos N) : ‖(cutoff N R x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (cutoff_mem_Icc' N R x).1]
  exact (cutoff_mem_Icc' N R x).2

/-- The derivative of the cutoff in the variables of electron `j`: only the `j`-th factor is
differentiated, `∂_{x_j} ∏_k θ(x_k/R) · v = (∏_{k ≠ j} θ(x_k/R)) · R⁻¹ · θ'(x_j/R) v`. -/
theorem fderiv_cutoff_single (N : ℕ) (R : ℝ) (x : Pos N) (j : Fin N) (v : E3) :
    fderiv ℝ (cutoff N R) x (Pi.single j v)
      = (∏ k ∈ Finset.univ.erase j, cutoffProfile (R⁻¹ • x k))
        * (R⁻¹ * fderiv ℝ cutoffProfile (R⁻¹ • x j) v) := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun x : Pos N => cutoffProfile (R⁻¹ • x k))
        ((R⁻¹ • fderiv ℝ cutoffProfile (R⁻¹ • x k)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k)) x := by
    intro k _
    have h1 : HasFDerivAt (fun y : E3 => cutoffProfile (R⁻¹ • y))
        (R⁻¹ • fderiv ℝ cutoffProfile (R⁻¹ • x k)) (x k) := by
      rw [← fderiv_comp_smul]
      exact ((cutoffProfile_contDiff.comp (contDiff_const_smul R⁻¹)).differentiable
        (by simp) _).hasFDerivAt
    exact h1.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).hasFDerivAt
  have h := HasFDerivAt.finsetProd hk
  have e : cutoff N R = fun x => ∏ k ∈ Finset.univ, cutoffProfile (R⁻¹ • x k) := rfl
  rw [e, h.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · simp

/-- The gradient of the cutoff is `O(1/R)` with a constant independent of `N` and `R`: there is
`C ≥ 0` such that `|∂(cutoff N R)/∂x_{j,a} (x)| ≤ C / R` for all `N`, all `R > 0`, all
`x ∈ (ℝ³)^N`, all electrons `j` and all coordinates `a`. -/
theorem exists_cutoff_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (R : ℝ), 0 < R →
    ∀ (x : Pos N) (j : Fin N) (a : Fin 3),
      ‖partialDeriv (fun x => (cutoff N R x : ℂ)) j a x‖ ≤ C / R := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_cutoffProfile_bound
  refine ⟨C, hC0, fun N R hR x j a => ?_⟩
  rw [partialDeriv_ofReal ((cutoff_contDiff' N R).differentiable (by simp)), Complex.norm_real,
    fderiv_cutoff_single, norm_mul]
  have h1 : ‖∏ k ∈ Finset.univ.erase j, cutoffProfile (R⁻¹ • x k)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => cutoffProfile_nonneg _)]
    exact Finset.prod_le_one₀ (fun k _ => cutoffProfile_nonneg _) fun k _ => cutoffProfile_le_one _
  have h2 : ‖R⁻¹ * fderiv ℝ cutoffProfile (R⁻¹ • x j) (EuclideanSpace.single a 1)‖ ≤ C / R := by
    rw [norm_mul, Real.norm_of_nonneg (inv_pos.2 hR).le, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hR).le
    calc ‖fderiv ℝ cutoffProfile (R⁻¹ • x j) (EuclideanSpace.single a 1)‖
        ≤ ‖fderiv ℝ cutoffProfile (R⁻¹ • x j)‖ * ‖EuclideanSpace.single a (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := by
          gcongr
          · exact hC _
          · simp
      _ = C := mul_one C
  calc ‖∏ k ∈ Finset.univ.erase j, cutoffProfile (R⁻¹ • x k)‖
        * ‖R⁻¹ * fderiv ℝ cutoffProfile (R⁻¹ • x j) (EuclideanSpace.single a 1)‖
      ≤ 1 * (C / R) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = C / R := one_mul _

/-! ## Two limits in `L²` -/

/-- Dominated convergence in `L²`: if `‖G n x‖ ≤ ‖b x‖` almost everywhere with `b ∈ L²`, and
`G n x → 0` for almost every `x`, then `‖G n‖_{L²} → 0`. -/
theorem tendsto_eLpNorm_two_of_dominated {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {G : ℕ → α → E} {b : α → F}
    (hb : MemLp b 2 μ) (hG : ∀ n, AEStronglyMeasurable (G n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖G n x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => G n x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => eLpNorm (G n) 2 μ) Filter.atTop (nhds 0) := by
  have e : ∀ n, eLpNorm (G n) 2 μ = (∫⁻ x, ‖G n x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := fun n => by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) (hG n)
  have L : Filter.Tendsto (fun n => ∫⁻ x, ‖G n x‖ₑ ^ (2 : ℝ) ∂μ) Filter.atTop
      (nhds (∫⁻ _, (0 : ENNReal) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖b x‖ₑ ^ (2 : ℝ))
      (fun n => ?_) (fun n => ?_) ?_ ?_
    · exact (hG n).eNorm.pow_const _
    · filter_upwards [hbound n] with x hx
      exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 hx) (by norm_num)
    · have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
        hb.eLpNorm_lt_top
      simpa using this.ne
    · filter_upwards [hlim] with x hx
      have := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hx)
      simpa [Function.comp_def] using this
  rw [lintegral_zero] at L
  have := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp L
  simpa [e, Function.comp_def] using this

/-- Cutting off far away does not change an `L²` function in the limit:
`‖cutoff N (n+1) · f − f‖_{L²} → 0` as `n → ∞`, for `f ∈ L²((ℝ³)^N)`. -/
theorem tendsto_eLpNorm_cutoff_mul_sub {N : ℕ} {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    Filter.Tendsto
      (fun n : ℕ => eLpNorm (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ) * f x - f x) 2 volume)
      Filter.atTop (nhds 0) := by
  refine tendsto_eLpNorm_two_of_dominated hf (fun n => ?_) (fun n => ?_) ?_
  · exact ((Complex.continuous_ofReal.comp
      (cutoff_contDiff' N _).continuous).aestronglyMeasurable.mul hf.aestronglyMeasurable).sub
        hf.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have e : (cutoff N ((n : ℝ) + 1) x : ℂ) * f x - f x
        = ((cutoff N ((n : ℝ) + 1) x - 1 : ℝ) : ℂ) * f x := by
      push_cast; ring
    have hc := cutoff_mem_Icc' N ((n : ℝ) + 1) x
    rw [e, norm_mul, Complex.norm_real]
    calc ‖cutoff N ((n : ℝ) + 1) x - 1‖ * ‖f x‖ ≤ 1 * ‖f x‖ := by
          gcongr
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hc.1, hc.2]
      _ = ‖f x‖ := one_mul _
  · refine Filter.Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    have hn' : ‖x‖ ≤ (n : ℝ) + 1 :=
      (Nat.le_ceil ‖x‖).trans ((Nat.cast_le.2 hn).trans (by linarith))
    rw [cutoff_eq_one N (by positivity) x fun j => (norm_le_pi_norm x j).trans hn']
    simp

/-- The gradient term of the cutoff disappears in the limit:
`‖(∂ cutoff N (n+1)/∂x_{j,a}) · f‖_{L²} → 0` as `n → ∞`, for `f ∈ L²((ℝ³)^N)`. -/
theorem tendsto_eLpNorm_cutoff_deriv_mul {N : ℕ} {f : Pos N → ℂ} (hf : MemLp f 2 volume)
    (j : Fin N) (a : Fin 3) :
    Filter.Tendsto
      (fun n : ℕ => eLpNorm
        (fun x => partialDeriv (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ)) j a x * f x) 2 volume)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, -, hC⟩ := exists_cutoff_deriv_bound
  have hle : ∀ n : ℕ, eLpNorm
      (fun x => partialDeriv (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ)) j a x * f x) 2 volume
        ≤ ENNReal.ofReal (C / ((n : ℝ) + 1)) * eLpNorm f 2 volume := fun n => by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Filter.Eventually.of_forall fun x => ?_) 2
    · exact (continuous_partialDeriv (Complex.ofRealCLM.contDiff.comp
        (cutoff_contDiff' N _)) j a).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · rw [norm_mul]
      gcongr
      exact hC N _ (by positivity) x j a
  have hlim : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal (C / ((n : ℝ) + 1)) * eLpNorm f 2 volume)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hf.eLpNorm_ne_top)
    rwa [zero_mul] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

end D69N
