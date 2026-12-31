/-
D69N formalization, foundations: permutation-invariant mollification on `(ℝ³)^N`.
Everything in this file is proved.
-/
module

public import D69N.StatementSanity0
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mollification on `(ℝ³)^N` that commutes with permutations of the electrons

The form domain of `D69N/Statement.lean` is a hand-rolled `H¹` (`HasWeakPartial`).  This file
provides the smoothing operators needed to pass from smooth functions to that space.

* `mollifier N n : Pos N → ℝ` is the kernel `ρ_n(x) = ∏_j b_n(x_j)`, where `b_n` is the explicit
  smooth radial bump `b_n(y) = s(1 − (n+1)²|y|²) / ∫ s(1 − (n+1)²|z|²) dz` on `ℝ³`
  (`s = Real.smoothTransition`), which has integral `1` and vanishes where `|y| ≥ 1/(n+1)`.  The
  kernel is smooth, nonnegative, compactly supported, has integral `1`, is even, depends on `x`
  only through the norms `|x_j|` (`mollifier_eq_of_norm_eq`), and is invariant under every
  permutation of the electrons.  (Mathlib's `ContDiffBump` is not used: its profile is an
  unspecified element chosen from `HasContDiffBump`, so neither permutation invariance on `Pos N`
  nor radial symmetry on `ℝ³` can be proved for it.)
* `mollify n f x = ∫ ρ_n(x − t) f(t) dt` is the mollification of `f : Pos N → ℂ`.
* `mollify n f` is smooth for locally integrable `f` (`mollify_contDiff`), linear in `f`
  (`mollify_add`, `mollify_smul`, `mollify_sub`), and commutes with permutations of the electrons
  (`mollify_comp_perm`), so it preserves antisymmetry.
* `‖ρ_n ⋆ f‖₂ ≤ ‖f‖₂` (`eLpNorm_mollify_le`), from the pointwise Jensen bound
  `|ρ_n ⋆ f|² ≤ ρ_n ⋆ |f|²` (`norm_mollify_sq_le`) and Fubini.
* `∂_{j,a}(ρ_n ⋆ f) = ρ_n ⋆ g` when `g` is the weak partial derivative `∂f/∂x_{j,a}`
  (`partialDeriv_mollify`).
* `ρ_n ⋆ f → f` in `L²` for `f ∈ L²` (`tendsto_eLpNorm_mollify_sub`), hence almost everywhere
  along a subsequence (`exists_subseq_ae_tendsto_mollify`) and with convergence of `∫ |·|²`
  (`tendsto_integral_norm_mollify_sq`).

`N = 0` is covered by the same proofs: `Pos 0` is a one-point space of volume `1`, the kernel is
the constant `1` and `mollify n f = f` (`mollifier_zero_electrons`, `mollify_zero_electrons`).

The file also declares the two instances on `volume : Measure (Pos N)` that Lean's instance search
does not find by itself (`IsNegInvariant`, `Regular`), under names specific to this file.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff Convolution Pointwise

namespace D69N

/-! ## Instances on `Pos N` that instance search does not find -/

/-- `volume` on `Pos N` is invariant under `x ↦ -x`. -/
instance instIsNegInvariantVolumePosM (N : ℕ) : (volume : Measure (Pos N)).IsNegInvariant :=
  Pi.isNegInvariant_volume

/-- `volume` on `Pos N` is a regular measure. -/
instance instRegularVolumePosM (N : ℕ) : (volume : Measure (Pos N)).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume

/-! ## The kernel -/

/-- The unnormalised one-electron profile `β_n(y) = s(1 − (n+1)²|y|²)` on `ℝ³`, with `s` the
smooth step `Real.smoothTransition` (`s = 0` on `(−∞,0]`, `s = 1` on `[1,∞)`): a smooth radial
function with values in `[0,1]`, equal to `1` at the origin and to `0` where `|y| ≥ 1/(n+1)`. -/
noncomputable def mollifierProfile (n : ℕ) (y : E3) : ℝ :=
  Real.smoothTransition (1 - ((n : ℝ) + 1) ^ 2 * ‖y‖ ^ 2)

/-- `β_n ≥ 0`. -/
theorem mollifierProfile_nonneg (n : ℕ) (y : E3) : 0 ≤ mollifierProfile n y :=
  Real.smoothTransition.nonneg _

/-- `β_n` is smooth. -/
theorem mollifierProfile_contDiff (n : ℕ) : ContDiff ℝ ∞ (mollifierProfile n) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- `β_n(0) = 1`. -/
theorem mollifierProfile_zero (n : ℕ) : mollifierProfile n 0 = 1 := by
  apply Real.smoothTransition.one_of_one_le
  simp

/-- `β_n(y) = 0` when `|y| ≥ 1/(n+1)`. -/
theorem mollifierProfile_eq_zero_of_le (n : ℕ) {y : E3} (h : 1 / ((n : ℝ) + 1) ≤ ‖y‖) :
    mollifierProfile n y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 ≤ ‖y‖ * ((n : ℝ) + 1) := (div_le_iff₀ hn).1 h
  nlinarith [norm_nonneg y]

/-- `β_n` has compact support. -/
theorem mollifierProfile_hasCompactSupport (n : ℕ) : HasCompactSupport (mollifierProfile n) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (1 / ((n : ℝ) + 1))) fun y hy => by
    apply mollifierProfile_eq_zero_of_le
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact hy.le

/-- `∫ β_n > 0`. -/
theorem integral_mollifierProfile_pos (n : ℕ) : 0 < ∫ y, mollifierProfile n y :=
  (mollifierProfile_contDiff n).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (mollifierProfile_hasCompactSupport n) (mollifierProfile_nonneg n) (x := 0)
    (by rw [mollifierProfile_zero]; exact one_ne_zero)

/-- The one-electron kernel `b_n = β_n / ∫ β_n` on `ℝ³`: smooth, radial, nonnegative, with
integral `1`, and vanishing where `|y| ≥ 1/(n+1)`. -/
noncomputable def mollifier₁ (n : ℕ) (y : E3) : ℝ :=
  mollifierProfile n y / ∫ z, mollifierProfile n z

/-- A smooth probability kernel on `(ℝ³)^N` supported where every `‖x j‖ ≤ 1/(n+1)`. -/
noncomputable def mollifier (N n : ℕ) : Pos N → ℝ := fun x => ∏ j, mollifier₁ n (x j)

/-- `b_n ≥ 0`. -/
theorem mollifier₁_nonneg (n : ℕ) (y : E3) : 0 ≤ mollifier₁ n y :=
  div_nonneg (mollifierProfile_nonneg n y) (integral_mollifierProfile_pos n).le

/-- `b_n` is smooth. -/
theorem mollifier₁_contDiff (n : ℕ) : ContDiff ℝ ∞ (mollifier₁ n) :=
  (mollifierProfile_contDiff n).div_const _

/-- `∫ b_n = 1`. -/
theorem integral_mollifier₁ (n : ℕ) : ∫ y, mollifier₁ n y = 1 := by
  simp only [mollifier₁]
  rw [integral_div, div_self (integral_mollifierProfile_pos n).ne']

/-- `b_n` is radial: `b_n(y)` depends on `y` only through `|y|`. -/
theorem mollifier₁_eq_of_norm_eq (n : ℕ) {y y' : E3} (h : ‖y‖ = ‖y'‖) :
    mollifier₁ n y = mollifier₁ n y' := by
  simp only [mollifier₁, mollifierProfile, h]

/-- `b_n(−y) = b_n(y)`. -/
theorem mollifier₁_neg (n : ℕ) (y : E3) : mollifier₁ n (-y) = mollifier₁ n y :=
  mollifier₁_eq_of_norm_eq n (norm_neg y)

/-- `b_n(y) = 0` when `|y| > 1/(n+1)`. -/
theorem mollifier₁_eq_zero_of_lt (n : ℕ) (y : E3) (h : 1 / ((n : ℝ) + 1) < ‖y‖) :
    mollifier₁ n y = 0 := by
  rw [mollifier₁, mollifierProfile_eq_zero_of_le n h.le, zero_div]

/-- The kernel is nonnegative: `ρ_n ≥ 0`. -/
theorem mollifier_nonneg (N n : ℕ) (x : Pos N) : 0 ≤ mollifier N n x :=
  Finset.prod_nonneg fun j _ => mollifier₁_nonneg n (x j)

/-- The kernel `ρ_n` is infinitely differentiable. -/
theorem mollifier_contDiff (N n : ℕ) : ContDiff ℝ ∞ (mollifier N n) :=
  contDiff_prod fun j _ => (mollifier₁_contDiff n).comp (contDiff_apply ℝ (fun _ : Fin N => E3) j)

/-- The kernel vanishes as soon as one electron coordinate has `|x_j| > 1/(n+1)`. -/
theorem mollifier_eq_zero_of_lt (N n : ℕ) (x : Pos N) (j : Fin N)
    (h : 1 / ((n : ℝ) + 1) < ‖x j‖) : mollifier N n x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (mollifier₁_eq_zero_of_lt n (x j) h)

/-- The support of the kernel is contained in the closed ball of radius `1/(n+1)` for the norm
`max_j |x_j|` of `(ℝ³)^N`. -/
theorem support_mollifier_subset (N n : ℕ) :
    Function.support (mollifier N n) ⊆ Metric.closedBall 0 (1 / ((n : ℝ) + 1)) := by
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  by_contra hlt
  exact hx (mollifier_eq_zero_of_lt N n x j (not_le.1 hlt))

/-- The kernel `ρ_n` has compact support. -/
theorem mollifier_hasCompactSupport (N n : ℕ) : HasCompactSupport (mollifier N n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (support_mollifier_subset N n)

/-- The kernel is a probability density: `∫ ρ_n(x) dx = 1`. -/
theorem integral_mollifier (N n : ℕ) : ∫ x, mollifier N n x = 1 := by
  simp only [mollifier]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin N => mollifier₁ n)]
  simp only [integral_mollifier₁, Finset.prod_const_one]

/-- The kernel is invariant under permutations of the electrons:
`ρ_n(x_{σ(1)},…,x_{σ(N)}) = ρ_n(x₁,…,x_N)`. -/
theorem mollifier_comp_perm (N n : ℕ) (σ : Equiv.Perm (Fin N)) (x : Pos N) :
    mollifier N n (x ∘ σ) = mollifier N n x :=
  Equiv.prod_comp σ fun j => mollifier₁ n (x j)

/-- The kernel is even: `ρ_n(−x) = ρ_n(x)`. -/
theorem mollifier_neg (N n : ℕ) (x : Pos N) : mollifier N n (-x) = mollifier N n x := by
  simp only [mollifier, Pi.neg_apply, mollifier₁_neg]

/-- The kernel depends on `x` only through the norms `|x_j|` of the electron coordinates.  In
particular it is invariant under rotations of `ℝ³` applied to the electrons. -/
theorem mollifier_eq_of_norm_eq (N n : ℕ) {x x' : Pos N} (h : ∀ j, ‖x j‖ = ‖x' j‖) :
    mollifier N n x = mollifier N n x' :=
  Finset.prod_congr rfl fun j _ => mollifier₁_eq_of_norm_eq n (h j)

/-- The kernel is continuous. -/
theorem mollifier_continuous (N n : ℕ) : Continuous (mollifier N n) :=
  (mollifier_contDiff N n).continuous

/-- The kernel is integrable. -/
theorem mollifier_integrable (N n : ℕ) : Integrable (mollifier N n) :=
  (mollifier_continuous N n).integrable_of_hasCompactSupport (mollifier_hasCompactSupport N n)

/-- The kernel recentred at `x`, `t ↦ ρ_n(x − t)`, is continuous. -/
theorem mollifier_sub_continuous (N n : ℕ) (x : Pos N) :
    Continuous fun t => mollifier N n (x - t) :=
  (mollifier_continuous N n).comp (continuous_const.sub continuous_id)

/-- The kernel recentred at `x`, `t ↦ ρ_n(x − t)`, has compact support. -/
theorem mollifier_sub_hasCompactSupport (N n : ℕ) (x : Pos N) :
    HasCompactSupport fun t => mollifier N n (x - t) :=
  (mollifier_hasCompactSupport N n).comp_homeomorph (Homeomorph.subLeft x)

/-- The kernel recentred at `x` is a probability density: `∫ ρ_n(x − t) dt = 1`. -/
theorem integral_mollifier_sub (N n : ℕ) (x : Pos N) : ∫ t, mollifier N n (x - t) = 1 := by
  rw [integral_sub_left_eq_self (mollifier N n) volume x, integral_mollifier]

/-! ## Mollification -/

/-- Mollification `(ρ_n ⋆ f)(x) = ∫ ρ_n(x − t) f(t) dt`. -/
noncomputable def mollify {N : ℕ} (n : ℕ) (f : Pos N → ℂ) : Pos N → ℂ :=
  fun x => ∫ t, (mollifier N n (x - t) : ℂ) * f t

/-- `mollify n f` is Mathlib's convolution `ρ_n ⋆ f` of the kernel with `f` (with respect to
scalar multiplication `ℝ × ℂ → ℂ` and the Lebesgue measure). -/
theorem mollify_eq_convolution {N : ℕ} (n : ℕ) (f : Pos N → ℂ) :
    mollify n f = mollifier N n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_eq_swap]
  simp only [mollify, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

/-- The integrand `t ↦ ρ_n(x − t) f(t)` defining `(ρ_n ⋆ f)(x)` is integrable when `f` is locally
integrable. -/
theorem integrable_mollifier_mul {N : ℕ} (n : ℕ) {f : Pos N → ℂ}
    (hf : LocallyIntegrable f volume) (x : Pos N) :
    Integrable fun t => (mollifier N n (x - t) : ℂ) * f t := by
  have h := hf.integrable_smul_left_of_hasCompactSupport (mollifier_sub_continuous N n x)
    (mollifier_sub_hasCompactSupport N n x)
  simpa only [Complex.real_smul] using h

/-- The mollification `ρ_n ⋆ f` of a locally integrable function is infinitely differentiable. -/
theorem mollify_contDiff {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify n f) := by
  rw [mollify_eq_convolution]
  exact (mollifier_hasCompactSupport N n).contDiff_convolution_left _ (mollifier_contDiff N n) hf

/-- The mollification `ρ_n ⋆ f` of a locally integrable function is continuous. -/
theorem mollify_continuous {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : LocallyIntegrable f volume) :
    Continuous (mollify n f) :=
  (mollify_contDiff n hf).continuous

/-- `ρ_n ⋆ f` only depends on the almost everywhere class of `f`. -/
theorem mollify_congr_ae {N : ℕ} (n : ℕ) {f g : Pos N → ℂ} (h : f =ᵐ[volume] g) :
    mollify n f = mollify n g := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- `ρ_n ⋆ (f + g) = ρ_n ⋆ f + ρ_n ⋆ g` for locally integrable `f`, `g`. -/
theorem mollify_add {N : ℕ} (n : ℕ) {f g : Pos N → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) : mollify n (f + g) = mollify n f + mollify n g := by
  funext x
  simp only [mollify, Pi.add_apply, mul_add]
  exact integral_add (integrable_mollifier_mul n hf x) (integrable_mollifier_mul n hg x)

/-- `ρ_n ⋆ (c f) = c (ρ_n ⋆ f)` for a complex constant `c` (no integrability needed). -/
theorem mollify_smul {N : ℕ} (n : ℕ) (c : ℂ) (f : Pos N → ℂ) :
    mollify n (fun x => c * f x) = fun x => c * mollify n f x := by
  funext x
  simp only [mollify]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  ring

/-- `ρ_n ⋆ (f − g) = ρ_n ⋆ f − ρ_n ⋆ g` for locally integrable `f`, `g`. -/
theorem mollify_sub {N : ℕ} (n : ℕ) {f g : Pos N → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) : mollify n (f - g) = mollify n f - mollify n g := by
  funext x
  simp only [mollify, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_mollifier_mul n hf x) (integrable_mollifier_mul n hg x)

/-- Mollification commutes with permutations of the electrons:
`ρ_n ⋆ (f ∘ σ) = (ρ_n ⋆ f) ∘ σ`, where `(f ∘ σ)(x) = f(x_{σ(1)},…,x_{σ(N)})`.  No integrability
is needed. -/
theorem mollify_comp_perm {N : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin N)) (f : Pos N → ℂ) :
    mollify n (fun x => f (x ∘ σ)) = fun x => mollify n f (x ∘ σ) := by
  funext x
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) σ).symm
  simp only [mollify]
  rw [← h.integral_comp' (fun t => (mollifier N n (x ∘ σ - t) : ℂ) * f t)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => E3) σ).symm t = t ∘ σ := rfl
  have e' : x ∘ σ - t ∘ σ = (x - t) ∘ σ := rfl
  simp only [e, e', mollifier_comp_perm]

/-- The support of `ρ_n ⋆ g` stays within distance `1` of the support of `g`. -/
theorem support_mollify_subset {N : ℕ} (n : ℕ) (g : Pos N → ℂ) :
    Function.support (mollify n g) ⊆ Metric.closedBall (0 : Pos N) 1 + tsupport g := by
  rw [mollify_eq_convolution]
  refine (support_convolution_subset _).trans (Set.add_subset_add ?_ subset_closure)
  refine (support_mollifier_subset N n).trans (Metric.closedBall_subset_closedBall ?_)
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The mollification of a compactly supported function has compact support. -/
theorem hasCompactSupport_mollify {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (mollify n f) := by
  rw [mollify_eq_convolution]
  exact (mollifier_hasCompactSupport N n).convolution _ hf

/-- The mollification of a compactly supported locally integrable function is a test function. -/
theorem isTestFunction_mollify {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : LocallyIntegrable f volume)
    (hfc : HasCompactSupport f) : IsTestFunction (mollify n f) :=
  ⟨mollify_contDiff n hf, hasCompactSupport_mollify n hfc⟩

/-- With no electrons the kernel is the constant `1`. -/
theorem mollifier_zero_electrons (n : ℕ) (x : Pos 0) : mollifier 0 n x = 1 := by
  simp [mollifier]

/-- With no electrons (`Pos 0` is a one-point space of volume `1`) mollification is the
identity. -/
theorem mollify_zero_electrons (n : ℕ) (f : Pos 0 → ℂ) : mollify n f = f := by
  funext x
  simp only [mollify, mollifier_zero_electrons, integral_unique, Measure.real,
    volume_pos_zero_univ, ENNReal.toReal_one, Complex.ofReal_one, one_mul, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

/-! ## Contraction in `L²` -/

/-- Jensen's inequality for the square against a probability weight:
`(∫ w g)² ≤ ∫ w g²` when `w ≥ 0` and `∫ w = 1`. -/
theorem sq_integral_mul_le_integral_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ} (hw : ∀ t, 0 ≤ w t) (hw1 : ∫ t, w t ∂μ = 1) (hwi : Integrable w μ)
    (h1 : Integrable (fun t => w t * g t) μ) (h2 : Integrable (fun t => w t * g t ^ 2) μ) :
    (∫ t, w t * g t ∂μ) ^ 2 ≤ ∫ t, w t * g t ^ 2 ∂μ := by
  set m := ∫ t, w t * g t ∂μ with hm
  have h0 : 0 ≤ ∫ t, w t * (g t - m) ^ 2 ∂μ :=
    integral_nonneg fun t => mul_nonneg (hw t) (sq_nonneg _)
  have he : ∀ t, w t * (g t - m) ^ 2 = w t * g t ^ 2 - 2 * m * (w t * g t) + m ^ 2 * w t :=
    fun t => by ring
  have e1 : ∫ t, (w t * g t ^ 2 - 2 * m * (w t * g t) + m ^ 2 * w t) ∂μ
      = (∫ t, w t * g t ^ 2 ∂μ) - 2 * m * m + m ^ 2 * 1 := by
    have i1 : Integrable (fun t => 2 * m * (w t * g t)) μ := h1.const_mul _
    have i2 : Integrable (fun t => w t * g t ^ 2 - 2 * m * (w t * g t)) μ := h2.sub i1
    have i3 : Integrable (fun t => m ^ 2 * w t) μ := hwi.const_mul _
    rw [integral_add i2 i3, integral_sub h2 i1, integral_const_mul, integral_const_mul, hw1]
  simp only [he] at h0
  rw [e1] at h0
  nlinarith

/-- Pointwise Jensen bound for the mollification of `f ∈ L²`:
`|(ρ_n ⋆ f)(x)|² ≤ (ρ_n ⋆ |f|²)(x) = ∫ ρ_n(x − t) |f(t)|² dt` for every `x`. -/
theorem norm_mollify_sq_le {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : MemLp f 2 volume) (x : Pos N) :
    ‖mollify n f x‖ ^ 2 ≤ ∫ t, mollifier N n (x - t) * ‖f t‖ ^ 2 := by
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  have hc := mollifier_sub_continuous N n x
  have hcs := mollifier_sub_hasCompactSupport N n x
  have hwi : Integrable fun t => mollifier N n (x - t) := hc.integrable_of_hasCompactSupport hcs
  have hn : ∀ t, ‖(mollifier N n (x - t) : ℂ) * f t‖ = mollifier N n (x - t) * ‖f t‖ :=
    fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mollifier_nonneg N n _)]
  have h1 : Integrable fun t => mollifier N n (x - t) * ‖f t‖ := by
    simpa only [hn] using (integrable_mollifier_mul n hloc x).norm
  have hsq : Integrable fun t => ‖f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 : Integrable fun t => mollifier N n (x - t) * ‖f t‖ ^ 2 := by
    simpa only [smul_eq_mul] using
      hsq.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hcs
  have hle : ‖mollify n f x‖ ≤ ∫ t, mollifier N n (x - t) * ‖f t‖ := by
    simpa only [mollify, hn] using
      norm_integral_le_integral_norm (fun t => (mollifier N n (x - t) : ℂ) * f t)
  calc ‖mollify n f x‖ ^ 2 ≤ (∫ t, mollifier N n (x - t) * ‖f t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ ∫ t, mollifier N n (x - t) * ‖f t‖ ^ 2 :=
        sq_integral_mul_le_integral_mul_sq (fun t => mollifier_nonneg N n _)
          (integral_mollifier_sub N n x) hwi h1 h2

/-- For an integrable real function `F`, `ρ_n ⋆ F` is integrable and has the same integral:
`∫ (∫ ρ_n(x − t) F(t) dt) dx = ∫ F(t) dt` (Fubini and translation invariance). -/
theorem integrable_integral_mollifier_mul {N : ℕ} (n : ℕ) {F : Pos N → ℝ} (hF : Integrable F) :
    Integrable (fun x => ∫ t, mollifier N n (x - t) * F t) ∧
      ∫ x, ∫ t, mollifier N n (x - t) * F t = ∫ t, F t := by
  have e : (fun x => ∫ t, mollifier N n (x - t) * F t)
      = F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollifier N n := by
    funext x
    simp only [convolution, ContinuousLinearMap.mul_apply', mul_comm]
  rw [e]
  refine ⟨hF.integrable_convolution _ (mollifier_integrable N n), ?_⟩
  rw [integral_convolution _ hF (mollifier_integrable N n), integral_mollifier,
    ContinuousLinearMap.mul_apply', mul_one]

/-- `|ρ_n ⋆ f|²` is integrable for `f ∈ L²`. -/
theorem integrable_norm_mollify_sq {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    Integrable fun x => ‖mollify n f x‖ ^ 2 := by
  have hsq : Integrable fun t => ‖f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine (integrable_integral_mollifier_mul n hsq).1.mono'
    ((mollify_continuous n (hf.locallyIntegrable one_le_two)).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_mollify_sq_le n hf x

/-- `∫ |ρ_n ⋆ f|² dx ≤ ∫ |f|² dx` for `f ∈ L²`. -/
theorem integral_norm_mollify_sq_le {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    ∫ x, ‖mollify n f x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := by
  have hsq : Integrable fun t => ‖f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [← (integrable_integral_mollifier_mul n hsq).2]
  exact integral_mono (integrable_norm_mollify_sq n hf) (integrable_integral_mollifier_mul n hsq).1
    fun x => norm_mollify_sq_le n hf x

/-- The mollification of an `L²` function is in `L²`. -/
theorem mollify_memLp {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    MemLp (mollify n f) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (mollify_continuous n (hf.locallyIntegrable one_le_two)).aestronglyMeasurable).2
    (integrable_norm_mollify_sq n hf)

/-- `(‖u‖₂)² = ∫ |u|²` for `u ∈ L²`, with `‖u‖₂ = (eLpNorm u 2 μ).toReal`. -/
theorem toReal_eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℂ}
    (hu : MemLp u 2 μ) : (eLpNorm u 2 μ).toReal ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := integral_nonneg fun x => by positivity
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- The `L²` seminorm is monotone in `∫ |·|²`. -/
theorem eLpNorm_two_le_of_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (h : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ ∫ x, ‖v x‖ ^ 2 ∂μ) : eLpNorm u 2 μ ≤ eLpNorm v 2 μ := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hv.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (integral_nonneg fun x => by positivity) h (by norm_num))

/-- Mollification is a contraction of `L²`: `‖ρ_n ⋆ f‖₂ ≤ ‖f‖₂`. -/
theorem eLpNorm_mollify_le {N : ℕ} (n : ℕ) {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (mollify n f) 2 volume ≤ eLpNorm f 2 volume :=
  eLpNorm_two_le_of_integral_sq_le (mollify_memLp n hf) hf (integral_norm_mollify_sq_le n hf)

/-! ## Mollification commutes with weak derivatives -/

/-- The classical partial derivative of `ρ_n ⋆ f` falls on the kernel:
`∂_{j,a}(ρ_n ⋆ f)(x) = ∫ (∂_{j,a}ρ_n)(x − t) f(t) dt`. -/
theorem partialDeriv_mollify_eq_integral {N : ℕ} (n : ℕ) {f : Pos N → ℂ}
    (hf : LocallyIntegrable f volume) (j : Fin N) (a : Fin 3) (x : Pos N) :
    partialDeriv (mollify n f) j a x
      = ∫ t, (fderiv ℝ (mollifier N n) (x - t)
          (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℂ) * f t := by
  have hρs : ContDiff ℝ ∞ (mollifier N n) := mollifier_contDiff N n
  have hρc : HasCompactSupport (mollifier N n) := mollifier_hasCompactSupport N n
  have hd := hρc.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) (hρs.of_le (by simp)) hf x
  have hex : ConvolutionExistsAt (fderiv ℝ (mollifier N n)) f x
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL (Pos N)) volume :=
    (hρc.fderiv ℝ).convolutionExists_left _ (hρs.continuous_fderiv (by simp)) hf x
  rw [partialDeriv, mollify_eq_convolution, hd.fderiv, convolution_eq_swap,
    ContinuousLinearMap.integral_apply hex.integrable_swap]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
    Complex.real_smul]

/-- Mollification commutes with weak partial derivatives: if `g = ∂f/∂x_{j,a}` weakly, then the
classical derivative `∂_{j,a}(ρ_n ⋆ f)` equals `ρ_n ⋆ g` at every point.  Local integrability of
`g` is not needed for this identity. -/
theorem partialDeriv_mollify_of_hasWeakPartial {N : ℕ} (n : ℕ) {f g : Pos N → ℂ} {j : Fin N}
    {a : Fin 3} (hf : LocallyIntegrable f volume) (h : HasWeakPartial f g j a) :
    partialDeriv (mollify n f) j a = mollify n g := by
  funext x
  have hρs : ContDiff ℝ ∞ (mollifier N n) := mollifier_contDiff N n
  have hψs : ContDiff ℝ ∞ fun t => mollifier N n (x - t) :=
    hρs.comp (contDiff_const.sub contDiff_id)
  -- test the weak derivative against `t ↦ ρ_n(x − t)`
  have hw := h _ (isTestFunction_ofReal hψs (mollifier_sub_hasCompactSupport N n x))
  have hpd : ∀ t, partialDeriv (fun t => ((mollifier N n (x - t) : ℝ) : ℂ)) j a t
      = -(fderiv ℝ (mollifier N n) (x - t)
          (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℂ) := fun t => by
    rw [partialDeriv_ofReal (hψs.differentiable (by simp))]
    have h1 : HasFDerivAt (fun t : Pos N => x - t) (-(ContinuousLinearMap.id ℝ (Pos N))) t :=
      (hasFDerivAt_id t).const_sub x
    have h2 := ((hρs.differentiable (by simp)) (x - t)).hasFDerivAt.comp t h1
    have h3 : (mollifier N n ∘ fun t : Pos N => x - t) = fun t => mollifier N n (x - t) := rfl
    rw [h3] at h2
    rw [h2.fderiv]
    simp
  simp only [hpd, mul_neg, integral_neg, neg_inj] at hw
  rw [partialDeriv_mollify_eq_integral n hf j a x]
  simp only [mollify]
  simpa only [mul_comm] using hw

/-- Mollification commutes with weak partial derivatives: if `g` is the weak partial derivative
`∂f/∂x_{j,a}` of `f`, then the classical partial derivative of the smooth function `ρ_n ⋆ f` is
`∂_{j,a}(ρ_n ⋆ f) = ρ_n ⋆ g`, at every point. -/
theorem partialDeriv_mollify {N : ℕ} (n : ℕ) {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : HasWeakPartial f g j a) : partialDeriv (mollify n f) j a = mollify n g := by
  -- `hg` belongs to the agreed interface; the identity holds without it.
  have _hg := hg
  exact partialDeriv_mollify_of_hasWeakPartial n hf h

/-- If `g` is the weak partial derivative `∂f/∂x_{j,a}` of `f`, then `ρ_n ⋆ g` is the weak
partial derivative of `ρ_n ⋆ f`. -/
theorem hasWeakPartial_mollify {N : ℕ} (n : ℕ) {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (hf : LocallyIntegrable f volume) (h : HasWeakPartial f g j a) :
    HasWeakPartial (mollify n f) (mollify n g) j a := by
  rw [← partialDeriv_mollify_of_hasWeakPartial n hf h]
  exact hasWeakPartial_of_contDiff ((mollify_contDiff n hf).of_le (by simp)) j a

/-! ## Convergence in `L²` -/

/-- For a continuous compactly supported `g`, `ρ_n ⋆ g → g` uniformly: for every `δ > 0`,
`|(ρ_n ⋆ g)(x) − g(x)| ≤ δ` for all `x` once `n` is large. -/
theorem eventually_dist_mollify_le {N : ℕ} {g : Pos N → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x, dist (mollify n g x) (g x) ≤ δ := by
  obtain ⟨η, hη, hηδ⟩ :=
    Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) δ hδ
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) + 1) < η :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)
  filter_upwards [hev] with n hn x
  rw [mollify_eq_convolution]
  refine dist_convolution_le hδ.le ?_ (mollifier_nonneg N n) (integral_mollifier N n)
    hg.aestronglyMeasurable fun y hy => (hηδ hy).le
  exact (support_mollifier_subset N n).trans (Metric.closedBall_subset_ball hn)

/-- For a continuous compactly supported `g`, `‖ρ_n ⋆ g − g‖₂ → 0`. -/
theorem tendsto_eLpNorm_mollify_sub_of_continuous {N : ℕ} {g : Pos N → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Filter.Tendsto (fun n : ℕ => eLpNorm (mollify n g - g) 2 volume) Filter.atTop (nhds 0) := by
  set K : Set (Pos N) := Metric.closedBall (0 : Pos N) 1 + tsupport g
  have hKfin : volume K < ⊤ := ((isCompact_closedBall _ _).add hgc).measure_lt_top
  have hsupp : ∀ n, Function.support (mollify n g - g) ⊆ K := fun n x hx => by
    by_contra hxK
    have h1 : mollify n g x = 0 := by
      by_contra h
      exact hxK (support_mollify_subset n g h)
    have h2 : g x = 0 := by
      by_contra h
      exact hxK ⟨0, Metric.mem_closedBall_self zero_le_one, x, subset_closure h, zero_add x⟩
    exact hx (by simp [h1, h2])
  have hmeas : ∀ n, AEStronglyMeasurable (mollify n g - g) volume := fun n =>
    ((mollify_continuous n hg.locallyIntegrable).sub hg).aestronglyMeasurable
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      eLpNorm (mollify n g - g) 2 volume
        ≤ volume K ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal δ := by
    intro δ hδ
    filter_upwards [eventually_dist_mollify_le hg hgc hδ] with n hn
    rw [← eLpNorm_restrict_eq_of_support_subset (hmeas n) (hsupp n)]
    refine (eLpNorm_le_of_ae_bound (C := δ) (hmeas n).restrict
      (ae_of_all _ fun x => ?_)).trans_eq ?_
    · rw [Pi.sub_apply, ← dist_eq_norm]
      exact hn x
    · rw [Measure.restrict_apply_univ]
  have hC : volume K ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hKfin.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε.ne'
  filter_upwards [hbound δ (by exact_mod_cast hδ0)] with n hn
  refine hn.trans ?_
  rw [ENNReal.ofReal_coe_nnreal, mul_comm]
  exact hδ.le

/-- Mollifications converge in `L²`: `‖ρ_n ⋆ f − f‖₂ → 0` as `n → ∞`, for every `f ∈ L²`. -/
theorem tendsto_eLpNorm_mollify_sub {N : ℕ} {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    Filter.Tendsto (fun n : ℕ => eLpNorm (mollify n f - f) 2 volume) Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  -- approximate `f` in `L²` by a continuous compactly supported `g`
  obtain ⟨g, hgc, hfg, hgcont, hg2⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by simp) hε3.ne'
  have hfl : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  have hgl : LocallyIntegrable g volume := hgcont.locallyIntegrable
  have hfg2 : MemLp (f - g) 2 volume := hf.sub hg2
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_mollify_sub_of_continuous hgcont hgc) (ε / 3) hε3] with n hn
  have hdecomp : mollify n f - f = mollify n (f - g) + ((mollify n g - g) + (g - f)) := by
    rw [mollify_sub n hfl hgl]
    abel
  have h1 : eLpNorm (mollify n (f - g)) 2 volume ≤ ε / 3 := (eLpNorm_mollify_le n hfg2).trans hfg
  have h3 : eLpNorm (g - f) 2 volume ≤ ε / 3 := by
    rw [eLpNorm_sub_comm]
    exact hfg
  calc eLpNorm (mollify n f - f) 2 volume
      = eLpNorm (mollify n (f - g) + ((mollify n g - g) + (g - f))) 2 volume := by rw [hdecomp]
    _ ≤ eLpNorm (mollify n (f - g)) 2 volume
          + eLpNorm ((mollify n g - g) + (g - f)) 2 volume := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm (mollify n (f - g)) 2 volume
          + (eLpNorm (mollify n g - g) 2 volume + eLpNorm (g - f) 2 volume) :=
        add_le_add le_rfl (eLpNorm_add_le one_le_two)
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add h1 (add_le_add hn h3)
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- Almost everywhere convergence along a subsequence: for `f ∈ L²` there is a strictly increasing
`φ : ℕ → ℕ` such that `(ρ_{φ(n)} ⋆ f)(x) → f(x)` as `n → ∞` for almost every `x`. -/
theorem exists_subseq_ae_tendsto_mollify {N : ℕ} {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂(volume : Measure (Pos N)),
        Filter.Tendsto (fun n => mollify (φ n) f x) Filter.atTop (nhds (f x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (tendsto_eLpNorm_mollify_sub hf)).exists_seq_tendsto_ae

/-- Convergence in `L²` implies convergence of the squared norms: if `‖u_n − v‖₂ → 0` then
`∫ |u_n|² → ∫ |v|²`. -/
theorem tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℂ} {v : α → ℂ} (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (h : Filter.Tendsto (fun n => eLpNorm (u n - v) 2 μ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ x, ‖u n x‖ ^ 2 ∂μ) Filter.atTop (nhds (∫ x, ‖v x‖ ^ 2 ∂μ)) := by
  simp only [← toReal_eLpNorm_two_sq (hu _), ← toReal_eLpNorm_two_sq hv]
  refine Filter.Tendsto.pow ?_ 2
  have hd : Filter.Tendsto (fun n => (eLpNorm (u n - v) 2 μ).toReal) Filter.atTop (nhds 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hd)
  have hfin : eLpNorm (u n - v) 2 μ ≠ ⊤ := ((hu n).sub hv).eLpNorm_ne_top
  have hun : eLpNorm (u n) 2 μ ≠ ⊤ := (hu n).eLpNorm_ne_top
  have hvn : eLpNorm v 2 μ ≠ ⊤ := hv.eLpNorm_ne_top
  have e1 : eLpNorm (u n) 2 μ ≤ eLpNorm (u n - v) 2 μ + eLpNorm v 2 μ := by
    calc eLpNorm (u n) 2 μ = eLpNorm ((u n - v) + v) 2 μ := by rw [sub_add_cancel]
      _ ≤ eLpNorm (u n - v) 2 μ + eLpNorm v 2 μ := eLpNorm_add_le one_le_two
  have e2 : eLpNorm v 2 μ ≤ eLpNorm (u n - v) 2 μ + eLpNorm (u n) 2 μ := by
    calc eLpNorm v 2 μ = eLpNorm ((v - u n) + u n) 2 μ := by rw [sub_add_cancel]
      _ ≤ eLpNorm (v - u n) 2 μ + eLpNorm (u n) 2 μ := eLpNorm_add_le one_le_two
      _ = eLpNorm (u n - v) 2 μ + eLpNorm (u n) 2 μ := by rw [eLpNorm_sub_comm]
  have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hvn⟩) e1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hun⟩) e2
  rw [ENNReal.toReal_add hfin hvn] at r1
  rw [ENNReal.toReal_add hfin hun] at r2
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- The squared `L²` norms of the mollifications converge: `∫ |ρ_n ⋆ f|² → ∫ |f|²` for
`f ∈ L²`. -/
theorem tendsto_integral_norm_mollify_sq {N : ℕ} {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    Filter.Tendsto (fun n : ℕ => ∫ x, ‖mollify n f x‖ ^ 2) Filter.atTop
      (nhds (∫ x, ‖f x‖ ^ 2)) :=
  tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (fun n => mollify_memLp n hf) hf
    (tendsto_eLpNorm_mollify_sub hf)

end D69N
