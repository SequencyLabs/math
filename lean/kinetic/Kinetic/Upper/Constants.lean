/-
Kinetic energy at prescribed density: the constants of the upper bound and the multiplier.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.Family
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The constants (`notes/proof/UPPER.md`, Section 3) and Lemma U12

All constants are given by formulas and depend on `d` only.  In the order of choice:

1. `dirs d` (`Kinetic/Upper/Family.lean`);
2. `theta1 d = min (1/8) b`, with `M₁ = famM d (theta1 d)`, `Γ₁ = famG d (theta1 d)`;
3. `constZ0 d = ‖ζ̌_*‖₁`, `constZ1 d = ‖∇ζ̌_*‖₁` for `ζ_* = cutS`; `freq0 d` is `c₀`;
4. `theta2 d = min ϑ₁ (c₀²/(40Λ))`, with `M₂`, `Γ₂`;
5. `lam d` is `λ`;
6. `firstVec d`, `setA d`, `volA d = r_A`, `modeA d = a_A`, `setE d` are `e₁`, `A`, `r_A`, `a_A`,
   `𝖤`;
7. `mulM0 d`, `mulM d` are `𝔪₀`, `𝔪`, and `constMu d` is `μ`;
8. `t0 d` with (t1) to (t5): `t0_le_constR0`, `t0_two`, `t0_three`, `t0_four`, `t0_five`;
9. `etaU d` is `η_U`.

`zetaSC r` is the Schwartz function `ζ_*(·/r)`; so `ζ = zetaSC (freq0 d)` and
`ζ₃ = zetaSC (3Λ)`.  `kerK d` is the real kernel `𝖪 = ζ̌`.

Lemma U12: (a) `mulM_nonneg`, `mulM_le_one`, `mulM_add_neg`, `mulM_eq_zero`;
(b) `norm_mulM_le_of_bound`; (c) `mem_setA_props`, `filled_inside`; (d) `add_notMem_setE`.

All lemmas that need `d ≥ 1` have the hypothesis `hd : 1 ≤ d`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Real ENNReal ContDiff InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

/-! ## Dilated cutoffs and their kernels -/

section Zeta

variable {d : ℕ}

theorem cutS_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ζ : E) : cutS (-ζ) = cutS ζ := ContDiffBump.neg _ ζ

/-- `ξ ↦ ζ_*(ξ/r)` as a Schwartz function, for `r > 0`. -/
def zetaSC (r : ℝ) : 𝓢(Pos d, ℂ) := toTest fun ξ => cutS (r⁻¹ • ξ)

theorem zetaSC_apply {r : ℝ} (hr : 0 < r) (ξ : Pos d) :
    zetaSC r ξ = (cutS (r⁻¹ • ξ) : ℂ) := by
  refine toTest_apply (contDiff_cutS.comp (contDiff_const_smul _)) ?_ ξ
  exact hasCompactSupport_cutS.comp_smul (inv_ne_zero hr.ne')

theorem zeta_eq_one {r : ℝ} (hr : 0 < r) {ξ : Pos d} (h : ‖ξ‖ ≤ r) : cutS (r⁻¹ • ξ) = 1 := by
  refine cutS_eq_one ?_
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]

theorem zeta_eq_zero {r : ℝ} (hr : 0 < r) {ξ : Pos d} (h : 2 * r ≤ ‖ξ‖) :
    cutS (r⁻¹ • ξ) = 0 := by
  refine cutS_eq_zero ?_
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, le_div_iff₀ hr]

/-- The kernel `(ζ_*(·/r))ˇ`, a Schwartz function. -/
def zetaKer (d : ℕ) (r : ℝ) : 𝓢(Pos d, ℂ) := 𝓕⁻ (zetaSC r : 𝓢(Pos d, ℂ))

/-- The kernel of a dilated cutoff: `(ζ_*(·/r))ˇ(x) = r^d ζ̌_*(r x)`. -/
theorem zetaKer_apply {r : ℝ} (hr : 0 < r) (x : Pos d) :
    zetaKer d r x = ((r ^ d : ℝ) : ℂ) * zetaKer d 1 (r • x) := by
  have key : ∀ (s : ℝ), 0 < s → ∀ y : Pos d, zetaKer d s y =
      ∫ ξ : Pos d, Complex.exp (((2 * π * inner ℝ ξ y : ℝ) : ℂ) * Complex.I) •
        (cutS (s⁻¹ • ξ) : ℂ) := fun s hs y => by
    rw [zetaKer, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp only [zetaSC_apply hs]
  rw [key r hr, key 1 one_pos]
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Pos d))
    (fun η : Pos d => Complex.exp (((2 * π * inner ℝ η (r • x) : ℝ) : ℂ) * Complex.I) •
      (cutS ((1 : ℝ)⁻¹ • η) : ℂ)) hr.le
  rw [finrank_euclideanSpace_fin, Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have e : inner ℝ (r⁻¹ • ξ) (r • x) = inner ℝ ξ x := by
    rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, inv_mul_cancel₀ hr.ne',
      one_mul]
  simp only [e, inv_one, one_smul]

/-- `Z₀ = ‖ζ̌_*‖₁`. -/
def constZ0 (d : ℕ) : ℝ := ∫ x : Pos d, ‖zetaKer d 1 x‖

/-- `Z₁ = ‖∇ζ̌_*‖₁`, with the norm of the derivative as a linear map. -/
def constZ1 (d : ℕ) : ℝ := ∫ x : Pos d, ‖fderiv ℝ (zetaKer d 1) x‖

theorem constZ1_nonneg (d : ℕ) : 0 ≤ constZ1 d := integral_nonneg fun _ => norm_nonneg _

/-- `1 = ζ_*(0) = ∫ ζ̌_* ≤ Z₀`. -/
theorem one_le_constZ0 (d : ℕ) : 1 ≤ constZ0 d := by
  have h1 : (𝓕 (zetaKer d 1) : 𝓢(Pos d, ℂ)) 0 = 1 := by
    rw [zetaKer, FourierTransform.fourier_fourierInv_eq, zetaSC_apply one_pos, smul_zero,
      cutS_eq_one (by simp), Complex.ofReal_one]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h1
  have h2 := norm_integral_le_integral_norm (μ := (volume : Measure (Pos d)))
    fun v : Pos d => Complex.exp (((-2 * π * inner ℝ v (0 : Pos d) : ℝ) : ℂ) * Complex.I) •
      zetaKer d 1 v
  rw [h1, norm_one] at h2
  refine h2.trans (le_of_eq (integral_congr_ae (.of_forall fun v => ?_)))
  simp

/-- `‖(ζ_*(·/r))ˇ‖₁ = Z₀` for every `r > 0`. -/
theorem integral_norm_zetaKer {r : ℝ} (hr : 0 < r) :
    ∫ x : Pos d, ‖zetaKer d r x‖ = constZ0 d := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Pos d))
    (fun x : Pos d => ‖zetaKer d 1 x‖) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have hp : 0 < r ^ d := pow_pos hr d
  simp only [zetaKer_apply hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  rw [integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, constZ0]

/-- `‖∇(ζ_*(·/r))ˇ‖₁ = r Z₁` for every `r > 0`. -/
theorem integral_norm_fderiv_zetaKer {r : ℝ} (hr : 0 < r) :
    ∫ x : Pos d, ‖fderiv ℝ (zetaKer d r) x‖ = r * constZ1 d := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Pos d))
    (fun x : Pos d => ‖fderiv ℝ (zetaKer d 1) x‖) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have hp : 0 < r ^ d := pow_pos hr d
  have e : ∀ x : Pos d, ‖fderiv ℝ (zetaKer d r) x‖ =
      r ^ d * (r * ‖fderiv ℝ (zetaKer d 1) (r • x)‖) := fun x => by
    have e1 : (zetaKer d r : Pos d → ℂ) = (r ^ d) • fun x => zetaKer d 1 (r • x) :=
      funext fun y => by rw [zetaKer_apply hr, Pi.smul_apply, Complex.real_smul]
    have h1 : DifferentiableAt ℝ (fun x => zetaKer d 1 (r • x)) x :=
      ((zetaKer d 1).differentiable _).comp x (differentiableAt_id.const_smul r)
    rw [e1, fderiv_const_smul h1, fderiv_comp_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hr.le]
  simp only [e]
  rw [integral_const_mul, integral_const_mul, h, mul_left_comm, ← mul_assoc (r ^ d),
    mul_inv_cancel₀ hp.ne', one_mul, constZ1]

end Zeta

/-! ## Steps 2 to 5: `ϑ₁`, `c₀`, `ϑ₂`, `λ` -/

section Choice

/-- `ϑ₁ = min(1/8, b)`. -/
def theta1 (d : ℕ) : ℝ := min (1 / 8) (potB d)

/-- `c₀ ≤ 1` with `M₁ c₀ Z₁ ≤ ν/8`. -/
def freq0 (d : ℕ) : ℝ := min 1 (nu d / (8 * (famM d (theta1 d) * constZ1 d + 1)))

/-- `ϑ₂ = min(ϑ₁, c₀²/(40Λ))`. -/
def theta2 (d : ℕ) : ℝ := min (theta1 d) (freq0 d ^ 2 / (40 * fermiLam d))

/-- `λ ≤ 1/2` with `λ M₂ c₀ Z₁ ≤ ν/8`. -/
def lam (d : ℕ) : ℝ :=
  min (1 / 2) (nu d / (8 * (famM d (theta2 d) * (freq0 d * constZ1 d) + 1)))

variable {d : ℕ}

theorem isThick_theta1 (d : ℕ) : IsThick d (theta1 d) :=
  ⟨lt_min (by norm_num) (potB_pos d), min_le_left _ _, min_le_right _ _⟩

theorem freq0_pos (hd : 1 ≤ d) : 0 < freq0 d := by
  have h1 := nu_pos hd
  have h2 := famM_nonneg d (theta1 d)
  have h3 := constZ1_nonneg d
  exact lt_min one_pos (by positivity)

theorem freq0_le_one (d : ℕ) : freq0 d ≤ 1 := min_le_left _ _

/-- The choice of `c₀`: `M₁ c₀ Z₁ ≤ ν/8`. -/
theorem famM_mul_freq0_le (hd : 1 ≤ d) :
    famM d (theta1 d) * (freq0 d * constZ1 d) ≤ nu d / 8 := by
  have h1 := nu_pos hd
  have h2 := famM_nonneg d (theta1 d)
  have h3 := constZ1_nonneg d
  have h4 : freq0 d ≤ nu d / (8 * (famM d (theta1 d) * constZ1 d + 1)) := min_le_right _ _
  have h5 : 0 ≤ famM d (theta1 d) * constZ1 d := mul_nonneg h2 h3
  calc famM d (theta1 d) * (freq0 d * constZ1 d) = freq0 d * (famM d (theta1 d) * constZ1 d) := by
        ring
    _ ≤ nu d / (8 * (famM d (theta1 d) * constZ1 d + 1)) *
          (famM d (theta1 d) * constZ1 d + 1) := by gcongr; linarith
    _ = nu d / 8 := by field_simp

theorem theta2_pos (hd : 1 ≤ d) : 0 < theta2 d := by
  have h1 := freq0_pos hd
  have h2 := fermiLam_pos d
  exact lt_min (isThick_theta1 d).pos (by positivity)

theorem theta2_le_theta1 (d : ℕ) : theta2 d ≤ theta1 d := min_le_left _ _

theorem theta2_le_freq0 (d : ℕ) : theta2 d ≤ freq0 d ^ 2 / (40 * fermiLam d) := min_le_right _ _

theorem isThick_theta2 (hd : 1 ≤ d) : IsThick d (theta2 d) :=
  ⟨theta2_pos hd, (theta2_le_theta1 d).trans (isThick_theta1 d).le_eighth,
    (theta2_le_theta1 d).trans (isThick_theta1 d).le_potB⟩

theorem lam_pos (hd : 1 ≤ d) : 0 < lam d := by
  have h1 := nu_pos hd
  have h2 := famM_nonneg d (theta2 d)
  have h3 := constZ1_nonneg d
  have h4 := freq0_pos hd
  exact lt_min (by norm_num) (by positivity)

theorem lam_le_half (d : ℕ) : lam d ≤ 1 / 2 := min_le_left _ _

/-- The choice of `λ`: `λ M₂ c₀ Z₁ ≤ ν/8`. -/
theorem lam_mul_famM_le (hd : 1 ≤ d) :
    lam d * (famM d (theta2 d) * (freq0 d * constZ1 d)) ≤ nu d / 8 := by
  have h1 := nu_pos hd
  have h4 := freq0_pos hd
  have h5 : 0 ≤ famM d (theta2 d) * (freq0 d * constZ1 d) :=
    mul_nonneg (famM_nonneg d _) (mul_nonneg h4.le (constZ1_nonneg d))
  have h6 : lam d ≤ nu d / (8 * (famM d (theta2 d) * (freq0 d * constZ1 d) + 1)) :=
    min_le_right _ _
  calc _ ≤ nu d / (8 * (famM d (theta2 d) * (freq0 d * constZ1 d) + 1)) *
          (famM d (theta2 d) * (freq0 d * constZ1 d) + 1) := by gcongr; linarith
    _ = nu d / 8 := by
      have h7 : famM d (theta2 d) * (freq0 d * constZ1 d) + 1 ≠ 0 := by positivity
      generalize famM d (theta2 d) * (freq0 d * constZ1 d) + 1 = a at h7 ⊢
      field_simp

end Choice

/-! ## The kernel `𝖪 = ζ̌` -/

section KernelK

variable {d : ℕ}

/-- `𝖪 = ζ̌`, a real Schwartz function. -/
def kerK (d : ℕ) (x : Pos d) : ℝ := (zetaKer d (freq0 d) x).re

/-- `ζ̌` is real, because `ζ` is real and even. -/
theorem ofReal_kerK (hd : 1 ≤ d) (x : Pos d) :
    (kerK d x : ℂ) = zetaKer d (freq0 d) x := by
  have h1 : zetaKer d (freq0 d) (-x) =
      conj (zetaKer d (freq0 d) x) :=
    fourierInv_neg_eq_conj (fun ξ => conj_toTest _ ξ) x
  have h2 := fourierInv_comp_neg (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) (zetaSC (freq0 d))
    (fun ξ => by rw [zetaSC_apply (freq0_pos hd), zetaSC_apply (freq0_pos hd), smul_neg,
      cutS_neg]) x
  exact Complex.conj_eq_iff_re.1 (h1.symm.trans h2.symm)

theorem continuous_kerK (d : ℕ) : Continuous (kerK d) :=
  Complex.continuous_re.comp (SchwartzMap.continuous _)

theorem integrable_kerK (d : ℕ) : Integrable (kerK d) :=
  (SchwartzMap.integrable (zetaKer d (freq0 d))).re

/-- `∫ |𝖪| = Z₀`. -/
theorem lintegral_kerK (hd : 1 ≤ d) :
    ∫⁻ x : Pos d, ‖kerK d x‖ₑ = ENNReal.ofReal (constZ0 d) := by
  rw [← integral_norm_zetaKer (freq0_pos hd), ofReal_integral_eq_lintegral_ofReal
    (SchwartzMap.integrable _).norm (.of_forall fun _ => norm_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ofReal_norm, ← ofReal_kerK hd, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- The derivative of a Schwartz function is integrable. -/
theorem integrable_fderiv_schwartz (f : 𝓢(Pos d, ℂ)) :
    Integrable (fderiv ℝ f : Pos d → Pos d →L[ℝ] ℂ) :=
  (SchwartzMap.fderivCLM ℝ (Pos d) ℂ f).integrable

/-- `∫ |𝖪(x+z) - 𝖪(x)| dx ≤ |z| c₀ Z₁`: G9 for the kernel `𝖪`. -/
theorem lintegral_kerK_diff_le (hd : 1 ≤ d) (z : Pos d) :
    ∫⁻ x : Pos d, ‖kerK d (x + z) - kerK d x‖ₑ ≤
      ‖z‖ₑ * ENNReal.ofReal (freq0 d * constZ1 d) := by
  have h1 := lintegral_diff_le ((zetaKer d (freq0 d)).smooth 1) z
  have h2 : ∫⁻ x : Pos d, ‖fderiv ℝ (zetaKer d (freq0 d)) x‖ₑ =
      ENNReal.ofReal (freq0 d * constZ1 d) := by
    rw [← integral_norm_fderiv_zetaKer (freq0_pos hd), ofReal_integral_eq_lintegral_ofReal
      (integrable_fderiv_schwartz _).norm (.of_forall fun _ => norm_nonneg _)]
    exact lintegral_congr fun x => (ofReal_norm _).symm
  rw [h2] at h1
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h1
  rw [← ofReal_kerK hd, ← ofReal_kerK hd, ← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm,
    Complex.norm_real]

/-- `ζ(p) w = 𝖪 ⋆ w` for real `w ∈ L²`. -/
theorem fourierMul_zeta_ae (hd : 1 ≤ d) {w : Pos d → ℝ} (hw : MemLp w 2) :
    fourierMul (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) (hw.ofReal.toLp (fun x => (w x : ℂ))) =ᵐ[volume]
      fun x => ((∫ y, kerK d (x - y) * w y : ℝ) : ℂ) := by
  filter_upwards [fourierMul_ae_eq_integral (zetaSC (freq0 d) : 𝓢(Pos d, ℂ))
    (hw.ofReal.toLp (fun x => (w x : ℂ)))] with x hx
  rw [hx, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hw.ofReal (K := ℂ))] with y hy
  refine (congrArg (fun c : ℂ => zetaKer d (freq0 d) (x - y) • c) hy).trans ?_
  rw [Complex.ofReal_mul, ofReal_kerK hd]
  rfl

end KernelK

/-! ## Step 6: the filled modes -/

section Filled

/-- `e₁`, the first vector of the standard basis (`0` for `d = 0`). -/
def firstVec (d : ℕ) : Pos d := if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ 1 else 0

/-- `A`, the ball of radius `ϑ₂` around `(Λ - 4ϑ₂) e₁`. -/
def setA (d : ℕ) : Set (Pos d) :=
  Metric.ball ((fermiLam d - 4 * theta2 d) • firstVec d) (theta2 d)

/-- `r_A = |A|`. -/
def volA (d : ℕ) : ℝ := volume.real (setA d)

/-- `a_A = (1_A)ˇ ∈ L²`. -/
def modeA (d : ℕ) : L2C d := symLp ((setA d).indicator fun _ => 1)

/-- `𝖤 = {h < 2ϑ₂}`; the family of thickness `ϑ₂` lives on `𝖤`. -/
def setE (d : ℕ) : Set (Pos d) := {ξ | levelH d ξ < 2 * theta2 d}

variable {d : ℕ}

theorem norm_firstVec (hd : 1 ≤ d) : ‖firstVec d‖ = 1 := by
  rw [firstVec, dite_eq_left (by omega : 0 < d)]
  simp

theorem measurableSet_setA (d : ℕ) : MeasurableSet (setA d) := Metric.isOpen_ball.measurableSet

theorem measurableSet_setE (d : ℕ) : MeasurableSet (setE d) := measurable_levelH measurableSet_Iio

theorem volume_setA_ne_top (d : ℕ) : volume (setA d) ≠ ⊤ := measure_ball_lt_top.ne

theorem volA_pos (hd : 1 ≤ d) : 0 < volA d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (theta2_pos hd)).ne' (volume_setA_ne_top d)

theorem memLp_indicator_setA (d : ℕ) :
    MemLp ((setA d).indicator fun _ => (1 : ℂ)) 2 (volume : Measure (Pos d)) :=
  memLp_indicator_const 2 (measurableSet_setA d).nullMeasurableSet 1 (Or.inr (volume_setA_ne_top d))

theorem fourier_modeA_ae (d : ℕ) :
    (𝓕 (modeA d) : L2C d) =ᵐ[volume] (setA d).indicator fun _ => 1 :=
  fourier_symLp_ae (memLp_indicator_setA d)

/-- `‖a_A‖² = r_A`. -/
theorem norm_modeA_sq (d : ℕ) : ‖modeA d‖ ^ 2 = volA d := by
  rw [modeA, norm_symLp_sq (memLp_indicator_setA d)]
  have e : (fun ξ => ‖(setA d).indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2) =
      (setA d).indicator fun _ => (1 : ℝ) := by
    funext ξ
    by_cases h : ξ ∈ setA d <;> simp [h]
  rw [e, integral_indicator_const _ (measurableSet_setA d), smul_eq_mul, mul_one, volA]

/-- The filled modes lie deep inside the Fermi sea. -/
theorem filled_inside {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e k : E)
    (he : ‖e‖ = 1) {Λ ϑ : ℝ} (hΛ : 1 ≤ Λ) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 1 / 8)
    (hk : ‖k - (Λ - 4 * ϑ) • e‖ < ϑ) : ‖k‖ ≤ Λ ∧ (‖k‖ ^ 2 - Λ ^ 2) / Λ ≤ -(2 * ϑ) := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : ‖(Λ - 4 * ϑ) • e‖ = Λ - 4 * ϑ := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖k‖ ≤ Λ - 3 * ϑ := by
    have := norm_le_norm_add_norm_sub ((Λ - 4 * ϑ) • e) k
    rw [norm_sub_rev] at this; linarith
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ hΛ0]
  have h3 : ‖k‖ ^ 2 ≤ (Λ - 3 * ϑ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith

/-- **U12 (c)**: on `A` one has `|ξ| ≤ Λ`, `ω = 1`, `𝖳 = 0`, and `A ⊆ 𝖤`.  (`h ≤ -2ϑ₂` is
`filled_inside`.) -/
theorem mem_setA_props (hd : 1 ≤ d) {ξ : Pos d} (hξ : ξ ∈ setA d) :
    ‖ξ‖ ≤ fermiLam d ∧ famOm (theta2 d) ξ = 1 ∧ famT (theta2 d) ξ = 0 ∧ ξ ∈ setE d := by
  have h0 := isThick_theta2 hd
  have h1 := filled_inside (firstVec d) ξ (norm_firstVec hd) (one_le_fermiLam d) h0.pos
    h0.le_eighth (mem_ball_iff_norm.1 hξ)
  have h2 := famOm_famT_inside h0 (ξ := ξ) h1.2
  refine ⟨h1.1, h2.1, h2.2, ?_⟩
  have h3 : levelH d ξ ≤ -(2 * theta2 d) := h1.2
  have h4 := h0.pos
  change levelH d ξ < 2 * theta2 d
  linarith

end Filled

/-! ## Step 7: the multiplier `𝔪` -/

section Multiplier

/-- `𝔪₀(ξ) = (ζ₃(ξ) - ζ(ξ)) 𝗀(8Λξ₁/c₀²)`, with `𝗀(τ) = smoothTransition((1+τ)/2)`. -/
def mulM0 (d : ℕ) (ξ : Pos d) : ℝ :=
  (cutS ((3 * fermiLam d)⁻¹ • ξ) - cutS ((freq0 d)⁻¹ • ξ)) *
    Real.smoothTransition ((1 + 8 * fermiLam d * inner ℝ (firstVec d) ξ / freq0 d ^ 2) / 2)

/-- `𝔪 = (1 - ζ₃)/2 + 𝔪₀`. -/
def mulM (d : ℕ) (ξ : Pos d) : ℝ := (1 - cutS ((3 * fermiLam d)⁻¹ • ξ)) / 2 + mulM0 d ξ

/-- `𝔪₀` as a Schwartz function. -/
def mulM0SC (d : ℕ) : 𝓢(Pos d, ℂ) := toTest (mulM0 d)

/-- `μ = 1/2 + ‖ζ̌₃‖₁/2 + ‖𝔪̌₀‖₁`. -/
def constMu (d : ℕ) : ℝ :=
  1 / 2 + (∫ x : Pos d, ‖zetaKer d (3 * fermiLam d) x‖) / 2 +
    ∫ x : Pos d, ‖(𝓕⁻ (mulM0SC d)) x‖

variable {d : ℕ}

theorem half_le_constMu (d : ℕ) : 1 / 2 ≤ constMu d := by
  have h1 : 0 ≤ ∫ x : Pos d, ‖zetaKer d (3 * fermiLam d) x‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have h2 : 0 ≤ ∫ x : Pos d, ‖(𝓕⁻ (mulM0SC d)) x‖ := integral_nonneg fun _ => norm_nonneg _
  unfold constMu
  linarith

/-- `𝗀(τ) + 𝗀(-τ) = 1`. -/
theorem smoothTransition_add (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have h := Real.smoothTransition.pos_denom x
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self h.ne']

theorem three_fermiLam_pos (d : ℕ) : 0 < 3 * fermiLam d := by
  have := fermiLam_pos d
  positivity

theorem contDiff_mulM0 (d : ℕ) : ContDiff ℝ ∞ (mulM0 d) := by
  refine ((contDiff_cutS.comp (contDiff_const_smul _)).sub
    (contDiff_cutS.comp (contDiff_const_smul _))).mul
      (Real.smoothTransition.contDiff.comp ?_)
  have h : ContDiff ℝ ∞ fun ξ : Pos d => inner ℝ (firstVec d) ξ :=
    (innerSL ℝ (firstVec d)).contDiff
  exact (contDiff_const.add ((contDiff_const.mul h).div_const _)).div_const _

theorem hasCompactSupport_mulM0 (hd : 1 ≤ d) : HasCompactSupport (mulM0 d) :=
  ((hasCompactSupport_cutS.comp_smul (inv_ne_zero (three_fermiLam_pos d).ne')).sub
    (hasCompactSupport_cutS.comp_smul (inv_ne_zero (freq0_pos hd).ne'))).mul_right

theorem mulM0SC_apply (hd : 1 ≤ d) (ξ : Pos d) : mulM0SC d ξ = (mulM0 d ξ : ℂ) :=
  toTest_apply (contDiff_mulM0 d) (hasCompactSupport_mulM0 hd) ξ

/-- **U12 (a)**: `𝔪₀(ξ) + 𝔪₀(-ξ) = ζ₃(ξ) - ζ(ξ)`. -/
theorem mulM0_add_neg (d : ℕ) (ξ : Pos d) : mulM0 d ξ + mulM0 d (-ξ) =
    cutS ((3 * fermiLam d)⁻¹ • ξ) - cutS ((freq0 d)⁻¹ • ξ) := by
  have h := smoothTransition_add
    ((1 + 8 * fermiLam d * inner ℝ (firstVec d) ξ / freq0 d ^ 2) / 2)
  have e : 1 - (1 + 8 * fermiLam d * inner ℝ (firstVec d) ξ / freq0 d ^ 2) / 2 =
      (1 + 8 * fermiLam d * inner ℝ (firstVec d) (-ξ) / freq0 d ^ 2) / 2 := by
    rw [inner_neg_right]; ring
  rw [e] at h
  simp only [mulM0, smul_neg, cutS_neg]
  rw [← mul_add, h, mul_one]

/-- **U12 (a)**: `𝔪(ξ) + 𝔪(-ξ) = 1 - ζ(ξ)`. -/
theorem mulM_add_neg (d : ℕ) (ξ : Pos d) :
    mulM d ξ + mulM d (-ξ) = 1 - cutS ((freq0 d)⁻¹ • ξ) := by
  have h := mulM0_add_neg d ξ
  simp only [mulM, smul_neg, cutS_neg]
  linarith

/-- `ζ ≤ ζ₃`, since `ζ₃ = 1` where `ζ ≠ 0`. -/
theorem zeta_le_zeta3 (hd : 1 ≤ d) (ξ : Pos d) :
    cutS ((freq0 d)⁻¹ • ξ) ≤ cutS ((3 * fermiLam d)⁻¹ • ξ) := by
  have h1 := one_le_fermiLam d
  have h2 := freq0_le_one d
  rcases le_or_gt ‖ξ‖ (3 * fermiLam d) with h | h
  · rw [zeta_eq_one (three_fermiLam_pos d) h]
    exact cutS_le_one _
  · rw [zeta_eq_zero (freq0_pos hd) (by linarith)]
    exact cutS_nonneg _

theorem mulM0_nonneg (hd : 1 ≤ d) (ξ : Pos d) : 0 ≤ mulM0 d ξ :=
  mul_nonneg (sub_nonneg.2 (zeta_le_zeta3 hd ξ)) (Real.smoothTransition.nonneg _)

/-- **U12 (a)**: `0 ≤ 𝔪`. -/
theorem mulM_nonneg (hd : 1 ≤ d) (ξ : Pos d) : 0 ≤ mulM d ξ := by
  have h1 := mulM0_nonneg hd ξ
  have h2 := cutS_le_one ((3 * fermiLam d)⁻¹ • ξ)
  unfold mulM
  linarith

/-- **U12 (a)**: `𝔪 ≤ 1`. -/
theorem mulM_le_one (hd : 1 ≤ d) (ξ : Pos d) : mulM d ξ ≤ 1 := by
  have h1 := mulM_nonneg hd (-ξ)
  have h2 := mulM_add_neg d ξ
  have h3 := cutS_nonneg ((freq0 d)⁻¹ • ξ)
  linarith

/-- **U12 (a)**: `𝔪 = 0` on `|ξ| ≤ c₀`. -/
theorem mulM_eq_zero (hd : 1 ≤ d) {ξ : Pos d} (h : ‖ξ‖ ≤ freq0 d) : mulM d ξ = 0 := by
  have h1 := one_le_fermiLam d
  have h2 := freq0_le_one d
  rw [mulM, mulM0, zeta_eq_one (freq0_pos hd) h, zeta_eq_one (three_fermiLam_pos d) (by linarith)]
  ring

theorem continuous_mulM (d : ℕ) : Continuous (mulM d) :=
  ((continuous_const.sub (contDiff_cutS.continuous.comp (continuous_const_smul _))).div_const _).add
    (contDiff_mulM0 d).continuous

theorem memLp_top_mulM (hd : 1 ≤ d) :
    MemLp (fun ξ => (mulM d ξ : ℂ)) ∞ (volume : Measure (Pos d)) :=
  memLp_top_ofReal (continuous_mulM d).measurable (C := 1) fun ξ => by
    rw [abs_of_nonneg (mulM_nonneg hd ξ)]
    exact mulM_le_one hd ξ

/-- `𝔪(p) = ½ - ½ ζ₃(p) + 𝔪₀(p)`. -/
theorem fourierMul_mulM (hd : 1 ≤ d) (w : L2C d) :
    fourierMul (fun ξ => (mulM d ξ : ℂ)) w = (1 / 2 : ℂ) • w -
      (1 / 2 : ℂ) • fourierMul (zetaSC (3 * fermiLam d) : 𝓢(Pos d, ℂ)) w +
        fourierMul (mulM0SC d) w := by
  have h3 := memLp_top_schwartz (zetaSC (3 * fermiLam d) : 𝓢(Pos d, ℂ))
  have h0 := memLp_top_schwartz (mulM0SC d)
  have hc : MemLp (fun _ : Pos d => (1 / 2 : ℂ)) ∞ volume := memLp_top_const _
  have h3' : MemLp (fun ξ => (1 / 2 : ℂ) * zetaSC (3 * fermiLam d) ξ) ∞
      (volume : Measure (Pos d)) := h3.const_mul _
  have e : (fun ξ => (mulM d ξ : ℂ)) =
      fun ξ => ((1 / 2 : ℂ) - 1 / 2 * zetaSC (3 * fermiLam d) ξ) + mulM0SC d ξ :=
    funext fun ξ => by
      rw [zetaSC_apply (three_fermiLam_pos d), mulM0SC_apply hd, mulM]
      push_cast
      ring
  have h4 : MemLp (fun ξ => (1 / 2 : ℂ) - 1 / 2 * zetaSC (3 * fermiLam d) ξ) ∞
      (volume : Measure (Pos d)) := hc.sub h3'
  rw [e, fourierMul_add h4 h0, fourierMul_sub hc h3', fourierMul_const,
    fourierMul_const_mul]
  rfl

/-- **U12 (b)**: `|𝔪(p) w| ≤ μ t` if `|w| ≤ t`. -/
theorem norm_mulM_le_of_bound (hd : 1 ≤ d) (w : L2C d) {t : ℝ} (hw : ∀ᵐ x, ‖w x‖ ≤ t) :
    ∀ᵐ x, ‖fourierMul (fun ξ => (mulM d ξ : ℂ)) w x‖ ≤ constMu d * t := by
  rw [fourierMul_mulM hd]
  filter_upwards [hw, norm_fourierMul_le_of_bound (zetaSC (3 * fermiLam d) : 𝓢(Pos d, ℂ)) w hw,
    norm_fourierMul_le_of_bound (mulM0SC d) w hw,
    Lp.coeFn_add ((1 / 2 : ℂ) • w -
      (1 / 2 : ℂ) • fourierMul (zetaSC (3 * fermiLam d) : 𝓢(Pos d, ℂ)) w)
        (fourierMul (mulM0SC d) w),
    Lp.coeFn_sub ((1 / 2 : ℂ) • w)
      ((1 / 2 : ℂ) • fourierMul (zetaSC (3 * fermiLam d) : 𝓢(Pos d, ℂ)) w),
    Lp.coeFn_smul (1 / 2 : ℂ) w,
    Lp.coeFn_smul (1 / 2 : ℂ) (fourierMul (zetaSC (3 * fermiLam d) : 𝓢(Pos d, ℂ)) w)]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h4, Pi.add_apply, h5, Pi.sub_apply, h6, h7, Pi.smul_apply, Pi.smul_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) h3).trans ?_)
  rw [norm_smul, norm_smul]
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e, constMu]
  change _ ≤ (∫ x : Pos d, ‖zetaKer d (3 * fermiLam d) x‖) * t at h2
  linarith

/-- The separation in units with Fermi radius `1`. -/
theorem separation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e k ξ : E)
    (he : ‖e‖ = 1) {c η : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hη0 : 0 < η) (hη : η ≤ c ^ 2 / 40)
    (hk : ‖k - (1 - 4 * η) • e‖ < η)
    (hξ : 3 ≤ ‖ξ‖ ∨ (c < ‖ξ‖ ∧ ‖ξ‖ ≤ 3 ∧ -(c ^ 2 / 8) ≤ inner ℝ e ξ)) :
    2 * η ≤ ‖k + ξ‖ ^ 2 - 1 := by
  have hη1 : η ≤ 1 / 40 := by nlinarith
  have h1 : ‖(1 - 4 * η) • e‖ = 1 - 4 * η := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
  have hku : ‖k‖ ≤ 1 - 3 * η := by
    have := norm_le_norm_add_norm_sub ((1 - 4 * η) • e) k
    rw [norm_sub_rev] at this; linarith
  have hkl : 1 - 5 * η ≤ ‖k‖ := by
    have := norm_le_norm_add_norm_sub k ((1 - 4 * η) • e)
    linarith
  rcases hξ with h | ⟨h2, h3, h4⟩
  · have h5 : 2 ≤ ‖k + ξ‖ := by
      have := norm_sub_le (k + ξ) k
      rw [add_sub_cancel_left] at this
      linarith
    nlinarith
  · have h5 : inner ℝ k ξ = (1 - 4 * η) * inner ℝ e ξ + inner ℝ (k - (1 - 4 * η) • e) ξ := by
      rw [inner_sub_left, inner_smul_left]; simp
    have h6 : |inner ℝ (k - (1 - 4 * η) • e) ξ| ≤ η * 3 :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h7 := (abs_le.1 h6).1
    have h8 : -(c ^ 2 / 8) ≤ (1 - 4 * η) * inner ℝ e ξ := by
      rcases le_total 0 (inner ℝ e ξ) with h9 | h9
      · have : 0 ≤ (1 - 4 * η) * inner ℝ e ξ := mul_nonneg (by linarith) h9
        nlinarith
      · nlinarith
    rw [@norm_add_sq_real]
    have h9 : c ^ 2 ≤ ‖ξ‖ ^ 2 := by gcongr
    have h10 : (1 - 5 * η) ^ 2 ≤ ‖k‖ ^ 2 := pow_le_pow_left₀ (by linarith) hkl 2
    nlinarith

/-- **Separation of the filled modes**, Fermi radius `Λ`, thickness `ϑ`. -/
theorem separation_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e k ξ : E)
    (he : ‖e‖ = 1) {Λ c ϑ : ℝ} (hΛ : 1 ≤ Λ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hϑ0 : 0 < ϑ)
    (hϑ : ϑ ≤ c ^ 2 / (40 * Λ)) (hk : ‖k - (Λ - 4 * ϑ) • e‖ < ϑ)
    (hξ : 3 * Λ ≤ ‖ξ‖ ∨ (c < ‖ξ‖ ∧ ‖ξ‖ ≤ 3 * Λ ∧ -(c ^ 2 / (8 * Λ)) ≤ inner ℝ e ξ)) :
    2 * ϑ ≤ (‖k + ξ‖ ^ 2 - Λ ^ 2) / Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hn : ∀ v : E, ‖Λ⁻¹ • v‖ = ‖v‖ / Λ := fun v => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hΛ0.le]; ring
  have h1 : Λ⁻¹ • k - (1 - 4 * (ϑ / Λ)) • e = Λ⁻¹ • (k - (Λ - 4 * ϑ) • e) := by
    rw [smul_sub, smul_smul]; congr 2; field_simp
  have h := separation e (Λ⁻¹ • k) (Λ⁻¹ • ξ) he (c := c / Λ) (η := ϑ / Λ) (by positivity)
    ((div_le_one hΛ0).2 (hc1.trans hΛ)) (by positivity) ?_ ?_ ?_
  · rw [← smul_add, hn] at h
    rw [le_div_iff₀ hΛ0]
    have e1 : (‖k + ξ‖ / Λ) ^ 2 - 1 = (‖k + ξ‖ ^ 2 - Λ ^ 2) / Λ ^ 2 := by field_simp
    rw [e1, le_div_iff₀ (by positivity)] at h
    calc 2 * ϑ * Λ = 2 * (ϑ / Λ) * Λ ^ 2 := by field_simp
      _ ≤ _ := h
  · rw [div_le_iff₀ hΛ0]
    refine hϑ.trans (le_of_eq ?_); field_simp
  · rw [h1, hn]; gcongr
  · rw [hn, inner_smul_right]
    rcases hξ with h | ⟨h2, h3, h4⟩
    · left; rw [le_div_iff₀ hΛ0]; exact h
    · right
      refine ⟨by gcongr, (div_le_iff₀ hΛ0).2 h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hΛ0).le
      refine le_trans (le_of_eq ?_) h5
      field_simp

/-- **U12 (d)**: if `k ∈ A` and `𝔪(ξ) ≠ 0`, then `k + ξ ∉ 𝖤`. -/
theorem add_notMem_setE (hd : 1 ≤ d) {k ξ : Pos d} (hk : k ∈ setA d) (hξ : mulM d ξ ≠ 0) :
    k + ξ ∉ setE d := by
  have h0 := freq0_pos hd
  have hΛ := fermiLam_pos d
  have h : 2 * theta2 d ≤ (‖k + ξ‖ ^ 2 - fermiLam d ^ 2) / fermiLam d := by
    refine separation_scaled (firstVec d) k ξ (norm_firstVec hd) (one_le_fermiLam d) h0
      (freq0_le_one d) (theta2_pos hd) (theta2_le_freq0 d) (mem_ball_iff_norm.1 hk) ?_
    rcases le_or_gt (3 * fermiLam d) ‖ξ‖ with h1 | h1
    · exact Or.inl h1
    refine Or.inr ⟨lt_of_not_ge fun h2 => hξ (mulM_eq_zero hd h2), h1.le, ?_⟩
    by_contra h2
    rw [not_le] at h2
    refine hξ ?_
    rw [mulM, mulM0, zeta_eq_one (three_fermiLam_pos d) h1.le,
      Real.smoothTransition.zero_of_nonpos, mul_zero, sub_self, zero_div, add_zero]
    have h3 : 8 * fermiLam d * inner ℝ (firstVec d) ξ ≤ -(freq0 d ^ 2) := by
      calc 8 * fermiLam d * inner ℝ (firstVec d) ξ ≤
            8 * fermiLam d * -(freq0 d ^ 2 / (8 * fermiLam d)) := by gcongr
        _ = _ := by field_simp
    have h4 : 8 * fermiLam d * inner ℝ (firstVec d) ξ / freq0 d ^ 2 ≤ -1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  exact not_lt.2 h

end Multiplier

/-! ## Step 8: `t₀` -/

section Smallness

/-- `P = 2(Γ₁+Γ₂) W₀² Z₀ ν⁻² + 8μ/(λ r_A)`. -/
def smallP (d : ℕ) : ℝ :=
  2 * (famG d (theta1 d) + famG d (theta2 d)) * constW0 d ^ 2 * constZ0 d * (nu d)⁻¹ ^ 2 +
    8 * constMu d / (lam d * volA d)

/-- `Q = (Γ₁+Γ₂) W₀² Z₀² ν⁻² + (13/4) μ²/(λ r_A)`. -/
def smallQ (d : ℕ) : ℝ :=
  (famG d (theta1 d) + famG d (theta2 d)) * constW0 d ^ 2 * constZ0 d ^ 2 * (nu d)⁻¹ ^ 2 +
    13 / 4 * constMu d ^ 2 / (lam d * volA d)

/-- `t₀`, the bound of the data of the fixed point problem. -/
def t0 (d : ℕ) : ℝ :=
  min (min (constR0 d) (nu d * theta2 d / constZ0 d))
    (min (lam d * volA d / (2 * constMu d)) (4 * (smallP d + smallQ d + 1))⁻¹)

variable {d : ℕ}

theorem constMu_pos (d : ℕ) : 0 < constMu d := lt_of_lt_of_le (by norm_num) (half_le_constMu d)

theorem constZ0_pos (d : ℕ) : 0 < constZ0 d := one_pos.trans_le (one_le_constZ0 d)

theorem smallP_nonneg (hd : 1 ≤ d) : 0 ≤ smallP d := by
  have h1 := famG_nonneg d (theta1 d)
  have h2 := famG_nonneg d (theta2 d)
  have h3 := constZ0_pos d
  have h4 := constMu_pos d
  have h5 := lam_pos hd
  have h6 := volA_pos hd
  unfold smallP
  positivity

theorem smallQ_nonneg (hd : 1 ≤ d) : 0 ≤ smallQ d := by
  have h1 := famG_nonneg d (theta1 d)
  have h2 := famG_nonneg d (theta2 d)
  have h3 := constZ0_pos d
  have h4 := constMu_pos d
  have h5 := lam_pos hd
  have h6 := volA_pos hd
  unfold smallQ
  positivity

theorem t0_pos (hd : 1 ≤ d) : 0 < t0 d := by
  have h1 := constR0_pos d
  have h2 := nu_pos hd
  have h3 := theta2_pos hd
  have h4 := constZ0_pos d
  have h5 := lam_pos hd
  have h6 := volA_pos hd
  have h7 := constMu_pos d
  have h8 := smallP_nonneg hd
  have h9 := smallQ_nonneg hd
  exact lt_min (lt_min h1 (by positivity)) (lt_min (by positivity) (by positivity))

/-- **(t1)**. -/
theorem t0_le_constR0 (d : ℕ) : t0 d ≤ constR0 d := (min_le_left _ _).trans (min_le_left _ _)

/-- **(t2)**: `ν⁻¹ Z₀ t₀ ≤ ϑ₂`. -/
theorem t0_two (hd : 1 ≤ d) : (nu d)⁻¹ * (constZ0 d * t0 d) ≤ theta2 d := by
  have h1 := nu_pos hd
  have h2 := constZ0_pos d
  have h : t0 d ≤ nu d * theta2 d / constZ0 d := (min_le_left _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ h2] at h
  rw [inv_mul_le_iff₀ h1]
  linarith

/-- **(t3)**: `μ t₀/(λ r_A) ≤ 1/2`. -/
theorem t0_three (hd : 1 ≤ d) : constMu d * t0 d / (lam d * volA d) ≤ 1 / 2 := by
  have h1 := mul_pos (lam_pos hd) (volA_pos hd)
  have h2 := constMu_pos d
  have h : t0 d ≤ lam d * volA d / (2 * constMu d) := (min_le_right _ _).trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ h1]
  linarith

theorem small_mul_t0_le (hd : 1 ≤ d) : (smallP d + smallQ d + 1) * t0 d ≤ 1 / 4 := by
  have h8 := smallP_nonneg hd
  have h9 := smallQ_nonneg hd
  have h : t0 d ≤ (4 * (smallP d + smallQ d + 1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  calc _ ≤ (smallP d + smallQ d + 1) * (4 * (smallP d + smallQ d + 1))⁻¹ := by gcongr
    _ = 1 / 4 := by field_simp

/-- **(t4)**: `P t₀ ≤ 1/4`. -/
theorem t0_four (hd : 1 ≤ d) : smallP d * t0 d ≤ 1 / 4 := by
  have h1 := smallQ_nonneg hd
  have h2 := t0_pos hd
  have h3 := small_mul_t0_le hd
  nlinarith

/-- **(t5)**: `Q t₀ ≤ 1/4`. -/
theorem t0_five (hd : 1 ≤ d) : smallQ d * t0 d ≤ 1 / 4 := by
  have h1 := smallP_nonneg hd
  have h2 := t0_pos hd
  have h3 := small_mul_t0_le hd
  nlinarith

/-! ## Step 9: the ratio of the layers -/

/-- `η_U = (1 + t₀/(2R₀))^{1/2} > 1`. -/
def etaU (d : ℕ) : ℝ := √(1 + t0 d / (2 * constR0 d))

theorem one_lt_etaU (hd : 1 ≤ d) : 1 < etaU d := by
  have h1 := t0_pos hd
  have h2 := constR0_pos d
  rw [etaU, Real.lt_sqrt zero_le_one, one_pow]
  have : 0 < t0 d / (2 * constR0 d) := by positivity
  linarith

/-- `R₀ (η² - 1) = t₀/2`. -/
theorem constR0_mul_etaU (hd : 1 ≤ d) : constR0 d * (etaU d ^ 2 - 1) = t0 d / 2 := by
  have h1 := t0_pos hd
  have h2 := constR0_pos d
  rw [etaU, Real.sq_sqrt (by positivity)]
  field_simp
  ring

end Smallness

end Kinetic
