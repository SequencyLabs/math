/-
Kinetic energy at prescribed density: the trial field and the remainder of its density.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.Filled

/-!
# The trial field (`notes/proof/UPPER.md`, (E6) and Lemma U16)

`InBall w` says `w ∈ L²(ℝ^d; ℝ)` and `|w| ≤ t₀` almost everywhere: the set `𝒲`.

* `uOf w x = ν⁻¹ ∫ 𝖪(x - y) w(y) dy` is `u_w`, a function defined at every point.
* `zClass w = (λ r_A)⁻¹ 𝔪(p) w ∈ L²`, and `zOf w` is its representative cut off at the value
  `boundZ d = μ t₀/(λ r_A) ≤ 1/2`: this is `z_w`.
* `trialField w` is the mixture, with weights `1 - λ`, `λ`, of the field of the family `ϑ₁` at `u_w`
  and of the corrected field at `(u_w, z_w)`.
* `linN ϑ u x = ∫ ℓ^ϑ(z) (u(x+z) - u(x)) dz`, and `nonlinN w` is the remainder
  `𝒩(w)` of the density, which contains the linear terms `linN`.

Lemma U16: (a) `measurable_nonlinN`, `nonlinN_congr`; (b) `fieldDens_trialField_ae`;
(c) `eLpNorm_nonlinN_sub_le`; (d) `nonlinN_zero`, `abs_nonlinN_le`, `InBall.nonlinN`;
(e) `nonlinN_shift`.

`L²` norms of functions are `eLpNorm f 2 volume ∈ [0,∞]`; no membership in `L²` is assumed there.
(In this version of Mathlib `eLpNorm f p μ = ∞` if `f` is not almost everywhere strongly measurable,
so each bound contains the measurability of the function on its left side.)
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Real ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

variable {d : ℕ}

/-! ## Norms in `L²` -/

/-- `‖f‖² = ∫ |f|²`. -/
theorem eLpNorm_two_sq {F : Type*} [NormedAddCommGroup F] {f : Pos d → F}
    (hf : AEStronglyMeasurable f) : eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- From squares to norms. -/
theorem eLpNorm_le_of_sq_le {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
    {f : Pos d → F} {g : Pos d → F'} (hf : AEStronglyMeasurable f)
    (hg : AEStronglyMeasurable g) {c : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ c ^ 2 * ∫⁻ x, ‖g x‖ₑ ^ 2) :
    eLpNorm f 2 volume ≤ c * eLpNorm g 2 volume := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq hf, eLpNorm_two_sq hg]
  exact h

theorem eLpNorm_ofReal {f : Pos d → ℝ} (hf : AEStronglyMeasurable f) :
    eLpNorm (fun x => (f x : ℂ)) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (.of_forall fun _ => Complex.norm_real _)

/-- The class of the complex function `w`. -/
theorem toLp_ofReal_ae {w : Pos d → ℝ} (h : MemLp w 2) :
    (h.ofReal.toLp (fun x => (w x : ℂ)) : L2C d) =ᵐ[volume] fun x => (w x : ℂ) :=
  MemLp.coeFn_toLp _

/-- The norm of the class of the complex function `w - w'`. -/
theorem enorm_toLp_ofReal_sub {w w' : Pos d → ℝ} (h : MemLp w 2) (h' : MemLp w' 2) :
    ‖(h.ofReal.toLp (fun x => (w x : ℂ)) : L2C d) -
        (h'.ofReal.toLp (fun x => (w' x : ℂ)) : L2C d)‖ₑ =
      eLpNorm (fun x => w x - w' x) 2 volume := by
  rw [Lp.eNorm_def, ← eLpNorm_ofReal (f := fun x => w x - w' x)
    (h.aestronglyMeasurable.sub h'.aestronglyMeasurable)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (h.ofReal.toLp (fun x => (w x : ℂ)) : L2C d)
    (h'.ofReal.toLp (fun x => (w' x : ℂ))), toLp_ofReal_ae h, toLp_ofReal_ae h'] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Complex.ofReal_sub]

/-! ## The functions `u_w` and `z_w` -/

/-- `w ∈ L²(ℝ^d; ℝ)` with `|w| ≤ t₀` almost everywhere. -/
structure InBall (w : Pos d → ℝ) : Prop where
  memLp : MemLp w 2
  bound : ∀ᵐ x, |w x| ≤ t0 d

/-- `u_w(x) = ν⁻¹ ∫ 𝖪(x - y) w(y) dy`. -/
def uOf (w : Pos d → ℝ) (x : Pos d) : ℝ := (nu d)⁻¹ * ∫ y, kerK d (x - y) * w y

open Classical in
/-- `(λ r_A)⁻¹ 𝔪(p) w`, as an element of `L²`; `0` if `w` is not in `L²`. -/
def zClass (w : Pos d → ℝ) : L2C d :=
  if h : MemLp w 2 then (((lam d * volA d)⁻¹ : ℝ) : ℂ) •
    fourierMul (fun ξ => (mulM d ξ : ℂ)) (h.ofReal.toLp fun x => (w x : ℂ)) else 0

/-- `Z = μ t₀/(λ r_A)`, the bound of `z_w`. -/
def boundZ (d : ℕ) : ℝ := constMu d * t0 d / (lam d * volA d)

/-- `z_w`: the representative of `(λ r_A)⁻¹ 𝔪(p) w` that is `0` where its modulus exceeds `Z`. -/
def zOf (w : Pos d → ℝ) (x : Pos d) : ℂ := if ‖zClass w x‖ ≤ boundZ d then zClass w x else 0

theorem boundZ_nonneg (hd : 1 ≤ d) : 0 ≤ boundZ d := by
  have h1 := constMu_pos d
  have h2 := t0_pos hd
  have h3 := lam_pos hd
  have h4 := volA_pos hd
  unfold boundZ
  positivity

theorem boundZ_le_half (hd : 1 ≤ d) : boundZ d ≤ 1 / 2 := t0_three hd

theorem InBall.zero (hd : 1 ≤ d) : InBall (fun _ : Pos d => (0 : ℝ)) :=
  ⟨MemLp.zero', .of_forall fun _ => by simpa using (t0_pos hd).le⟩

theorem InBall.congr {w w' : Pos d → ℝ} (h : InBall w) (he : w =ᵐ[volume] w') : InBall w' := by
  refine ⟨(memLp_congr_ae he).1 h.memLp, ?_⟩
  filter_upwards [h.bound, he] with x h1 h2
  rwa [← h2]

theorem InBall.shift {w : Pos d → ℝ} (h : InBall w) (a : Pos d) : InBall fun x => w (x + a) := by
  have mp := measurePreserving_add_right (volume : Measure (Pos d)) a
  exact ⟨h.memLp.comp_measurePreserving mp, mp.quasiMeasurePreserving.ae h.bound⟩

section

variable {w w' : Pos d → ℝ}

theorem uOf_congr (h : w =ᵐ[volume] w') : uOf w = uOf w' := by
  funext x
  rw [uOf, uOf]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem zClass_congr (h : w =ᵐ[volume] w') : zClass w = zClass w' := by
  unfold zClass
  by_cases h1 : MemLp w 2
  · have h2 : MemLp w' 2 := (memLp_congr_ae h).1 h1
    rw [dite_eq_left h1, dite_eq_left h2]
    congr 2
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [h] with x hx
    rw [hx]
  · rw [dite_eq_right h1, dite_eq_right (mt (memLp_congr_ae h).2 h1)]

theorem zOf_congr (h : w =ᵐ[volume] w') : zOf w = zOf w' := by
  funext x
  rw [zOf, zOf, zClass_congr h]

theorem uOf_zero : uOf (fun _ : Pos d => (0 : ℝ)) = fun _ => 0 := by
  funext x
  simp [uOf]

theorem uOf_shift (w : Pos d → ℝ) (a x : Pos d) : uOf (fun y => w (y + a)) x = uOf w (x + a) := by
  have h := integral_add_right_eq_self (μ := volume) (fun y => kerK d (x + a - y) * w y) a
  simp only [add_sub_add_right_eq_sub] at h
  rw [uOf, uOf, h]

/-- `u_w` is continuous. -/
theorem continuous_uOf (hw : MemLp w 2) : Continuous (uOf w) := by
  have hm : ∀ ξ, conj ((zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) ξ) = zetaSC (freq0 d) ξ := fun ξ =>
    conj_toTest _ ξ
  set W : L2C d := hw.ofReal.toLp fun x => (w x : ℂ) with hW
  have hWa : W =ᵐ[volume] fun x => (w x : ℂ) := toLp_ofReal_ae hw
  have e : uOf w = fun x => (nu d)⁻¹ *
      (⟪shift x (checkLp (zetaSC (freq0 d) : 𝓢(Pos d, ℂ))), W⟫_ℂ).re := by
    funext x
    have hi : Integrable fun y => zetaKer d (freq0 d) (x - y) * (w y : ℂ) :=
      (((zetaKer d (freq0 d)).memLp 2 two_ne_zero volume).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul hw.ofReal
    rw [uOf, inner_shift_checkLp hm]
    congr 1
    have h1 : ∫ y, zetaKer d (freq0 d) (x - y) * W y =
        ∫ y, zetaKer d (freq0 d) (x - y) * (w y : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hWa] with y hy
      rw [hy]
    change _ = (∫ y, zetaKer d (freq0 d) (x - y) * W y).re
    rw [h1, ← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [kerK]
  rw [e]
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_inner_shift _ _))

/-- `|u_w| ≤ ν⁻¹ Z₀ t₀` at every point. -/
theorem abs_uOf_le (hd : 1 ≤ d) (hw : InBall w) (x : Pos d) :
    |uOf w x| ≤ (nu d)⁻¹ * (constZ0 d * t0 d) := by
  have h1 := inv_pos.2 (nu_pos hd)
  have h2 : ∫ y : Pos d, |kerK d y| = constZ0 d := by
    have h := lintegral_kerK hd
    have h3 := ofReal_integral_eq_lintegral_ofReal (integrable_kerK d).abs
      (.of_forall fun y => abs_nonneg _)
    simp_rw [← Real.norm_eq_abs, ofReal_norm] at h3
    rw [h, ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)
      (constZ0_pos d).le] at h3
    exact h3
  have h3 : ∫ y, |kerK d (x - y)| * t0 d = constZ0 d * t0 d := by
    rw [integral_mul_const, integral_sub_left_eq_self (fun y => |kerK d y|) volume x, h2]
  rw [uOf, abs_mul, abs_of_pos h1, ← h3]
  refine mul_le_mul_of_nonneg_left ?_ h1.le
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((integrable_kerK d).comp_sub_left x).abs.mul_const _) ?_
  filter_upwards [hw.bound] with y hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- `|u_w| ≤ ϑ₂` at every point, by (t2). -/
theorem abs_uOf_le_theta2 (hd : 1 ≤ d) (hw : InBall w) (x : Pos d) : |uOf w x| ≤ theta2 d :=
  (abs_uOf_le hd hw x).trans (t0_two hd)

/-- `ν u_w = ζ(p) w`. -/
theorem nu_mul_uOf_ae (hd : 1 ≤ d) (hw : MemLp w 2) :
    (fun x => ((nu d * uOf w x : ℝ) : ℂ)) =ᵐ[volume]
      fourierMul (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) (hw.ofReal.toLp fun x => (w x : ℂ)) := by
  filter_upwards [fourierMul_zeta_ae hd hw] with x hx
  rw [hx, uOf, mul_inv_cancel_left₀ (nu_pos hd).ne']

/-- `‖u_w - u_{w'}‖ ≤ ν⁻¹ ‖w - w'‖`, since `0 ≤ ζ ≤ 1`. -/
theorem eLpNorm_uOf_sub_le (hd : 1 ≤ d) (hw : MemLp w 2) (hw' : MemLp w' 2) :
    eLpNorm (fun x => uOf w x - uOf w' x) 2 volume ≤
      ENNReal.ofReal (nu d)⁻¹ * eLpNorm (fun x => w x - w' x) 2 volume := by
  have h1 : 0 ≤ (nu d)⁻¹ := (inv_pos.2 (nu_pos hd)).le
  set W : L2C d := hw.ofReal.toLp fun x => (w x : ℂ) with hW
  set W' : L2C d := hw'.ofReal.toLp fun x => (w' x : ℂ) with hW'
  set F : L2C d := (((nu d)⁻¹ : ℝ) : ℂ) • fourierMul (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) (W - W')
    with hF
  have e1 : (fun x => ((uOf w x - uOf w' x : ℝ) : ℂ)) =ᵐ[volume] F := by
    filter_upwards [nu_mul_uOf_ae hd hw, nu_mul_uOf_ae hd hw',
      Lp.coeFn_smul (((nu d)⁻¹ : ℝ) : ℂ)
        (fourierMul (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) (W - W')),
      Lp.coeFn_sub (fourierMul (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) W)
        (fourierMul (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) W')] with x h2 h3 h4 h5
    rw [h4, Pi.smul_apply, map_sub, h5, Pi.sub_apply, ← h2, ← h3, smul_eq_mul]
    have h6 : (nu d : ℂ) ≠ 0 := by exact_mod_cast (nu_pos hd).ne'
    push_cast
    field_simp
  have e2 : eLpNorm (fun x => uOf w x - uOf w' x) 2 volume =
      eLpNorm (fun x => ((uOf w x - uOf w' x : ℝ) : ℂ)) 2 volume :=
    (eLpNorm_ofReal ((continuous_uOf hw).sub (continuous_uOf hw')).aestronglyMeasurable).symm
  have h2 : ‖(fourierMul (zetaSC (freq0 d) : 𝓢(Pos d, ℂ)) : L2C d →L[ℂ] L2C d)‖ ≤ 1 := by
    refine norm_fourierMul_le zero_le_one (.of_forall fun ξ => ?_)
    rw [zetaSC_apply (freq0_pos hd), Complex.norm_real, Real.norm_of_nonneg (cutS_nonneg _)]
    exact cutS_le_one _
  rw [e2, eLpNorm_congr_ae e1, ← Lp.eNorm_def, ← enorm_toLp_ofReal_sub hw hw', hF, eNorm_smul,
    ← ofReal_norm (((nu d)⁻¹ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg h1]
  refine mul_le_mul_right ?_ _
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) h2

/-- `z_w` as one multiplier applied to `w`. -/
theorem zClass_eq (hw : MemLp w 2) : zClass w =
    fourierMul (fun ξ => (((lam d * volA d)⁻¹ : ℝ) : ℂ) * (mulM d ξ : ℂ))
      (hw.ofReal.toLp fun x => (w x : ℂ)) := by
  rw [zClass, dite_eq_left hw, fourierMul_const_mul, smul_apply]

theorem zClass_ae_norm_le (hd : 1 ≤ d) (hw : InBall w) : ∀ᵐ x, ‖zClass w x‖ ≤ boundZ d := by
  have h1 : 0 ≤ (lam d * volA d)⁻¹ := (inv_pos.2 (mul_pos (lam_pos hd) (volA_pos hd))).le
  set W : L2C d := hw.memLp.ofReal.toLp fun x => (w x : ℂ) with hW
  have h2 : ∀ᵐ x, ‖W x‖ ≤ t0 d := by
    filter_upwards [toLp_ofReal_ae hw.memLp, hw.bound] with x hx hb
    rwa [hx, Complex.norm_real]
  rw [zClass, dite_eq_left hw.memLp]
  filter_upwards [norm_mulM_le_of_bound hd W h2,
    Lp.coeFn_smul (((lam d * volA d)⁻¹ : ℝ) : ℂ) (fourierMul (fun ξ => (mulM d ξ : ℂ)) W)]
    with x h3 h4
  rw [h4, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1, boundZ,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h3 h1

theorem zOf_ae (hd : 1 ≤ d) (hw : InBall w) : zOf w =ᵐ[volume] zClass w := by
  filter_upwards [zClass_ae_norm_le hd hw] with x hx
  rw [zOf, ite_eq_left hx]

theorem measurable_zOf (w : Pos d → ℝ) : Measurable (zOf w) := by
  have h : Measurable (zClass w : Pos d → ℂ) := (Lp.stronglyMeasurable (zClass w)).measurable
  exact Measurable.ite (measurableSet_le h.norm measurable_const) h measurable_const

theorem norm_zOf_le (hd : 1 ≤ d) (w : Pos d → ℝ) (x : Pos d) : ‖zOf w x‖ ≤ boundZ d := by
  rw [zOf]
  split_ifs with h
  · exact h
  · simpa using boundZ_nonneg hd

theorem memLp_zOf (hd : 1 ≤ d) (hw : InBall w) : MemLp (zOf w) 2 :=
  (memLp_congr_ae (zOf_ae hd hw)).2 (Lp.memLp _)

/-- `ẑ_w = (λ r_A)⁻¹ 𝔪 ŵ` vanishes where `𝔪 = 0`. -/
theorem fourier_zClass_eq_zero (w : Pos d → ℝ) :
    ∀ᵐ ξ, mulM d ξ = 0 → (𝓕 (zClass w) : L2C d) ξ = 0 := by
  by_cases hw : MemLp w 2
  · rw [zClass_eq hw]
    have h := fourier_fourierMul_eq_zero (A := {ξ | mulM d ξ ≠ 0})
      (m := fun ξ => (((lam d * volA d)⁻¹ : ℝ) : ℂ) * (mulM d ξ : ℂ)) (fun ξ hξ => by
        have : mulM d ξ = 0 := not_not.1 hξ
        rw [this, Complex.ofReal_zero, mul_zero]) (hw.ofReal.toLp fun x => (w x : ℂ))
    filter_upwards [h] with ξ hξ h0
    exact hξ (not_not.2 h0)
  · rw [zClass, dite_eq_right hw, FourierTransform.fourier_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Pos d))] with ξ hξ _
    rw [hξ, Pi.zero_apply]

/-- `ẑ_w = 0` on `|ξ| ≤ c₀`. -/
theorem fourier_zClass_gap (hd : 1 ≤ d) (w : Pos d → ℝ) :
    ∀ᵐ ξ, ‖ξ‖ ≤ freq0 d → (𝓕 (zClass w) : L2C d) ξ = 0 := by
  filter_upwards [fourier_zClass_eq_zero w] with ξ h hξ
  exact h (mulM_eq_zero hd hξ)

/-- `(u_w, z_w)` are admissible data of the corrected field. -/
theorem isFilledInput (hd : 1 ≤ d) (hw : InBall w) : IsFilledInput (uOf w) (zOf w) where
  measurable_u := (continuous_uOf hw.memLp).measurable
  abs_u_le := abs_uOf_le_theta2 hd hw
  measurable_z := measurable_zOf w
  memLp_z := memLp_zOf hd hw
  norm_z_le x := (norm_zOf_le hd w x).trans (boundZ_le_half hd)
  gap := by
    have h : (memLp_zOf hd hw).toLp (zOf w) = zClass w :=
      Lp.ext ((memLp_zOf hd hw).coeFn_toLp.trans (zOf_ae hd hw))
    rw [h]
    exact fourier_zClass_eq_zero w

/-- `‖z_w - z_{w'}‖ ≤ (λ r_A)⁻¹ ‖w - w'‖`, since `0 ≤ 𝔪 ≤ 1`. -/
theorem eLpNorm_zOf_sub_le (hd : 1 ≤ d) (hw : InBall w) (hw' : InBall w') :
    eLpNorm (fun x => zOf w x - zOf w' x) 2 volume ≤
      ENNReal.ofReal (lam d * volA d)⁻¹ * eLpNorm (fun x => w x - w' x) 2 volume := by
  have h1 : 0 ≤ (lam d * volA d)⁻¹ := (inv_pos.2 (mul_pos (lam_pos hd) (volA_pos hd))).le
  have e1 : (fun x => zOf w x - zOf w' x) =ᵐ[volume] (zClass w - zClass w' : L2C d) := by
    filter_upwards [zOf_ae hd hw, zOf_ae hd hw', Lp.coeFn_sub (zClass w) (zClass w')]
      with x h2 h3 h4
    rw [h2, h3, h4, Pi.sub_apply]
  have h2 : ‖(fourierMul (fun ξ => (mulM d ξ : ℂ)) : L2C d →L[ℂ] L2C d)‖ ≤ 1 := by
    refine norm_fourierMul_le zero_le_one (.of_forall fun ξ => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (mulM_nonneg hd ξ)]
    exact mulM_le_one hd ξ
  rw [eLpNorm_congr_ae e1, ← Lp.eNorm_def, ← enorm_toLp_ofReal_sub hw.memLp hw'.memLp, zClass,
    zClass, dite_eq_left hw.memLp, dite_eq_left hw'.memLp, ← smul_sub, ← map_sub, eNorm_smul,
    ← ofReal_norm (((lam d * volA d)⁻¹ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg h1]
  refine mul_le_mul_right ?_ _
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) h2

theorem zOf_zero (hd : 1 ≤ d) : zOf (fun _ : Pos d => (0 : ℝ)) =ᵐ[volume] fun _ => 0 := by
  have h0 : (InBall.zero hd).memLp.ofReal.toLp (fun x : Pos d => (((fun _ => 0) x : ℝ) : ℂ)) =
      (0 : L2C d) := by
    refine Lp.ext ?_
    filter_upwards [toLp_ofReal_ae (InBall.zero hd).memLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Pos d))] with x h1 h2
    rw [h1, h2, Pi.zero_apply, Complex.ofReal_zero]
  have h1 : zClass (fun _ : Pos d => (0 : ℝ)) = 0 := by
    rw [zClass, dite_eq_left (InBall.zero hd).memLp, h0, map_zero, smul_zero]
  filter_upwards [zOf_ae hd (InBall.zero hd), Lp.coeFn_zero ℂ 2 (volume : Measure (Pos d))]
    with x h2 h3
  rw [h2, h1, h3, Pi.zero_apply]

/-- `z_{w(· + a)} = z_w(· + a)` almost everywhere. -/
theorem zOf_shift (hd : 1 ≤ d) (hw : InBall w) (a : Pos d) :
    zOf (fun x => w (x + a)) =ᵐ[volume] fun x => zOf w (x + a) := by
  have hwa := hw.shift a
  have h1 : hwa.memLp.ofReal.toLp (fun x => ((w (x + a) : ℝ) : ℂ)) =
      shift (-a) (hw.memLp.ofReal.toLp fun x => (w x : ℂ)) := by
    refine Lp.ext ?_
    have h2 := (measurePreserving_add_right (volume : Measure (Pos d)) a).quasiMeasurePreserving.ae
      (toLp_ofReal_ae hw.memLp)
    filter_upwards [toLp_ofReal_ae hwa.memLp, h2,
      shift_ae (-a) (hw.memLp.ofReal.toLp fun x => (w x : ℂ))] with x h3 h4 h5
    rw [h3, h5, sub_neg_eq_add, h4]
  have h2 : zClass (fun x => w (x + a)) = shift (-a) (zClass w) := by
    rw [zClass_eq hwa.memLp, zClass_eq hw.memLp, h1, shift_fourierMul]
  have h3 := (measurePreserving_add_right (volume : Measure (Pos d)) a).quasiMeasurePreserving.ae
    (zOf_ae hd hw)
  filter_upwards [zOf_ae hd hwa, h3, shift_ae (-a) (zClass w)] with x h4 h5 h6
  rw [h4, h5, h2, h6, sub_neg_eq_add]

/-- `‖z_w‖² ≤ (2πc₀)⁻² ∫ |∇z_w|²`, by (E3) and `𝔪 = 0` on `|ξ| ≤ c₀`. -/
theorem lintegral_zOf_sq_le (hd : 1 ≤ d) (hw : InBall w) :
    ∫⁻ x, ‖zOf w x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) * dirichlet (zOf w) := by
  have h := enorm_sq_le_of_gap (freq0_pos hd) (fourier_zClass_gap hd w)
  rw [lp_enorm_sq] at h
  rw [dirichlet_congr (zOf_ae hd hw)]
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [zOf_ae hd hw] with x hx
  rw [hx]

/-- For real `f ∈ L²`: `|∫ f z_w|² ≤ (2πc₀)⁻² ∫ |∇f|² ‖z_w‖²`, by (E3). -/
theorem enorm_integral_mul_zOf_sq_le (hd : 1 ≤ d) (hw : InBall w) {f : Pos d → ℝ}
    (hf : MemLp f 2) :
    ‖∫ x, (f x : ℂ) * zOf w x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) * dirichlet f * ∫⁻ x, ‖zOf w x‖ₑ ^ 2 := by
  have h := enorm_integral_mul_sq_le_of_gap hf (freq0_pos hd) (fourier_zClass_gap hd w)
  rw [lp_enorm_sq] at h
  have e1 : ∫ x, (f x : ℂ) * zOf w x = ∫ x, (f x : ℂ) * zClass w x := by
    refine integral_congr_ae ?_
    filter_upwards [zOf_ae hd hw] with x hx
    rw [hx]
  have e2 : ∫⁻ x, ‖zOf w x‖ₑ ^ 2 = ∫⁻ x, ‖zClass w x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [zOf_ae hd hw] with x hx
    rw [hx]
  rw [e1, e2]
  exact h

/-- **The linear identity** `ν u_w + 2λ r_A Re z_w = w`.

Proof: `nu_mul_uOf_ae`, `fourierMul_mulM`, and `add_conj_fourierMul_ae` with
`𝔪(ξ) + 𝔪(-ξ) = 1 - ζ(ξ)`, first for the Schwartz symbols `ζ₃` and `𝔪₀`. -/
theorem linear_identity (hd : 1 ≤ d) (hw : InBall w) :
    ∀ᵐ x, nu d * uOf w x + 2 * (lam d * volA d) * (zOf w x).re = w x := by
  set W : L2C d := hw.memLp.ofReal.toLp fun x => (w x : ℂ) with hW
  have hWa : W =ᵐ[volume] fun x => (w x : ℂ) := toLp_ofReal_ae hw.memLp
  have hWc : ∀ᵐ x, conj (W x) = W x := by
    filter_upwards [hWa] with x hx
    rw [hx, Complex.conj_ofReal]
  set Z3 : 𝓢(Pos d, ℂ) := zetaSC (3 * fermiLam d) with hZ3
  set Zc : 𝓢(Pos d, ℂ) := zetaSC (freq0 d) with hZc
  have hc0 := freq0_pos hd
  have hL := three_fermiLam_pos d
  have a1 := add_conj_fourierMul_ae Z3 Z3 (Z3 + Z3) (fun ξ => conj_toTest _ ξ)
    (fun ξ => by rw [hZ3, zetaSC_apply hL, zetaSC_apply hL, smul_neg, cutS_neg])
    (fun ξ => by rw [add_apply, hZ3, zetaSC_apply hL, zetaSC_apply hL, smul_neg,
      cutS_neg]) W hWc
  have h0 : ∀ ξ, (mulM0 d ξ : ℂ) + (mulM0 d (-ξ) : ℂ) = Z3 ξ - Zc ξ := fun ξ => by
    rw [hZ3, hZc, zetaSC_apply hL, zetaSC_apply hc0, ← Complex.ofReal_add, mulM0_add_neg,
      Complex.ofReal_sub]
  have a2 := add_conj_fourierMul_ae (mulM0SC d) (Z3 - Zc - mulM0SC d) (Z3 - Zc)
    (fun ξ => conj_toTest _ ξ)
    (fun ξ => by
      rw [sub_apply, sub_apply, mulM0SC_apply hd, mulM0SC_apply hd, ← h0]
      ring)
    (fun ξ => by rw [sub_apply, mulM0SC_apply hd, mulM0SC_apply hd, h0]) W hWc
  have e1 : fourierMul ((Z3 + Z3 : 𝓢(Pos d, ℂ)) : Pos d → ℂ) W =
      fourierMul (Z3 : Pos d → ℂ) W + fourierMul (Z3 : Pos d → ℂ) W := by
    have := fourierMul_add (K := ℂ) (memLp_top_schwartz Z3) (memLp_top_schwartz Z3)
    exact congrArg (fun T => T W) this
  have e2 : fourierMul ((Z3 - Zc : 𝓢(Pos d, ℂ)) : Pos d → ℂ) W =
      fourierMul (Z3 : Pos d → ℂ) W - fourierMul (Zc : Pos d → ℂ) W := by
    have := fourierMul_sub (K := ℂ) (memLp_top_schwartz Z3) (memLp_top_schwartz Zc)
    exact congrArg (fun T => T W) this
  have e3 : zClass w = (((lam d * volA d)⁻¹ : ℝ) : ℂ) • ((1 / 2 : ℂ) • W -
      (1 / 2 : ℂ) • fourierMul (Z3 : Pos d → ℂ) W + fourierMul (mulM0SC d) W) := by
    rw [zClass, dite_eq_left hw.memLp, fourierMul_mulM hd]
  rw [e1] at a1
  rw [e2] at a2
  have hlr : lam d * volA d ≠ 0 := (mul_pos (lam_pos hd) (volA_pos hd)).ne'
  filter_upwards [hWa, a1, a2, nu_mul_uOf_ae hd hw.memLp, zOf_ae hd hw,
    Lp.coeFn_add (fourierMul (Z3 : Pos d → ℂ) W) (fourierMul (Z3 : Pos d → ℂ) W),
    Lp.coeFn_sub (fourierMul (Z3 : Pos d → ℂ) W) (fourierMul (Zc : Pos d → ℂ) W),
    Lp.coeFn_smul (((lam d * volA d)⁻¹ : ℝ) : ℂ) ((1 / 2 : ℂ) • W -
      (1 / 2 : ℂ) • fourierMul (Z3 : Pos d → ℂ) W + fourierMul (mulM0SC d) W),
    Lp.coeFn_add ((1 / 2 : ℂ) • W - (1 / 2 : ℂ) • fourierMul (Z3 : Pos d → ℂ) W)
      (fourierMul (mulM0SC d) W),
    Lp.coeFn_sub ((1 / 2 : ℂ) • W) ((1 / 2 : ℂ) • fourierMul (Z3 : Pos d → ℂ) W),
    Lp.coeFn_smul (1 / 2 : ℂ) W,
    Lp.coeFn_smul (1 / 2 : ℂ) (fourierMul (Z3 : Pos d → ℂ) W)]
    with x b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  rw [b6, Pi.add_apply] at b2
  rw [b7, Pi.sub_apply] at b3
  rw [e3, b8, Pi.smul_apply, b9, Pi.add_apply, b10, Pi.sub_apply, b11, b12, Pi.smul_apply,
    Pi.smul_apply, b1] at b5
  change ((nu d * uOf w x : ℝ) : ℂ) = fourierMul (Zc : Pos d → ℂ) W x at b4
  rw [← b4] at b3
  have c2 := congrArg Complex.re b2
  have c3 := congrArg Complex.re b3
  have c5 : 2 * (lam d * volA d) * (zOf w x).re = w x - (fourierMul (Z3 : Pos d → ℂ) W x).re +
      2 * (fourierMul (mulM0SC d : Pos d → ℂ) W x).re := by
    rw [b5]
    simp only [smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re]
    have h1 : ∀ v : ℂ, ((1 / 2 : ℂ) * v).re = v.re / 2 := fun v => by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      ring
    rw [h1, h1, Complex.ofReal_re]
    field_simp
    rw [mul_div_cancel_left₀ _ hlr]
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re] at c2 c3
  rw [c5]
  linarith

/-! ## The trial field -/

/-- The trial field: the weights are `1 - λ` for the family `ϑ₁` and `λ` for the corrected field. -/
def trialField (w : Pos d → ℝ) :
    Option ↥(dirs d) ⊕ Option (Option ↥(dirs d)) → Pos d → L2C d :=
  mixField (lam d) (famField (theta1 d) (uOf w)) (corrField (uOf w) (zOf w))

theorem isBesselField_trialField (hd : 1 ≤ d) (hw : InBall w) :
    IsBesselField (trialField w) :=
  (isBesselField_famField (isThick_theta1 d) (uOf w)).mix
    (isBesselField_corrField hd (isFilledInput hd hw)) (lam_pos hd).le
      ((lam_le_half d).trans (by norm_num))

/-- `𝓛^ϑ u(x) = ∫ ℓ^ϑ(z) (u(x+z) - u(x)) dz`. -/
def linN (ϑ : ℝ) (u : Pos d → ℝ) (x : Pos d) : ℝ := ∫ z, famL ϑ z * (u (x + z) - u x)

/-- `𝒩(w)`, the remainder of the density of the trial field: `ϱ_w = R₀ + w + 𝒩(w)` almost
everywhere.  It contains the linear terms `linN` and the nonlinear ones. -/
def nonlinN (w : Pos d → ℝ) (x : Pos d) : ℝ :=
  (1 - lam d) * (linN (theta1 d) (uOf w) x + famN (theta1 d) (uOf w) x) +
    lam d * (linN (theta2 d) (uOf w) x + famN (theta2 d) (uOf w) x + nonlinZ (zOf w) x)

/-- The density of the trial field, at every point. -/
theorem fieldDens_trialField (hd : 1 ≤ d) (hw : InBall w) (x : Pos d) :
    fieldDens (trialField w) x = (1 - lam d) * famD (theta1 d) (uOf w) x +
      lam d * (famD (theta2 d) (uOf w) x + 2 * volA d * (zOf w x).re + nonlinZ (zOf w) x) := by
  rw [trialField, fieldDens_mix (lam_pos hd).le ((lam_le_half d).trans (by norm_num)),
    fieldDens_famField (isThick_theta1 d), fieldDens_corrField hd (isFilledInput hd hw)]

/-- `ϱ_w = R₀ + ν u_w + 2λ r_A Re z_w + 𝒩(w)`, at every point. -/
theorem fieldDens_trialField_eq (hd : 1 ≤ d) (hw : InBall w) (x : Pos d) :
    fieldDens (trialField w) x =
      constR0 d + (nu d * uOf w x + 2 * (lam d * volA d) * (zOf w x).re) + nonlinN w x := by
  rw [fieldDens_trialField hd hw, nonlinN, linN, linN, famN, famN]
  ring

/-- **U16 (b)**: `ϱ_w = R₀ + w + 𝒩(w)` almost everywhere. -/
theorem fieldDens_trialField_ae (hd : 1 ≤ d) (hw : InBall w) :
    ∀ᵐ x, fieldDens (trialField w) x = constR0 d + w x + nonlinN w x := by
  filter_upwards [linear_identity hd hw] with x hx
  rw [fieldDens_trialField_eq hd hw, hx]

/-! ## Lemma U16 -/

theorem measurable_linN (ϑ : ℝ) {u : Pos d → ℝ} (hu : Measurable u) : Measurable (linN ϑ u) := by
  have h : Measurable fun p : Pos d × Pos d => famL ϑ p.2 * (u (p.1 + p.2) - u p.1) :=
    ((measurable_famL ϑ).comp measurable_snd).mul
      ((hu.comp (measurable_fst.add measurable_snd)).sub (hu.comp measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_famN (ϑ : ℝ) {u : Pos d → ℝ} (hu : Measurable u) : Measurable (famN ϑ u) :=
  (((continuous_famD ϑ u).measurable.sub measurable_const).sub (hu.const_mul _)).sub
    (measurable_linN ϑ hu)

/-- **U16 (a)**. -/
theorem measurable_nonlinN (hw : InBall w) : Measurable (nonlinN w) := by
  have h := (continuous_uOf hw.memLp).measurable
  exact (((measurable_linN _ h).add (measurable_famN _ h)).const_mul _).add
    ((((measurable_linN _ h).add (measurable_famN _ h)).add
      (measurable_nonlinZ (measurable_zOf w))).const_mul _)

/-- **U16 (a)**: `𝒩(w)` depends on the class of `w` only. -/
theorem nonlinN_congr (h : w =ᵐ[volume] w') : nonlinN w = nonlinN w' := by
  funext x
  simp only [nonlinN, uOf_congr h, zOf_congr h]

/-- The majorant `k(y) = ν⁻¹ ∫ |ℓ^ϑ(z)| |𝖪(y+z) - 𝖪(y)| dz` of the linear term. -/
def linMaj (d : ℕ) (ϑ : ℝ) (y : Pos d) : ℝ≥0∞ :=
  ENNReal.ofReal (nu d)⁻¹ * ∫⁻ z : Pos d, ‖famL ϑ z‖ₑ * ‖kerK d (y + z) - kerK d y‖ₑ

theorem measurable_linMaj_aux (d : ℕ) (ϑ : ℝ) :
    Measurable fun p : Pos d × Pos d => ‖famL ϑ p.2‖ₑ * ‖kerK d (p.1 + p.2) - kerK d p.1‖ₑ := by
  have hK := (continuous_kerK d).measurable
  exact ((measurable_famL ϑ).comp measurable_snd).eNorm.mul
    ((hK.comp (measurable_fst.add measurable_snd)).sub (hK.comp measurable_fst)).eNorm

theorem measurable_linMaj (d : ℕ) (ϑ : ℝ) : Measurable (linMaj d ϑ) :=
  (measurable_linMaj_aux d ϑ).lintegral_prod_right'.const_mul _

/-- `‖k‖₁ ≤ ν⁻¹ M_ϑ c₀ Z₁`. -/
theorem lintegral_linMaj_le (hd : 1 ≤ d) {ϑ : ℝ} (h : IsThick d ϑ) :
    ∫⁻ y, linMaj d ϑ y ≤
      ENNReal.ofReal ((nu d)⁻¹ * (famM d ϑ * (freq0 d * constZ1 d))) := by
  have hm := measurable_linMaj_aux d ϑ
  have h1 : 0 ≤ (nu d)⁻¹ := (inv_pos.2 (nu_pos hd)).le
  calc ∫⁻ y, linMaj d ϑ y
      = ENNReal.ofReal (nu d)⁻¹ * ∫⁻ z : Pos d, ∫⁻ y,
          ‖famL ϑ z‖ₑ * ‖kerK d (y + z) - kerK d y‖ₑ := by
        rw [lintegral_lintegral_swap (f := fun z y => ‖famL ϑ z‖ₑ * ‖kerK d (y + z) - kerK d y‖ₑ)
          (hm.comp measurable_swap).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ ENNReal.ofReal (nu d)⁻¹ * ∫⁻ z : Pos d,
          ‖z‖ₑ * ‖famL ϑ z‖ₑ * ENNReal.ofReal (freq0 d * constZ1 d) := by
        gcongr with z
        rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_comm ‖z‖ₑ, mul_assoc]
        gcongr
        exact lintegral_kerK_diff_le hd z
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_norm_mul_famL h,
          ← ENNReal.ofReal_mul (famM_nonneg d ϑ), ← ENNReal.ofReal_mul h1]

theorem integrable_kerK_mul (hw : MemLp w 2) (x : Pos d) :
    Integrable fun y => kerK d (x - y) * w y := by
  have h := (((zetaKer d (freq0 d)).memLp 2 two_ne_zero volume).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x)).re
  exact h.integrable_mul hw

/-- U16, Step 2, the pointwise bound:
`|𝓛^ϑ(u_w - u_{w'})(x)| ≤ ∫ k(y) |w - w'|(x - y) dy`. -/
theorem enorm_linN_sub_le (hd : 1 ≤ d) {ϑ : ℝ} (h : IsThick d ϑ) (hw : InBall w)
    (hw' : InBall w') (x : Pos d) :
    ‖linN ϑ (uOf w) x - linN ϑ (uOf w') x‖ₑ ≤
      ∫⁻ y, linMaj d ϑ y * ‖w (x - y) - w' (x - y)‖ₑ := by
  have h1 : 0 ≤ (nu d)⁻¹ := (inv_pos.2 (nu_pos hd)).le
  have hi : ∀ {v : Pos d → ℝ}, InBall v →
      Integrable fun z => famL ϑ z * (uOf v (x + z) - uOf v x) := fun {v} hv => by
    refine (integrable_famL h).mul_bdd (c := 2 * theta2 d) ?_ (.of_forall fun z => ?_)
    · exact (((continuous_uOf hv.memLp).comp (continuous_const_add x)).sub
        continuous_const).aestronglyMeasurable
    · have b1 := abs_uOf_le_theta2 hd hv (x + z)
      have b2 := abs_uOf_le_theta2 hd hv x
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
  have e1 : ∀ z, famL ϑ z * (uOf w (x + z) - uOf w x) - famL ϑ z * (uOf w' (x + z) - uOf w' x) =
      famL ϑ z * ((nu d)⁻¹ *
        ∫ y, (kerK d (x + z - y) - kerK d (x - y)) * (w y - w' y)) := fun z => by
    have i1 := integrable_kerK_mul hw.memLp (x + z)
    have i2 := integrable_kerK_mul hw.memLp x
    have i3 := integrable_kerK_mul hw'.memLp (x + z)
    have i4 := integrable_kerK_mul hw'.memLp x
    have e2 : ∫ y, (kerK d (x + z - y) - kerK d (x - y)) * (w y - w' y) =
        ((∫ y, kerK d (x + z - y) * w y) - ∫ y, kerK d (x - y) * w y) -
          ((∫ y, kerK d (x + z - y) * w' y) - ∫ y, kerK d (x - y) * w' y) := by
      have i5 : Integrable fun y => kerK d (x + z - y) * w y - kerK d (x - y) * w y := i1.sub i2
      have i6 : Integrable fun y => kerK d (x + z - y) * w' y - kerK d (x - y) * w' y :=
        i3.sub i4
      rw [← integral_sub i1 i2, ← integral_sub i3 i4, ← integral_sub i5 i6]
      refine integral_congr_ae (.of_forall fun y => ?_)
      ring
    rw [e2]
    simp only [uOf]
    ring
  have hv : AEStronglyMeasurable (fun y => w y - w' y) :=
    hw.memLp.aestronglyMeasurable.sub hw'.memLp.aestronglyMeasurable
  have hK := (continuous_kerK d).measurable
  rw [linN, linN, ← integral_sub (hi hw) (hi hw')]
  simp_rw [e1]
  calc _ ≤ ∫⁻ z, ‖famL ϑ z * ((nu d)⁻¹ *
        ∫ y, (kerK d (x + z - y) - kerK d (x - y)) * (w y - w' y))‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal (nu d)⁻¹ * (‖famL ϑ z‖ₑ *
          ‖kerK d (y + z) - kerK d y‖ₑ) * ‖w (x - y) - w' (x - y)‖ₑ := by
        refine lintegral_mono fun z => ?_
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (nu d)⁻¹, Real.norm_of_nonneg h1]
        have e3 : ∫⁻ y, ENNReal.ofReal (nu d)⁻¹ * (‖famL ϑ z‖ₑ *
            ‖kerK d (y + z) - kerK d y‖ₑ) * ‖w (x - y) - w' (x - y)‖ₑ =
              ENNReal.ofReal (nu d)⁻¹ * ‖famL ϑ z‖ₑ *
                ∫⁻ y, ‖kerK d (x + z - y) - kerK d (x - y)‖ₑ * ‖w y - w' y‖ₑ := by
          rw [← lintegral_const_mul' _ _ (by finiteness),
            ← lintegral_sub_left_eq_self (μ := volume) _ x]
          refine lintegral_congr fun y => ?_
          rw [sub_sub_cancel, show x - y + z = x + z - y by abel]
          ring
        rw [e3, mul_left_comm, ← mul_assoc]
        gcongr
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        simp_rw [eNorm_mul]
    _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (nu d)⁻¹ * (‖famL ϑ z‖ₑ *
          ‖kerK d (y + z) - kerK d y‖ₑ) * ‖w (x - y) - w' (x - y)‖ₑ := by
        refine lintegral_lintegral_swap (f := fun z y => ENNReal.ofReal (nu d)⁻¹ * (‖famL ϑ z‖ₑ *
          ‖kerK d (y + z) - kerK d y‖ₑ) * ‖w (x - y) - w' (x - y)‖ₑ) ?_
        refine AEMeasurable.mul (((measurable_linMaj_aux d ϑ).comp
          measurable_swap).const_mul _).aemeasurable ?_
        exact ((hv.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume
          x).quasiMeasurePreserving).eNorm.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
    _ = _ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const' _ _ eNorm_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          linMaj]

/-- U16, Step 2: the linear term in `L²`.  Proof: `Δ_z u_w = ν⁻¹ (Δ_z 𝖪) ⋆ w`,
`lintegral_kerK_diff_le`, `lintegral_norm_mul_famL`, and `lintegral_young_sq`. -/
theorem eLpNorm_linN_sub_le (hd : 1 ≤ d) {ϑ : ℝ} (h : IsThick d ϑ) (hw : InBall w)
    (hw' : InBall w') :
    eLpNorm (fun x => linN ϑ (uOf w) x - linN ϑ (uOf w') x) 2 volume ≤
      ENNReal.ofReal ((nu d)⁻¹ * (famM d ϑ * (freq0 d * constZ1 d))) *
        eLpNorm (fun x => w x - w' x) 2 volume := by
  have hm : AEStronglyMeasurable fun x => linN ϑ (uOf w) x - linN ϑ (uOf w') x :=
    ((measurable_linN ϑ (continuous_uOf hw.memLp).measurable).sub
      (measurable_linN ϑ (continuous_uOf hw'.memLp).measurable)).aestronglyMeasurable
  have hv : AEStronglyMeasurable fun y => w y - w' y :=
    hw.memLp.aestronglyMeasurable.sub hw'.memLp.aestronglyMeasurable
  refine eLpNorm_le_of_sq_le hm hv ?_
  calc _ ≤ ∫⁻ x, (∫⁻ y, linMaj d ϑ y * ‖w (x - y) - w' (x - y)‖ₑ) ^ 2 := by
        gcongr with x
        exact enorm_linN_sub_le hd h hw hw' x
    _ ≤ (∫⁻ y, linMaj d ϑ y) ^ 2 * ∫⁻ x, ‖w x - w' x‖ₑ ^ 2 :=
        lintegral_young_sq (measurable_linMaj d ϑ).aemeasurable hv.eNorm
    _ ≤ _ := by
        gcongr
        exact lintegral_linMaj_le hd h

/-- U16, Step 2: the sup bound of the linear term. -/
theorem abs_linN_le (hd : 1 ≤ d) {ϑ : ℝ} (h : IsThick d ϑ) (hw : InBall w) (x : Pos d) :
    |linN ϑ (uOf w) x| ≤ (nu d)⁻¹ * (famM d ϑ * (freq0 d * constZ1 d)) * t0 d := by
  have h1 : 0 ≤ (nu d)⁻¹ * (famM d ϑ * (freq0 d * constZ1 d)) :=
    mul_nonneg (inv_pos.2 (nu_pos hd)).le
      (mul_nonneg (famM_nonneg d ϑ) (mul_nonneg (freq0_pos hd).le (constZ1_nonneg d)))
  have h2 := enorm_linN_sub_le hd h hw (InBall.zero hd) x
  have h3 : linN ϑ (uOf fun _ : Pos d => (0 : ℝ)) x = 0 := by
    rw [uOf_zero]
    simp [linN]
  rw [h3, sub_zero] at h2
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h1 (t0_pos hd).le), ← Real.norm_eq_abs,
    ofReal_norm]
  refine h2.trans ?_
  calc _ ≤ ∫⁻ y, linMaj d ϑ y * ENNReal.ofReal (t0 d) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(Measure.measurePreserving_sub_left volume
          x).quasiMeasurePreserving.ae hw.bound] with y hy
        rw [sub_zero, ← ofReal_norm, Real.norm_eq_abs]
        gcongr
    _ ≤ _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul h1]
        gcongr
        exact lintegral_linMaj_le hd h

/-- `I_x(g) ≤ W₀ C` if `|g| ≤ C`. -/
theorem avgW_le {g : Pos d → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (x : Pos d) :
    avgW g x ≤ constW0 d * C := by
  rw [avgW, constW0, ← integral_mul_const]
  refine integral_mono (integrable_avgW hg hC x) ((integrable_vecW d).mul_const _) fun z => ?_
  exact mul_le_mul_of_nonneg_left (hC _) (vecW_pos _ z).le

/-- `‖I(g)‖ ≤ W₀ ‖g‖`. -/
theorem eLpNorm_avgW_le {g : Pos d → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    eLpNorm (avgW g) 2 volume ≤ ENNReal.ofReal (constW0 d) * eLpNorm g 2 volume := by
  refine eLpNorm_le_of_sq_le (measurable_avgW hg).aestronglyMeasurable hg.aestronglyMeasurable ?_
  have h := lintegral_young_sq_add (k := fun z => ENNReal.ofReal (vecW (expM d) z))
    (f := fun x => ‖g x‖ₑ) (continuous_vecW (expM d)).measurable.ennreal_ofReal.aemeasurable
      hg.eNorm.aemeasurable
  rw [lintegral_vecW] at h
  refine le_of_eq_of_le (lintegral_congr fun x => ?_) h
  rw [← ofReal_avgW hg hC, ← ofReal_norm, Real.norm_of_nonneg (avgW_nonneg g x)]

/-- U16, Step 3: the nonlinear response in `L²`, from `abs_famN_sub_le` and `abs_uOf_le`. -/
theorem eLpNorm_famN_sub_le (hd : 1 ≤ d) {ϑ : ℝ} (h : IsThick d ϑ) (hϑ : theta2 d ≤ ϑ)
    (hw : InBall w) (hw' : InBall w') :
    eLpNorm (fun x => famN ϑ (uOf w) x - famN ϑ (uOf w') x) 2 volume ≤
      ENNReal.ofReal (2 * famG d ϑ * constW0 d ^ 2 * constZ0 d * (nu d)⁻¹ ^ 2 * t0 d) *
        eLpNorm (fun x => w x - w' x) 2 volume := by
  have hu := (continuous_uOf hw.memLp).measurable
  have hu' := (continuous_uOf hw'.memLp).measurable
  have hν : 0 < (nu d)⁻¹ := inv_pos.2 (nu_pos hd)
  have hG := famG_nonneg d ϑ
  have hW := constW0_nonneg d
  have hZ := constZ0_pos d
  have ht := t0_pos hd
  have hd1 : ∀ x, |uOf w x - uOf w' x| ≤ 2 * theta2 d := fun x =>
    (abs_sub _ _).trans (by linarith [abs_uOf_le_theta2 hd hw x, abs_uOf_le_theta2 hd hw' x])
  set c : ℝ := 2 * famG d ϑ * constW0 d * constZ0 d * (nu d)⁻¹ * t0 d with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ x, |famN ϑ (uOf w) x - famN ϑ (uOf w') x| ≤
      c * avgW (fun y => uOf w y - uOf w' y) x := fun x => by
    refine (abs_famN_sub_le hd h hu hu' (fun x => (abs_uOf_le_theta2 hd hw x).trans hϑ)
      (fun x => (abs_uOf_le_theta2 hd hw' x).trans hϑ) x).trans ?_
    have a1 := avgW_le hu (abs_uOf_le hd hw) x
    have a2 := avgW_le hu' (abs_uOf_le hd hw') x
    have a3 := avgW_nonneg (fun y => uOf w y - uOf w' y) x
    calc _ ≤ famG d ϑ * ((constW0 d * ((nu d)⁻¹ * (constZ0 d * t0 d)) +
          constW0 d * ((nu d)⁻¹ * (constZ0 d * t0 d))) *
            avgW (fun y => uOf w y - uOf w' y) x) := by gcongr
      _ = _ := by rw [hc]; ring
  have hm : AEStronglyMeasurable fun x => famN ϑ (uOf w) x - famN ϑ (uOf w') x :=
    ((measurable_famN ϑ hu).sub (measurable_famN ϑ hu')).aestronglyMeasurable
  calc _ ≤ eLpNorm (fun x => c * avgW (fun y => uOf w y - uOf w' y) x) 2 volume := by
        refine eLpNorm_mono_real hm h1
    _ ≤ ENNReal.ofReal c * eLpNorm (avgW fun y => uOf w y - uOf w' y) 2 volume := by
        have := eLpNorm_const_smul_le (c := c) (f := avgW fun y => uOf w y - uOf w' y) (p := 2)
          (μ := (volume : Measure (Pos d)))
        rwa [← ofReal_norm c, Real.norm_of_nonneg hc0] at this
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (constW0 d) * (ENNReal.ofReal (nu d)⁻¹ *
          eLpNorm (fun x => w x - w' x) 2 volume)) := by
        gcongr
        exact (eLpNorm_avgW_le (hu.sub hu') hd1).trans
          (mul_le_mul_right (eLpNorm_uOf_sub_le hd hw.memLp hw'.memLp) _)
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [hc]
        ring

/-- U16, Step 3: the sup bound of the nonlinear response. -/
theorem abs_famN_le (hd : 1 ≤ d) {ϑ : ℝ} (h : IsThick d ϑ) (hϑ : theta2 d ≤ ϑ) (hw : InBall w)
    (x : Pos d) : |famN ϑ (uOf w) x| ≤
      famG d ϑ * constW0 d ^ 2 * constZ0 d ^ 2 * (nu d)⁻¹ ^ 2 * t0 d ^ 2 := by
  have hu := (continuous_uOf hw.memLp).measurable
  have hν : 0 < (nu d)⁻¹ := inv_pos.2 (nu_pos hd)
  have hG := famG_nonneg d ϑ
  have hW := constW0_nonneg d
  have hZ := constZ0_pos d
  have ht := t0_pos hd
  have h1 := abs_famN_sub_le hd h hu measurable_const
    (fun x => (abs_uOf_le_theta2 hd hw x).trans hϑ) (u' := fun _ => 0)
      (fun _ => abs_zero.trans_le h.pos.le) x
  have a1 := avgW_le hu (abs_uOf_le hd hw) x
  have a2 := avgW_nonneg (uOf w) x
  simp only [famN_zero h, sub_zero, avgW_zero, add_zero] at h1
  refine h1.trans ?_
  calc _ ≤ famG d ϑ * ((constW0 d * ((nu d)⁻¹ * (constZ0 d * t0 d))) *
          (constW0 d * ((nu d)⁻¹ * (constZ0 d * t0 d)))) := by gcongr
    _ = _ := by ring

/-- U16, Step 3: the quadratic term of the filled modes in `L²`. -/
theorem eLpNorm_nonlinZ_zOf_sub_le (hd : 1 ≤ d) (hw : InBall w) (hw' : InBall w') :
    eLpNorm (fun x => nonlinZ (zOf w) x - nonlinZ (zOf w') x) 2 volume ≤
      ENNReal.ofReal (8 * constMu d * t0 d / (lam d * volA d) / lam d) *
        eLpNorm (fun x => w x - w' x) 2 volume := by
  have h1 := lintegral_nonlinZ_sub_le (measurable_zOf w) (measurable_zOf w') (boundZ_le_half hd)
    (norm_zOf_le hd w) (norm_zOf_le hd w')
  have h2 := eLpNorm_le_of_sq_le (((measurable_nonlinZ (measurable_zOf w)).sub
    (measurable_nonlinZ (measurable_zOf w'))).aestronglyMeasurable)
      ((measurable_zOf w).sub (measurable_zOf w')).aestronglyMeasurable h1
  have h3 := lam_pos hd
  have h4 := volA_pos hd
  have h5 := boundZ_nonneg hd
  refine h2.trans ((mul_le_mul_right (eLpNorm_zOf_sub_le hd hw hw') _).trans (le_of_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [boundZ]
  field_simp

/-- **U16 (c), contraction**: `‖𝒩(w) - 𝒩(w')‖ ≤ ½ ‖w - w'‖`.

Proof: the triangle inequality for the five terms; the constants add up to at most
`1/8 + 1/8 + 1/4` by `famM_mul_freq0_le`, `lam_mul_famM_le` and `t0_four`. -/
theorem eLpNorm_nonlinN_sub_le (hd : 1 ≤ d) (hw : InBall w) (hw' : InBall w') :
    eLpNorm (fun x => nonlinN w x - nonlinN w' x) 2 volume ≤
      ENNReal.ofReal (1 / 2) * eLpNorm (fun x => w x - w' x) 2 volume := by
  have hu := (continuous_uOf hw.memLp).measurable
  have hu' := (continuous_uOf hw'.memLp).measurable
  have hν : 0 < (nu d)⁻¹ := inv_pos.2 (nu_pos hd)
  have hl := lam_pos hd
  have hl2 := lam_le_half d
  have hr := volA_pos hd
  have hW := constW0_nonneg d
  have hZ := constZ0_pos d
  have ht := t0_pos hd
  have hμ := constMu_pos d
  have hG1 := famG_nonneg d (theta1 d)
  have hG2 := famG_nonneg d (theta2 d)
  have hM1 := famM_nonneg d (theta1 d)
  have hM2 := famM_nonneg d (theta2 d)
  have hq : 0 ≤ freq0 d * constZ1 d := mul_nonneg (freq0_pos hd).le (constZ1_nonneg d)
  set X := eLpNorm (fun x => w x - w' x) 2 volume with hX
  have b1 := eLpNorm_linN_sub_le hd (isThick_theta1 d) hw hw'
  have b2 := eLpNorm_famN_sub_le hd (isThick_theta1 d) (theta2_le_theta1 d) hw hw'
  have b3 := eLpNorm_linN_sub_le hd (isThick_theta2 hd) hw hw'
  have b4 := eLpNorm_famN_sub_le hd (isThick_theta2 hd) le_rfl hw hw'
  have b5 := eLpNorm_nonlinZ_zOf_sub_le hd hw hw'
  set f1 := fun x => linN (theta1 d) (uOf w) x - linN (theta1 d) (uOf w') x
  set f2 := fun x => famN (theta1 d) (uOf w) x - famN (theta1 d) (uOf w') x
  set f3 := fun x => linN (theta2 d) (uOf w) x - linN (theta2 d) (uOf w') x
  set f4 := fun x => famN (theta2 d) (uOf w) x - famN (theta2 d) (uOf w') x
  set f5 := fun x => nonlinZ (zOf w) x - nonlinZ (zOf w') x
  have e : (fun x => nonlinN w x - nonlinN w' x) =
      (1 - lam d) • (f1 + f2) + lam d • (f3 + f4 + f5) := by
    funext x
    simp only [nonlinN, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f1, f2, f3, f4, f5]
    ring
  have k : ∀ (c : ℝ), 0 ≤ c → ∀ f : Pos d → ℝ, eLpNorm (c • f) 2 volume ≤
      ENNReal.ofReal c * eLpNorm f 2 volume := fun c hc f => by
    have := eLpNorm_const_smul_le (c := c) (f := f) (p := 2) (μ := (volume : Measure (Pos d)))
    rwa [← ofReal_norm c, Real.norm_of_nonneg hc] at this
  set r1 := (nu d)⁻¹ * (famM d (theta1 d) * (freq0 d * constZ1 d)) with hr1
  set r2 := 2 * famG d (theta1 d) * constW0 d ^ 2 * constZ0 d * (nu d)⁻¹ ^ 2 * t0 d with hr2
  set r3 := (nu d)⁻¹ * (famM d (theta2 d) * (freq0 d * constZ1 d)) with hr3
  set r4 := 2 * famG d (theta2 d) * constW0 d ^ 2 * constZ0 d * (nu d)⁻¹ ^ 2 * t0 d with hr4
  set r5 := 8 * constMu d * t0 d / (lam d * volA d) / lam d with hr5
  have p1 : 0 ≤ r1 := by positivity
  have p2 : 0 ≤ r2 := by positivity
  have p3 : 0 ≤ r3 := by positivity
  have p4 : 0 ≤ r4 := by positivity
  have p5 : 0 ≤ r5 := by positivity
  have hl1 : 0 ≤ 1 - lam d := by linarith
  have q1 : r1 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (famM_mul_freq0_le hd) hν.le
    refine this.trans (le_of_eq ?_)
    have := (nu_pos hd).ne'
    field_simp
  have q3 : lam d * r3 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (lam_mul_famM_le hd) hν.le
    refine le_trans (le_of_eq (by rw [hr3]; ring)) (this.trans (le_of_eq ?_))
    have := (nu_pos hd).ne'
    field_simp
  have q5 : r2 + r4 + lam d * r5 ≤ 1 / 4 := by
    refine le_trans (le_of_eq ?_) (t0_four hd)
    rw [hr2, hr4, hr5, smallP]
    field_simp
  have q : (1 - lam d) * (r1 + r2) + lam d * (r3 + r4 + r5) ≤ 1 / 2 := by nlinarith
  rw [e]
  calc _ ≤ ENNReal.ofReal (1 - lam d) * (ENNReal.ofReal r1 * X + ENNReal.ofReal r2 * X) +
        ENNReal.ofReal (lam d) * (ENNReal.ofReal r3 * X + ENNReal.ofReal r4 * X +
          ENNReal.ofReal r5 * X) := by
        refine (eLpNorm_add_le one_le_two).trans (add_le_add ((k _ hl1 _).trans ?_)
          ((k _ hl.le _).trans ?_))
        · gcongr
          exact (eLpNorm_add_le one_le_two).trans (add_le_add b1 b2)
        · gcongr
          exact (eLpNorm_add_le one_le_two).trans
            (add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add b3 b4)) b5)
    _ = ENNReal.ofReal ((1 - lam d) * (r1 + r2) + lam d * (r3 + r4 + r5)) * X := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hl1,
          ENNReal.ofReal_mul hl.le, ENNReal.ofReal_add p1 p2, ENNReal.ofReal_add (by positivity) p5,
          ENNReal.ofReal_add p3 p4]
        ring
    _ ≤ _ := by gcongr

/-- **U16 (d)**: `𝒩(0) = 0` almost everywhere. -/
theorem nonlinN_zero (hd : 1 ≤ d) : nonlinN (fun _ : Pos d => (0 : ℝ)) =ᵐ[volume] fun _ => 0 := by
  have h1 : ∀ (ϑ : ℝ) (x : Pos d), linN ϑ (fun _ => 0) x = 0 := fun ϑ x => by simp [linN]
  filter_upwards [nonlinZ_congr (zOf_zero hd)] with x hx
  rw [nonlinN, uOf_zero, h1, h1, famN_zero (isThick_theta1 d), famN_zero (isThick_theta2 hd), hx,
    nonlinZ_zero]
  ring

/-- **U16 (d)**: `|𝒩(w)| ≤ t₀/2`, at every point.

Proof: `abs_linN_le`, `abs_famN_le`, `abs_nonlinZ_le` with `Z = boundZ d`; the constants add up to
at most `t₀/8 + t₀/8 + t₀/4` by `famM_mul_freq0_le`, `lam_mul_famM_le` and `t0_five`. -/
theorem abs_nonlinN_le (hd : 1 ≤ d) (hw : InBall w) (x : Pos d) : |nonlinN w x| ≤ t0 d / 2 := by
  have hν : 0 < (nu d)⁻¹ := inv_pos.2 (nu_pos hd)
  have hl := lam_pos hd
  have hl2 := lam_le_half d
  have hr := volA_pos hd
  have hW := constW0_nonneg d
  have hZ := constZ0_pos d
  have ht := t0_pos hd
  have hμ := constMu_pos d
  have hG1 := famG_nonneg d (theta1 d)
  have hG2 := famG_nonneg d (theta2 d)
  have b1 := abs_linN_le hd (isThick_theta1 d) hw x
  have b2 := abs_famN_le hd (isThick_theta1 d) (theta2_le_theta1 d) hw x
  have b3 := abs_linN_le hd (isThick_theta2 hd) hw x
  have b4 := abs_famN_le hd (isThick_theta2 hd) le_rfl hw x
  have b5 := abs_nonlinZ_le (measurable_zOf w) (boundZ_le_half hd) (norm_zOf_le hd w) x
  have q1 : (nu d)⁻¹ * (famM d (theta1 d) * (freq0 d * constZ1 d)) * t0 d ≤ t0 d / 8 := by
    have := mul_le_mul_of_nonneg_left (famM_mul_freq0_le hd) hν.le
    have h2 : (nu d)⁻¹ * (nu d / 8) = 1 / 8 := by
      have := (nu_pos hd).ne'
      field_simp
    nlinarith
  have q3 : lam d * ((nu d)⁻¹ * (famM d (theta2 d) * (freq0 d * constZ1 d)) * t0 d) ≤
      t0 d / 8 := by
    have := mul_le_mul_of_nonneg_left (lam_mul_famM_le hd) hν.le
    have h2 : (nu d)⁻¹ * (nu d / 8) = 1 / 8 := by
      have := (nu_pos hd).ne'
      field_simp
    nlinarith
  have q5 : famG d (theta1 d) * constW0 d ^ 2 * constZ0 d ^ 2 * (nu d)⁻¹ ^ 2 * t0 d ^ 2 +
      famG d (theta2 d) * constW0 d ^ 2 * constZ0 d ^ 2 * (nu d)⁻¹ ^ 2 * t0 d ^ 2 +
        lam d * (13 / 4 * volA d * boundZ d ^ 2) ≤ t0 d / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (t0_five hd) ht.le
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (by ring)))
    rw [smallQ, boundZ]
    field_simp
  set r1 := (nu d)⁻¹ * (famM d (theta1 d) * (freq0 d * constZ1 d)) * t0 d
  set r2 := famG d (theta1 d) * constW0 d ^ 2 * constZ0 d ^ 2 * (nu d)⁻¹ ^ 2 * t0 d ^ 2 with hr2
  set r3 := (nu d)⁻¹ * (famM d (theta2 d) * (freq0 d * constZ1 d)) * t0 d
  set r4 := famG d (theta2 d) * constW0 d ^ 2 * constZ0 d ^ 2 * (nu d)⁻¹ ^ 2 * t0 d ^ 2 with hr4
  set r5 := 13 / 4 * volA d * boundZ d ^ 2
  have p1 : 0 ≤ r1 := (abs_nonneg _).trans b1
  have p2 : 0 ≤ r2 := by positivity
  have p4 : 0 ≤ r4 := by positivity
  have hl1 : 0 ≤ 1 - lam d := by linarith
  have a1 : |linN (theta1 d) (uOf w) x + famN (theta1 d) (uOf w) x| ≤ r1 + r2 :=
    (abs_add_le _ _).trans (add_le_add b1 b2)
  have a2 : |linN (theta2 d) (uOf w) x + famN (theta2 d) (uOf w) x + nonlinZ (zOf w) x| ≤
      r3 + r4 + r5 :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b3 b4)) b5)
  rw [nonlinN]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hl1, abs_of_pos hl]
  have a3 := mul_le_mul_of_nonneg_left a1 hl1
  have a4 := mul_le_mul_of_nonneg_left a2 hl.le
  nlinarith

/-- **U16 (d)**: `𝒩(w) ∈ L²`. -/
theorem memLp_nonlinN (hd : 1 ≤ d) (hw : InBall w) : MemLp (nonlinN w) 2 := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  have h := eLpNorm_nonlinN_sub_le hd hw (InBall.zero hd)
  have e : (fun x => nonlinN w x - nonlinN (fun _ => 0) x) =ᵐ[volume] nonlinN w := by
    filter_upwards [nonlinN_zero hd] with x hx
    rw [hx, sub_zero]
  rw [eLpNorm_congr_ae e] at h
  simp only [sub_zero] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.memLp.eLpNorm_lt_top)

/-- **U16 (e)**: `𝒩(w(· + a)) = 𝒩(w)(· + a)` almost everywhere. -/
theorem nonlinN_shift (hd : 1 ≤ d) (hw : InBall w) (a : Pos d) :
    nonlinN (fun x => w (x + a)) =ᵐ[volume] fun x => nonlinN w (x + a) := by
  have h1 : uOf (fun y => w (y + a)) = fun x => uOf w (x + a) := funext fun x => uOf_shift w a x
  have h2 : ∀ (ϑ : ℝ) (x : Pos d),
      linN ϑ (fun y => uOf w (y + a)) x = linN ϑ (uOf w) (x + a) := fun ϑ x => by
    simp only [linN, add_right_comm x a]
  filter_upwards [nonlinZ_congr (zOf_shift hd hw a)] with x hx
  rw [nonlinN, nonlinN, h1, h2, h2, hx, nonlinZ_shift,
    famN_shift _ (continuous_uOf hw.memLp).measurable (abs_uOf_le_theta2 hd hw),
    famN_shift _ (continuous_uOf hw.memLp).measurable (abs_uOf_le_theta2 hd hw)]

end

end Kinetic
