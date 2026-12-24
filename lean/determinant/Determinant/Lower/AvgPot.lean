/-
The average of a potential over the scale of a patch.
-/
module

public import Determinant.Energy.Basic

/-!
# The averaged potential

`kerW z = |Ř(z)|²` is the square of the kernel of the momentum cutoff at the centre `0`: an even
probability density with finite second moment.  `avgPot K u x = ∫ kerW(z) u(x + z/K) dz` is the
average of `u` over the scale `1/K`.

* `lintegral_pot_eq`: in the potential term of the patch inequality the average can be moved from
  the density to the potential.
* `avgPot_symm_le`: `K² |∫ w (a_K u - u)| ≤ ¼ q₁² (K^(-d) A_w + K^d A_u)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal SchwartzMap ComplexConjugate
open Kinetic (Pos IsGradConst patchR potB constQ1 ofReal_norm_sq)

namespace Determinant

variable {d : ℕ}

/-- `|Ř(z)|²` for the momentum cutoff `R` with centre `0`. -/
def kerW (z : Pos d) : ℝ := ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ ^ 2

/-- The weight is not negative. -/
theorem kerW_nonneg (z : Pos d) : 0 ≤ kerW z := sq_nonneg _

/-- The weight in `[0, ∞]`. -/
theorem ofReal_kerW (z : Pos d) :
    ENNReal.ofReal (kerW z) = ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 := ofReal_norm_sq _

/-- The weight is even. -/
theorem kerW_neg (z : Pos d) : kerW (-z) = kerW z := by
  rw [kerW, Kinetic.fourierInv_neg_eq_conj (Kinetic.conj_patchR 0), RCLike.norm_conj, kerW]

/-- The weight is measurable. -/
theorem measurable_kerW : Measurable (kerW : Pos d → ℝ) :=
  ((𝓕⁻ (patchR (0 : Pos d))).continuous.norm.pow 2).measurable

/-- The weight is integrable. -/
theorem integrable_kerW : Integrable (kerW : Pos d → ℝ) :=
  ((𝓕⁻ (patchR (0 : Pos d))).memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero

/-- The weight is a probability density. -/
theorem integral_kerW : ∫ z : Pos d, kerW z = 1 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_kerW (d := d))
    (.of_forall kerW_nonneg)
  simp_rw [ofReal_kerW] at h1
  rwa [Kinetic.lintegral_enorm_fourierInv_patchR, ENNReal.ofReal_eq_one] at h1

/-- `∫ |z|² |Ř(z)|² dz ≤ q₁²`. -/
theorem lintegral_kerW_sq_le :
    ∫⁻ z : Pos d, ‖kerW z‖ₑ * ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (constQ1 d ^ 2) := by
  rw [← Kinetic.wNorm_checkLp_patchR 0, Kinetic.ofReal_wNorm_sq (Kinetic.wSq_checkLp_ne_top _)]
  refine le_of_eq_of_le (lintegral_congr_ae ((Kinetic.checkLp_ae (patchR 0)).mono fun z hz => ?_))
    (Kinetic.lintegral_enorm_sq_mul_le_wSq _)
  simp only
  rw [hz, mul_comm, Real.eNorm_eq_ofReal (kerW_nonneg z), ofReal_kerW]

/-- `∫ |Ř(z)|² u(x + z/K) dz`: the average of `u` around `x` over the scale `1/K`. -/
def avgPot (K : ℝ) (u : Pos d → ℝ) (x : Pos d) : ℝ := ∫ z, kerW z * u (x + K⁻¹ • z)

section Basic

variable {u : Pos d → ℝ} {b : ℝ}

/-- `(x, z) ↦ u(x + z/K)` is measurable. -/
theorem measurable_comp_shift (hu : Measurable u) (K : ℝ) :
    Measurable fun p : Pos d × Pos d => u (p.1 + K⁻¹ • p.2) :=
  hu.comp (measurable_fst.add (measurable_snd.const_smul K⁻¹))

/-- The integral that defines `avgPot K u x` converges. -/
theorem integrable_kerW_mul (hu : Measurable u) (hub : ∀ x, |u x| ≤ b) (K : ℝ) (x : Pos d) :
    Integrable fun z => kerW z * u (x + K⁻¹ • z) :=
  integrable_kerW.mul_bdd (c := b)
    ((measurable_comp_shift hu K).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun _ => hub _)

/-- The averaged potential is measurable. -/
theorem measurable_avgPot (hu : Measurable u) (K : ℝ) : Measurable (avgPot K u) :=
  (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Pos d)))
    (f := fun p : Pos d × Pos d => kerW p.2 * u (p.1 + K⁻¹ • p.2))
    ((measurable_kerW.comp measurable_snd).mul
      (measurable_comp_shift hu K)).stronglyMeasurable).measurable

/-- The average has the same bound as the potential. -/
theorem abs_avgPot_le (hub : ∀ x, |u x| ≤ b) (K : ℝ) (x : Pos d) :
    |avgPot K u x| ≤ b := by
  have h1 := norm_integral_le_of_norm_le (f := fun z => kerW z * u (x + K⁻¹ • z))
    ((integrable_kerW (d := d)).mul_const b) (.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (kerW_nonneg z)]
      exact mul_le_mul_of_nonneg_left (hub _) (kerW_nonneg z))
  rwa [integral_mul_const, integral_kerW, one_mul] at h1

/-- The average is affine in the potential. -/
theorem avgPot_affine (hu : Measurable u) (hub : ∀ x, |u x| ≤ b) (K α β : ℝ) (x : Pos d) :
    avgPot K (fun y => α * u y + β) x = α * avgPot K u x + β := by
  have h1 := integrable_kerW_mul hu hub K x
  have h2 : (fun z => kerW z * (α * u (x + K⁻¹ • z) + β)) =
      fun z => α * (kerW z * u (x + K⁻¹ • z)) + kerW z * β := by
    funext z
    ring
  rw [avgPot, h2, integral_add (h1.const_mul α) (integrable_kerW.mul_const β),
    integral_const_mul, integral_mul_const, integral_kerW, one_mul, avgPot]

/-- `a_K u (x) - u(x) = ∫ |Ř(z)|² (u(x + z/K) - u(x)) dz`. -/
theorem avgPot_sub (hu : Measurable u) (hub : ∀ x, |u x| ≤ b) (K : ℝ) (x : Pos d) :
    avgPot K u x - u x = ∫ z, kerW z * (u (x + K⁻¹ • z) - u x) := by
  simp_rw [mul_sub]
  rw [integral_sub (integrable_kerW_mul hu hub K x) (integrable_kerW.mul_const _),
    integral_mul_const, integral_kerW, one_mul, avgPot]

end Basic

/-- **The average is moved from the density to the potential**: the flip `(x, z) ↦ (x + z, -z)`. -/
theorem lintegral_pot_eq {u F : Pos d → ℝ} (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d)
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) :
    ∫⁻ x, ENNReal.ofReal (potB d - u x) *
        ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ENNReal.ofReal (F (x + z)) =
      ∫⁻ x, ENNReal.ofReal ((potB d - avgPot 1 u x) * F x) := by
  have hb0 (x : Pos d) : 0 ≤ potB d - u x := by linarith [(abs_le.1 (hub x)).2]
  have hbm : Measurable fun x => potB d - u x := hu.const_sub _
  set G : Pos d × Pos d → ℝ≥0∞ := fun p => ENNReal.ofReal (potB d - u p.1) *
    (ENNReal.ofReal (kerW p.2) * ENNReal.ofReal (F (p.1 + p.2))) with hG
  have hGm : Measurable G := (hbm.comp measurable_fst).ennreal_ofReal.mul
    ((measurable_kerW.comp measurable_snd).ennreal_ofReal.mul
      (hFm.comp measurable_add).ennreal_ofReal)
  have h1 : ∫⁻ x, ENNReal.ofReal (potB d - u x) *
      ∫⁻ z, ‖(𝓕⁻ (patchR (0 : Pos d))) z‖ₑ ^ 2 * ENNReal.ofReal (F (x + z)) =
        ∫⁻ p, G p ∂(volume.prod volume) := by
    rw [lintegral_prod _ hGm.aemeasurable]
    refine lintegral_congr fun x => ?_
    simp only [hG]
    simp_rw [ofReal_kerW]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hGf : Measurable fun p : Pos d × Pos d => G (p.1 + p.2, -p.2) :=
    hGm.comp Kinetic.measurePreserving_flip.measurable
  rw [h1, ← Kinetic.measurePreserving_flip.lintegral_comp hGm, lintegral_prod _ hGf.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h2 : Integrable fun z => (potB d - u (x + z)) * kerW z := by
    have h3 := (integrable_kerW.const_mul (potB d)).sub (integrable_kerW_mul hu hub 1 x)
    refine h3.congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, inv_one, one_smul]
    ring
  have h4 : ∫ z, (potB d - u (x + z)) * kerW z = potB d - avgPot 1 u x := by
    have h5 : (fun z => (potB d - u (x + z)) * kerW z) =
        fun z => kerW z * potB d - kerW z * u (x + (1 : ℝ)⁻¹ • z) := by
      funext z
      rw [inv_one, one_smul]
      ring
    rw [h5, integral_sub (integrable_kerW.mul_const _) (integrable_kerW_mul hu hub 1 x),
      integral_mul_const, integral_kerW, one_mul, avgPot]
  rw [← h4, mul_comm, ENNReal.ofReal_mul (hF0 x), ofReal_integral_eq_lintegral_ofReal h2
    (.of_forall fun z => mul_nonneg (hb0 _) (kerW_nonneg z)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  simp only [hG, add_neg_cancel_right, kerW_neg]
  rw [ENNReal.ofReal_mul (hb0 _)]
  ring

/-- **The average of the potential against a density**, with gradient constants of both. -/
theorem avgPot_symm_le {w u : Pos d → ℝ} {b : ℝ} {Aw Au : ℝ≥0∞} (hw : Integrable w)
    (hwm : Measurable w) (hu : Measurable u) (hub : ∀ x, |u x| ≤ b) (hAw : IsGradConst w Aw)
    (hAu : IsGradConst u Au) {K : ℝ} (hK : 0 < K) :
    ENNReal.ofReal (K ^ 2) * ‖∫ x, w x * (avgPot K u x - u x)‖ₑ ≤
      ENNReal.ofReal (1 / 4 * constQ1 d ^ 2) *
        (ENNReal.ofReal ((K ^ d)⁻¹) * Aw + ENNReal.ofReal (K ^ d) * Au) := by
  have hKd : 0 < K ^ d := by positivity
  -- the kernel at the scale `1/K`
  set k : Pos d → ℝ := fun z => K ^ d * kerW (K • z) with hk
  have hki : Integrable k := (integrable_kerW.comp_smul hK.ne').const_mul _
  have hke (z : Pos d) : k (-z) = k z := by
    simp only [hk, smul_neg, kerW_neg]
  have e1 (x : Pos d) : ∫ z, k z * (u (x + z) - u x) = avgPot K u x - u x := by
    rw [avgPot_sub hu hub]
    have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Pos d))
      (fun z => kerW z * (u (x + K⁻¹ • z) - u x)) K (hR := hK.le)
    rw [finrank_euclideanSpace_fin] at h1
    simp_rw [hk, mul_assoc]
    rw [integral_const_mul]
    simp_rw [smul_smul, inv_mul_cancel₀ hK.ne', one_smul] at h1
    rw [h1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hKd.ne', one_mul]
  have e2 : ∫⁻ z, ‖k z‖ₑ * ‖z‖ₑ ^ 2 ≤
      ENNReal.ofReal ((K ^ 2)⁻¹) * ENNReal.ofReal (constQ1 d ^ 2) := by
    have h1 := Kinetic.lintegral_comp_dilation (fun z : Pos d => ‖kerW z‖ₑ * ‖z‖ₑ ^ 2) hK
    have h2 (z : Pos d) : ‖k z‖ₑ * ‖z‖ₑ ^ 2 =
        ENNReal.ofReal (K ^ d * (K ^ 2)⁻¹) * (‖kerW (K • z)‖ₑ * ‖K • z‖ₑ ^ 2) := by
      simp only [hk]
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), norm_mul, norm_smul, Real.norm_of_nonneg hKd.le,
        Real.norm_of_nonneg hK.le]
      congr 1
      field_simp
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),
      show K ^ d * (K ^ 2)⁻¹ * (K ^ d)⁻¹ = (K ^ 2)⁻¹ by field_simp]
    gcongr
    exact lintegral_kerW_sq_le
  obtain ⟨-, h3⟩ := Kinetic.symmetrise_zero (hw.const_mul (K ^ d)⁻¹) (hwm.const_mul _) hu hub hki
    hke (hAw.const_mul (K ^ d)⁻¹) hAu
  simp_rw [e1, mul_assoc] at h3
  rw [integral_const_mul, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 hKd.le)] at h3
  have h4 := mul_le_mul_right (h3.trans (mul_le_mul_left e2 _))
    (ENNReal.ofReal (1 / 4 * (K ^ 2 * K ^ d)))
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
  · rw [← ENNReal.ofReal_ofNat 4, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  · rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_add, mul_add]
    simp_rw [← mul_assoc]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 3 <;> field_simp

end Determinant
