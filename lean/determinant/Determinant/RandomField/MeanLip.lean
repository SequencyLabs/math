/-
The random map `renorm L`, `L = N^(-1/2) Z`, is Lipschitz in the mean; `L w ≠ 0` almost surely.
-/
module

public import Determinant.FirstField.Renorm
public import Determinant.RandomField.Mat
public import Determinant.RandomField.Moments

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.Second

variable {N J : ℕ}

/-- The random map `N^(-1/2) Z`. -/
def fieldL (Z : Mat N J) : Vec J →L[ℝ] Vec N := (√(N : ℝ))⁻¹ • mat Z

/-- The value of `fieldL Z`. -/
theorem fieldL_apply (Z : Mat N J) (y : Vec J) : fieldL Z y = (√(N : ℝ))⁻¹ • mat Z y := rfl

/-- `fieldL` is measurable. -/
theorem measurable_fieldL : Measurable (fieldL (N := N) (J := J)) := by
  have : Continuous (fieldL (N := N) (J := J)) := by
    unfold fieldL
    fun_prop
  exact this.measurable

/-- A Gaussian vector is almost surely not zero. -/
theorem stdGaussian_singleton_zero (hN : 0 < N) : stdGaussian (Vec N) {0} = 0 := by
  set a : Vec N := EuclideanSpace.single ⟨0, hN⟩ 1 with ha
  have ha1 : ‖a‖ = 1 := by simp [ha]
  have hsub : ({0} : Set (Vec N)) ⊆ innerSL ℝ a ⁻¹' {0} := by
    rintro x rfl; simp
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (innerSL ℝ a).continuous.measurable (measurableSet_singleton 0),
    IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, innerSL_apply_norm, ha1]
  have : (1 ^ 2 : ℝ).toNNReal ≠ 0 := by simp
  have := nullSingletonClass_gaussianReal
    (μ := ∫ x, innerSL ℝ a x ∂stdGaussian (Vec N)) this
  exact measure_singleton 0

/-- `Z y` is a measurable function of `Z`. -/
theorem measurable_mat_flip (y : Vec J) : Measurable fun Z : Mat N J => mat Z y :=
  ((mat (N := N) (J := J)).flip y).continuous.measurable

/-- `Z y ≠ 0` almost surely, for each fixed unit vector `y`. -/
theorem ae_mat_ne_zero' (hN : 0 < N) {y : Vec J} (hy : ‖y‖ = 1) :
    ∀ᵐ Z ∂stdGaussian (Mat N J), mat Z y ≠ 0 := by
  have h1 := stdGaussian_singleton_zero hN
  rw [← map_mat hy, Measure.map_apply (measurable_mat_flip y) (measurableSet_singleton 0)] at h1
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact h1

/-- `Z y ≠ 0` almost surely, for each fixed vector `y ≠ 0`. -/
theorem ae_mat_ne_zero (hN : 0 < N) {y : Vec J} (hy : y ≠ 0) :
    ∀ᵐ Z ∂stdGaussian (Mat N J), mat Z y ≠ 0 := by
  have h1 : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  filter_upwards [ae_mat_ne_zero' hN h1] with Z hZ h0
  exact hZ (by rw [map_smul, h0, smul_zero])

/-- A positive factor of `L` does not change `renorm L`. -/
theorem renorm_smul_left {c : ℝ} (hc : 0 < c) (L : Vec J →L[ℝ] Vec N) (y : Vec J) :
    renorm (c • L) y = renorm L y := by
  have h1 : (c • L) y = c • L y := rfl
  rw [renorm, renorm, h1, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, mul_comm c ‖L y‖, mul_div_mul_right _ _ hc.ne']

/-- The square of the difference, for one matrix. -/
theorem sq_norm_renorm_sub_le (hN : 0 < N) (L : Vec J →L[ℝ] Vec N) {y y' : Vec J}
    (h : L y ≠ 0) (h' : L y' ≠ 0) (hD : y - y' ≠ 0) :
    ‖renorm L y - renorm L y'‖ ^ 2 ≤ 2 * ‖y - y'‖ ^ 2 +
      (8 * ‖y - y'‖ ^ 2 / (N : ℝ) ^ 2 * ‖L (‖y - y'‖⁻¹ • (y - y'))‖ ^ 4 +
        8 * ‖y - y'‖ ^ 2 * (N : ℝ) ^ 2 * (‖L (‖y‖⁻¹ • y)‖ ^ 4)⁻¹) := by
  have hy : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => h (by simp [h0])
  have hd : 0 < ‖y - y'‖ := norm_pos_iff.2 hD
  have hk : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h1 := norm_renorm_sub_le L h h'
  have hp : 0 < ‖L (‖y‖⁻¹ • y)‖ := by
    rw [map_smul, norm_smul, norm_inv, norm_norm]
    exact mul_pos (inv_pos.2 hy) (norm_pos_iff.2 h)
  have h2 : ‖L (y - y')‖ = ‖y - y'‖ * ‖L (‖y - y'‖⁻¹ • (y - y'))‖ := by
    rw [map_smul, norm_smul, norm_inv, norm_norm, mul_inv_cancel_left₀ hd.ne']
  set d := ‖y - y'‖ with hddef
  set p := ‖L (‖y‖⁻¹ • y)‖ with hpdef
  set q := ‖L (d⁻¹ • (y - y'))‖ with hqdef
  have h3 : ‖renorm L y - renorm L y'‖ ≤ d + 2 * (d * q) / p := by
    refine h1.trans (add_le_add (abs_norm_sub_norm_le _ _) ?_)
    rw [h2]
    exact div_le_div_of_nonneg_left (by positivity) hp (le_add_of_nonneg_right (norm_nonneg _))
  have h4 : ‖renorm L y - renorm L y'‖ ^ 2 ≤ 2 * d ^ 2 + 8 * d ^ 2 * (q ^ 2 * (p ^ 2)⁻¹) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    have h5 : 8 * d ^ 2 * (q ^ 2 * (p ^ 2)⁻¹) = 2 * (2 * (d * q) / p) ^ 2 := by
      field_simp; ring
    rw [h5]
    nlinarith [sq_nonneg (d - 2 * (d * q) / p)]
  refine h4.trans (add_le_add le_rfl ?_)
  have h6 : q ^ 2 * (p ^ 2)⁻¹ ≤ 1 / (N : ℝ) ^ 2 * q ^ 4 + (N : ℝ) ^ 2 * (p ^ 4)⁻¹ := by
    set k := (N : ℝ) ^ 2
    have h7 : 1 / k * q ^ 4 + k * (p ^ 4)⁻¹ - q ^ 2 * (p ^ 2)⁻¹ =
        1 / k * ((q ^ 2 - k / 2 * (p ^ 2)⁻¹) ^ 2 + 3 / 4 * (k * (p ^ 2)⁻¹) ^ 2) := by
      field_simp; ring
    have h8 : 0 ≤ 1 / k * ((q ^ 2 - k / 2 * (p ^ 2)⁻¹) ^ 2 + 3 / 4 * (k * (p ^ 2)⁻¹) ^ 2) := by
      positivity
    linarith
  calc 8 * d ^ 2 * (q ^ 2 * (p ^ 2)⁻¹)
      ≤ 8 * d ^ 2 * (1 / (N : ℝ) ^ 2 * q ^ 4 + (N : ℝ) ^ 2 * (p ^ 4)⁻¹) := by gcongr
    _ = _ := by ring

/-- `renorm (N^(-1/2) Z)` is Lipschitz in the mean, with a universal constant. -/
theorem mean_lipschitz : ∃ C : ℝ, ∀ N J : ℕ, 12 ≤ N → ∀ y y' : Vec J,
    ∫⁻ Z, ‖renorm (fieldL Z) y - renorm (fieldL Z) y'‖ₑ ^ 2 ∂stdGaussian (Mat N J) ≤
      ENNReal.ofReal (C * ‖y - y'‖ ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := lintegral_norm_pow_four
  obtain ⟨C₂, hC₂⟩ := lintegral_inv_norm_pow 2
  refine ⟨2 + (8 * C₁ + 8 * |C₂|), fun N J hN y y' => ?_⟩
  have hN0 : 0 < N := by omega
  have hr : 0 < (√(N : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hN0))
  have hk : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  simp only [fieldL, renorm_smul_left hr]
  have hsq : ∀ v : Vec N, ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [hsq]
  have hC : 1 ≤ 2 + (8 * C₁ + 8 * |C₂|) := by have := abs_nonneg C₂; linarith
  have htriv : ∀ z : Vec J, ∫⁻ Z : Mat N J, ENNReal.ofReal (‖renorm (mat Z) z‖ ^ 2)
      ∂stdGaussian (Mat N J) ≤ ENNReal.ofReal ((2 + (8 * C₁ + 8 * |C₂|)) * ‖z‖ ^ 2) := by
    intro z
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (‖z‖ ^ 2)) fun Z =>
      ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (norm_renorm_le _ _) 2)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hC)
  have hzero : ∀ L : Vec J →L[ℝ] Vec N, renorm L 0 = 0 := fun L => by simp [renorm]
  by_cases hy : y = 0
  · subst hy
    simpa [hzero, norm_neg] using htriv y'
  by_cases hy' : y' = 0
  · subst hy'
    simpa [hzero] using htriv y
  by_cases hD : y - y' = 0
  · rw [sub_eq_zero.1 hD]; simp
  have hu : ∀ z : Vec J, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  set d := ‖y - y'‖ with hd
  calc ∫⁻ Z : Mat N J, ENNReal.ofReal (‖renorm (mat Z) y - renorm (mat Z) y'‖ ^ 2)
        ∂stdGaussian (Mat N J)
      ≤ ∫⁻ Z : Mat N J, (ENNReal.ofReal (2 * d ^ 2) +
          (ENNReal.ofReal (8 * d ^ 2 / (N : ℝ) ^ 2) *
              ENNReal.ofReal (‖mat Z (d⁻¹ • (y - y'))‖ ^ 4) +
            ENNReal.ofReal (8 * d ^ 2 * (N : ℝ) ^ 2) *
              ENNReal.ofReal ((‖mat Z (‖y‖⁻¹ • y)‖ ^ 4)⁻¹))) ∂stdGaussian (Mat N J) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mat_ne_zero hN0 hy, ae_mat_ne_zero hN0 hy'] with Z h1 h2
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_norm_renorm_sub_le hN0 (mat Z) h1 h2 hD)
    _ = ENNReal.ofReal (2 * d ^ 2) + (ENNReal.ofReal (8 * d ^ 2 / (N : ℝ) ^ 2) *
          (∫⁻ g, ENNReal.ofReal (‖g‖ ^ 4) ∂stdGaussian (Vec N)) +
        ENNReal.ofReal (8 * d ^ 2 * (N : ℝ) ^ 2) *
          (∫⁻ g, ENNReal.ofReal ((‖g‖ ^ 4)⁻¹) ∂stdGaussian (Vec N))) := by
        have m1 : Measurable fun g : Vec N => ENNReal.ofReal (‖g‖ ^ 4) := by fun_prop
        have m2 : Measurable fun g : Vec N => ENNReal.ofReal ((‖g‖ ^ 4)⁻¹) := by fun_prop
        have m1' := m1.comp (measurable_mat_flip (N := N) (d⁻¹ • (y - y')))
        have m2' := m2.comp (measurable_mat_flip (N := N) (‖y‖⁻¹ • y))
        simp only [Function.comp_def] at m1' m2'
        rw [lintegral_add_left measurable_const, lintegral_add_left (m1'.const_mul _),
          lintegral_const, measure_univ, mul_one, lintegral_const_mul _ m1',
          lintegral_const_mul _ m2', lintegral_mat (hu _ hD) m1, lintegral_mat (hu _ hy) m2]
    _ ≤ ENNReal.ofReal (2 * d ^ 2) + (ENNReal.ofReal (8 * d ^ 2 / (N : ℝ) ^ 2) *
          ENNReal.ofReal (C₁ * (N : ℝ) ^ 2) +
        ENNReal.ofReal (8 * d ^ 2 * (N : ℝ) ^ 2) * ENNReal.ofReal (|C₂| / (N : ℝ) ^ 2)) := by
        gcongr
        · exact hC₁ N
        · refine (hC₂ N (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
          exact le_abs_self C₂
    _ = ENNReal.ofReal ((2 + (8 * C₁ + 8 * |C₂|)) * d ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp

end Determinant.Second
