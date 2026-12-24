/-
Means over the Gaussian matrix `Z` of integrals of functions of the field `X = N^(-1/2) Z w`.
-/
module

public import Determinant.RandomField.Functionals
public import Determinant.RandomField.Radius

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.Second

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A nonnegative Lipschitz function: a bound of the mean from a bound with `∫⁻`. -/
theorem integral_le_of_lintegral_le {F : E → ℝ} {l c : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hF : ∀ z z', |F z - F z'| ≤ l * ‖z - z'‖) (h0 : ∀ z, 0 ≤ F z)
    (h : ∫⁻ z, ENNReal.ofReal (F z) ∂stdGaussian E ≤ ENNReal.ofReal c) :
    ∫ z, F z ∂stdGaussian E ≤ c := by
  have hm := integrable_sq_of_lipschitz (lipschitzWith_of_abs_sub_le hl hF)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc h

/-- The square of the mean and the mean of the square of a Lipschitz function. -/
theorem sq_integral_lipschitz {F : E → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hF : ∀ z z', |F z - F z'| ≤ l * ‖z - z'‖) :
    (∫ z, F z ∂stdGaussian E) ^ 2 ≤ ∫ z, F z ^ 2 ∂stdGaussian E ∧
      ∫ z, F z ^ 2 ∂stdGaussian E - 10 * l ^ 2 ≤ (∫ z, F z ∂stdGaussian E) ^ 2 := by
  have hL := lipschitzWith_of_abs_sub_le hl hF
  have hm := integrable_sq_of_lipschitz hL
  have hv := stdGaussian_variance_le hL
  rw [Real.coe_toNNReal l hl] at hv
  set m := ∫ z, F z ∂stdGaussian E with hmdef
  have hi := hm.integrable (by norm_num)
  have h2 : ∫ z, (F z - m) ^ 2 ∂stdGaussian E = ∫ z, F z ^ 2 ∂stdGaussian E - m ^ 2 := by
    have h3 : ∀ z : E, (F z - m) ^ 2 = F z ^ 2 - (2 * m * F z - m ^ 2) := fun z => by ring
    simp_rw [h3]
    have h4 : Integrable (fun z : E => 2 * m * F z - m ^ 2) (stdGaussian E) :=
      (hi.const_mul _).sub (integrable_const _)
    rw [integral_sub hm.integrable_sq h4,
      integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, ← hmdef]
    simp
    ring
  have h4 : 0 ≤ ∫ z, (F z - m) ^ 2 ∂stdGaussian E := integral_nonneg fun _ => sq_nonneg _
  rw [h2] at hv h4
  constructor <;> linarith

end Lipschitz

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N J : ℕ}
  {w : Ω → Vec J}

/-- The field is measurable in both variables. -/
theorem measurable_field_uncurry (hw : Measurable w) :
    Measurable fun p : Mat N J × Ω => fieldL p.1 (w p.2) := by
  have h1 : ∀ p : Mat N J × Ω, fieldL p.1 (w p.2) =
      ∑ j, (w p.2 j) • fieldL p.1 (EuclideanSpace.single j (1 : ℝ)) := fun p => by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp_rw [h1]
  have h2 : ∀ j, Measurable fun x => w x j := fun j => by fun_prop
  have h3 : ∀ j, Measurable fun Z : Mat N J => fieldL Z (EuclideanSpace.single j (1 : ℝ)) :=
    fun j => by
      have := measurable_mat_flip (N := N) (EuclideanSpace.single j (1 : ℝ))
      simp only [fieldL_apply]
      fun_prop
  have h4 : ∀ j, Measurable fun p : Mat N J × Ω => w p.2 j := fun j => (h2 j).comp measurable_snd
  have h5 : ∀ j, Measurable fun p : Mat N J × Ω =>
      fieldL p.1 (EuclideanSpace.single j (1 : ℝ)) := fun j => (h3 j).comp measurable_fst
  fun_prop

/-- Fubini: at each point the field has the law of `N^(-1/2) g`. -/
theorem lintegral_field (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1) {Φ : Ω → Vec N → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ Z : Mat N J, ∫⁻ x, Φ x (fieldL Z (w x)) ∂μ ∂stdGaussian (Mat N J) =
      ∫⁻ x, ∫⁻ g, Φ x ((√(N : ℝ))⁻¹ • g) ∂stdGaussian (Vec N) ∂μ := by
  have h1 := measurable_field_uncurry (N := N) hw
  have h3 : Measurable (Function.uncurry fun (Z : Mat N J) (x : Ω) => Φ x (fieldL Z (w x))) :=
    hΦ.comp (measurable_snd.prodMk h1)
  rw [lintegral_lintegral_swap h3.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h4 : Measurable fun g : Vec N => Φ x ((√(N : ℝ))⁻¹ • g) :=
    hΦ.comp (measurable_const.prodMk (by fun_prop))
  exact lintegral_mat (hw1 x) h4

/-- The mean of an integral over `Ω` of a nonnegative function of the field. -/
theorem lintegral_integral_field_le (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1)
    (hμ : μ.real Set.univ = N) {ψ : Ω → Vec N → ℝ} (hψ : Measurable (Function.uncurry ψ))
    (h0 : ∀ x y, 0 ≤ ψ x y) (hi : ∀ Z : Mat N J, Integrable (fun x => ψ x (fieldL Z (w x))) μ)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ∫⁻ g, ENNReal.ofReal (ψ x ((√(N : ℝ))⁻¹ • g)) ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal c) :
    ∫⁻ Z : Mat N J, ENNReal.ofReal (∫ x, ψ x (fieldL Z (w x)) ∂μ) ∂stdGaussian (Mat N J) ≤
      ENNReal.ofReal (c * N) := by
  have h1 : ∀ Z : Mat N J, ENNReal.ofReal (∫ x, ψ x (fieldL Z (w x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (ψ x (fieldL Z (w x))) ∂μ := fun Z =>
    ofReal_integral_eq_lintegral_ofReal (hi Z) (.of_forall fun x => h0 _ _)
  simp_rw [h1]
  rw [lintegral_field (Φ := fun x y => ENNReal.ofReal (ψ x y)) hw hw1 hψ.ennreal_ofReal]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const, ENNReal.ofReal_mul hc, ← hμ, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `E ∫ (a · X)² = 1` for a unit vector `a`. -/
theorem lintegral_gram (hN : 0 < N) (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1)
    (hμ : μ.real Set.univ = N) {a : Vec N} (ha : ‖a‖ = 1) :
    ∫⁻ Z : Mat N J, ENNReal.ofReal (∫ x, ⟪a, fieldL Z (w x)⟫_ℝ ^ 2 ∂μ) ∂stdGaussian (Mat N J) =
      1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ Z : Mat N J, ENNReal.ofReal (∫ x, ⟪a, fieldL Z (w x)⟫_ℝ ^ 2 ∂μ) =
      ∫⁻ x, ENNReal.ofReal (⟪a, fieldL Z (w x)⟫_ℝ ^ 2) ∂μ := fun Z =>
    ofReal_integral_eq_lintegral_ofReal (memLp_inner_field hw hw1 Z a).integrable_sq
      (.of_forall fun x => sq_nonneg _)
  simp_rw [h1]
  rw [lintegral_field (Φ := fun _ y => ENNReal.ofReal (⟪a, y⟫_ℝ ^ 2)) hw hw1 (by
    simp only [Function.uncurry_def]; fun_prop)]
  have h2 : ∀ g : Vec N, ENNReal.ofReal (⟪a, (√(N : ℝ))⁻¹ • g⟫_ℝ ^ 2) =
      ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (⟪a, g⟫_ℝ ^ 2) := fun g => by
    rw [← ENNReal.ofReal_mul (by positivity), real_inner_smul_right, mul_pow, inv_pow,
      Real.sq_sqrt hN'.le]
  simp_rw [h2]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_inner_sq, ha, lintegral_const,
    one_pow, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
    ← measureReal_def, hμ, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hN'.ne',
    ENNReal.ofReal_one]

/-- The mean of `(∫ (|a · X| - m)₊²)`. -/
theorem lintegral_large : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (N J : ℕ) (w : Ω → Vec J) (m : ℝ) (a : Vec N), 0 < N → 0 < m →
    Measurable w → (∀ x, ‖w x‖ = 1) → μ.real Set.univ = N → ‖a‖ = 1 →
    ∫⁻ Z : Mat N J, ENNReal.ofReal (∫ x, max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0 ^ 2 ∂μ)
      ∂stdGaussian (Mat N J) ≤ ENNReal.ofReal (C / (m ^ 2 * N)) := by
  obtain ⟨C, hC0, hC⟩ := lintegral_inner_pow_four
  refine ⟨C, hC0, fun Ω _ μ _ N J w m a hN hm hw hw1 hμ ha => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlin : ∀ Z : Mat N J, Integrable (fun x => max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0 ^ 2) μ := by
    intro Z
    have h1 := measurable_field (N := N) hw Z
    refine integrable_of_bdd (by fun_prop) (‖fieldL Z‖ ^ 2) fun x => ?_
    rw [abs_pow, abs_of_nonneg (le_max_right _ _)]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2
    have h2 := abs_real_inner_le_norm a (fieldL Z (w x))
    rw [ha, one_mul] at h2
    linarith [norm_field_le hw1 Z x]
  have key := lintegral_integral_field_le (μ := μ) (J := J) (N := N) hw hw1 hμ
    (ψ := fun _ y => max (|⟪a, y⟫_ℝ| - m) 0 ^ 2) (by
      simp only [Function.uncurry_def]; fun_prop) (fun _ _ => sq_nonneg _) hlin
    (c := C / (m ^ 2 * (N : ℝ) ^ 2)) (by positivity) fun _ => ?_
  · refine key.trans (le_of_eq ?_)
    congr 1
    field_simp
  · have hpt : ∀ g : Vec N, ENNReal.ofReal (max (|⟪a, (√(N : ℝ))⁻¹ • g⟫_ℝ| - m) 0 ^ 2) ≤
        ENNReal.ofReal (1 / (m ^ 2 * (N : ℝ) ^ 2)) * ENNReal.ofReal (⟪a, g⟫_ℝ ^ 4) := fun g => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : 1 / (m ^ 2 * (N : ℝ) ^ 2) * ⟪a, g⟫_ℝ ^ 4 =
          (|⟪a, (√(N : ℝ))⁻¹ • g⟫_ℝ| ^ 2) ^ 2 / m ^ 2 := by
        rw [real_inner_smul_right, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hN'.le]
        field_simp
      rw [e1]
      set y := |⟪a, (√(N : ℝ))⁻¹ • g⟫_ℝ|
      have hy : 0 ≤ y := abs_nonneg _
      rcases le_total y m with hym | hym
      · rw [max_eq_right (by linarith), zero_pow two_ne_zero]
        positivity
      · rw [max_eq_left (by linarith), le_div_iff₀ (by positivity)]
        have e2 : (y - m) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have e3 : m ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hm.le hym 2
        calc (y - m) ^ 2 * m ^ 2 ≤ y ^ 2 * y ^ 2 := by gcongr
          _ = _ := by ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (hC N a) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ha]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring

end Determinant.Second
