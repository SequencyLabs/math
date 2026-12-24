/-
Lipschitz constants, with respect to the matrix `Z`, of functions of the field `X = N^(-1/2) Z w`.
-/
module

public import Determinant.RandomField.MeanLip
public import Determinant.RandomField.Normalize

/-!
# Functionals of the random field

`fieldL Z (w x)` is the field.  If the Gram matrix of `w` is at most `η`, then
`Z ↦ fieldL Z ∘ w` is Lipschitz with constant `(η / N)^(1/2)` from matrices to `L²(μ; ℝᴺ)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.Second

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N J : ℕ}
  {w : Ω → Vec J} {v : Ω → Vec N} {η : ℝ}

/-- The field is linear in `Z`. -/
theorem fieldL_sub (Z Z' : Mat N J) (y : Vec J) :
    fieldL Z y - fieldL Z' y = (√(N : ℝ))⁻¹ • mat (Z - Z') y := by
  rw [fieldL_apply, fieldL_apply, ← smul_sub, map_sub]
  rfl

/-- The field is measurable, for each `Z`. -/
theorem measurable_field (hw : Measurable w) (Z : Mat N J) :
    Measurable fun x => fieldL Z (w x) := (fieldL Z).continuous.measurable.comp hw

omit [MeasurableSpace Ω] in
/-- The field is bounded, for each `Z`. -/
theorem norm_field_le (hw1 : ∀ x, ‖w x‖ = 1) (Z : Mat N J) (x : Ω) :
    ‖fieldL Z (w x)‖ ≤ ‖fieldL Z‖ := by
  simpa [hw1 x] using (fieldL Z).le_opNorm (w x)

section

variable (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1)
include hw hw1

/-- The field is square integrable. -/
theorem memLp_field (Z : Mat N J) : MemLp (fun x => fieldL Z (w x)) 2 μ :=
  memLp_of_bdd (measurable_field hw Z) _ (norm_field_le hw1 Z)

/-- The components of the field are square integrable. -/
theorem memLp_inner_field (Z : Mat N J) (a : Vec N) :
    MemLp (fun x => ⟪a, fieldL Z (w x)⟫_ℝ) 2 μ := by
  have := measurable_field (N := N) hw Z
  refine memLp_of_bdd (by fun_prop) (‖a‖ * ‖fieldL Z‖) fun x => ?_
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_field_le hw1 Z x) (norm_nonneg _))

variable (hη0 : 0 ≤ η) (hη : ∀ b : Vec J, ∫ x, ⟪b, w x⟫_ℝ ^ 2 ∂μ ≤ η * ‖b‖ ^ 2)
include hη0 hη

/-- The field is Lipschitz in `L²`. -/
theorem l2_field_sub_le (Z Z' : Mat N J) :
    l2 μ (fun x => ‖fieldL Z (w x) - fieldL Z' (w x)‖) ≤ √η * (√(N : ℝ))⁻¹ * ‖Z - Z'‖ := by
  have h0 : 0 ≤ (√(N : ℝ))⁻¹ := by positivity
  simp only [fieldL_sub, norm_smul, Real.norm_of_nonneg h0]
  rw [l2_const_mul, abs_of_nonneg h0]
  calc (√(N : ℝ))⁻¹ * l2 μ (fun x => ‖mat (Z - Z') (w x)‖)
      ≤ (√(N : ℝ))⁻¹ * (√η * ‖Z - Z'‖) := by
        gcongr
        exact l2_norm_mat_le hw hw1 hη0 hη _
    _ = _ := by ring

/-- The components of the field are Lipschitz in `L²`. -/
theorem l2_inner_field_sub_le {a : Vec N} (ha : ‖a‖ = 1) (Z Z' : Mat N J) :
    l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ - ⟪a, fieldL Z' (w x)⟫_ℝ) ≤
      √η * (√(N : ℝ))⁻¹ * ‖Z - Z'‖ := by
  refine le_trans ?_ (l2_field_sub_le hw hw1 hη0 hη Z Z')
  refine l2_mono ((memLp_field hw hw1 Z).sub (memLp_field hw hw1 Z')).norm fun x => ?_
  rw [← inner_sub_right, abs_norm]
  simpa [ha] using abs_real_inner_le_norm a (fieldL Z (w x) - fieldL Z' (w x))

/-- The `L²` norm of a 1-Lipschitz function of `a · X`. -/
theorem lipschitz_l2_comp {φ : ℝ → ℝ} (hφ : ∀ y y', |φ y - φ y'| ≤ |y - y'|) (hφ0 : φ 0 = 0)
    (hφm : Measurable φ) {a : Vec N} (ha : ‖a‖ = 1) (Z Z' : Mat N J) :
    |l2 μ (fun x => φ ⟪a, fieldL Z (w x)⟫_ℝ) - l2 μ (fun x => φ ⟪a, fieldL Z' (w x)⟫_ℝ)| ≤
      √η * (√(N : ℝ))⁻¹ * ‖Z - Z'‖ := by
  have hm : ∀ Z : Mat N J, MemLp (fun x => φ ⟪a, fieldL Z (w x)⟫_ℝ) 2 μ := fun Z => by
    have h1 := measurable_field (N := N) hw Z
    refine (memLp_inner_field hw hw1 Z a).mono
      (hφm.comp (by fun_prop : Measurable fun x => ⟪a, fieldL Z (w x)⟫_ℝ)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    have := hφ ⟪a, fieldL Z (w x)⟫_ℝ 0
    rwa [hφ0, sub_zero, sub_zero] at this
  refine (abs_l2_sub_l2_le (hm Z) (hm Z')).trans
    (le_trans ?_ (l2_inner_field_sub_le hw hw1 hη0 hη ha Z Z'))
  exact l2_mono ((memLp_inner_field hw hw1 Z a).sub (memLp_inner_field hw hw1 Z' a))
    fun x => hφ _ _

/-- The cross terms `∫ (a · X) (b · v)`. -/
theorem lipschitz_cross (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    (hv2 : ∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2) {a b : Vec N} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (Z Z' : Mat N J) :
    |∫ x, ⟪a, fieldL Z (w x)⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ - ∫ x, ⟪a, fieldL Z' (w x)⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤
      √2 * (√η * (√(N : ℝ))⁻¹) * ‖Z - Z'‖ := by
  have mv : MemLp (fun x => ⟪b, v x⟫_ℝ) 2 μ := memLp_of_bdd (by fun_prop) 1 fun x =>
    abs_inner_le_one hb.le (hv1 x)
  have m1 := memLp_inner_field (μ := μ) hw hw1 Z a
  have m2 := memLp_inner_field (μ := μ) hw hw1 Z' a
  have i1 : Integrable (fun x => ⟪a, fieldL Z (w x)⟫_ℝ * ⟪b, v x⟫_ℝ) μ := m1.integrable_mul mv
  have i2 : Integrable (fun x => ⟪a, fieldL Z' (w x)⟫_ℝ * ⟪b, v x⟫_ℝ) μ := m2.integrable_mul mv
  rw [← integral_sub i1 i2]
  simp only [← sub_mul]
  refine (abs_integral_mul_le (m1.sub m2) mv).trans ?_
  have h1 : l2 μ (fun x => ⟪b, v x⟫_ℝ) ≤ √2 := l2_le (by positivity) (by
    rw [Real.sq_sqrt (by norm_num)]; simpa [hb] using hv2 b)
  have h2 := l2_inner_field_sub_le hw hw1 hη0 hη ha Z Z'
  calc _ ≤ (√η * (√(N : ℝ))⁻¹ * ‖Z - Z'‖) * √2 := by
        refine mul_le_mul h2 h1 l2_nonneg (by positivity)
    _ = _ := by ring

/-- Averages of functions that are Lipschitz in the value of the field. -/
theorem lipschitz_average (hN : 0 < N) (hμ : μ.real Set.univ = N) {ψ : Ω → Vec N → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hψ : ∀ x y y', |ψ x y - ψ x y'| ≤ c * ‖y - y'‖)
    (hi : ∀ Z : Mat N J, Integrable (fun x => ψ x (fieldL Z (w x))) μ) (Z Z' : Mat N J) :
    |∫ x, ψ x (fieldL Z (w x)) ∂μ - ∫ x, ψ x (fieldL Z' (w x)) ∂μ| ≤ c * √η * ‖Z - Z'‖ := by
  have hm := ((memLp_field (N := N) (μ := μ) hw hw1 Z).sub (memLp_field hw hw1 Z')).norm
  have hr : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  rw [← integral_sub (hi Z) (hi Z')]
  calc |∫ x, (ψ x (fieldL Z (w x)) - ψ x (fieldL Z' (w x))) ∂μ|
      ≤ ∫ x, |ψ x (fieldL Z (w x)) - ψ x (fieldL Z' (w x))| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, c * |‖fieldL Z (w x) - fieldL Z' (w x)‖| ∂μ := by
        refine integral_mono ((hi Z).sub (hi Z')).abs
          ((hm.integrable (by norm_num)).abs.const_mul c) fun x => ?_
        dsimp only
        rw [abs_norm]
        exact hψ x _ _
    _ = c * ∫ x, |‖fieldL Z (w x) - fieldL Z' (w x)‖| ∂μ := integral_const_mul _ _
    _ ≤ c * (√(N : ℝ) * (√η * (√(N : ℝ))⁻¹ * ‖Z - Z'‖)) := by
        gcongr
        refine (integral_abs_le hm).trans ?_
        rw [hμ]
        gcongr
        exact l2_field_sub_le hw hw1 hη0 hη Z Z'
    _ = _ := by field_simp

end

end Determinant.Second
