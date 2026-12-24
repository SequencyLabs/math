/-
The mean of two fields: length, Gram form, energy and slack.
-/
module

public import Determinant.Join

/-!
# The mean of two fields

For `Y₁`, `Y₂` with Gram forms at most one the field `meanF Y₁ Y₂ = (Y₁, Y₂) / √2` has
`|meanF|² = (|Y₁|² + |Y₂|²) / 2`, Gram form at most one, half the sum of the energies, and
`slackMass (meanF Y₁ Y₂) ≥ (∫ |Y₁|² - ∫ |Y₂|²) / 4`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n m : ℕ} {Y₁ : Rd d → Vec n} {Y₂ : Rd d → Vec m}

/-- The field `(Y₁, Y₂) / √2`. -/
def meanF (Y₁ : Rd d → Vec n) (Y₂ : Rd d → Vec m) (x : Rd d) : Vec (n + m) :=
  (√2)⁻¹ • joinF Y₁ Y₂ x

/-- `(1/√2)² = 1/2`. -/
theorem inv_sqrt_two_sq : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

/-- The mean of measurable fields is measurable. -/
theorem measurable_meanF (h₁ : Measurable Y₁) (h₂ : Measurable Y₂) : Measurable (meanF Y₁ Y₂) :=
  (measurable_joinF h₁ h₂).const_smul (√2)⁻¹

/-- The mean of fields in `L²` is in `L²`. -/
theorem memLp_meanF (h₁ : MemLp Y₁ 2 volume) (h₂ : MemLp Y₂ 2 volume) :
    MemLp (meanF Y₁ Y₂) 2 volume := (memLp_joinF h₁ h₂).const_smul (√2)⁻¹

/-- The length of the mean. -/
theorem norm_meanF_sq (Y₁ : Rd d → Vec n) (Y₂ : Rd d → Vec m) (x : Rd d) :
    ‖meanF Y₁ Y₂ x‖ ^ 2 = (‖Y₁ x‖ ^ 2 + ‖Y₂ x‖ ^ 2) / 2 := by
  rw [meanF, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_sqrt_two_sq, norm_joinF_sq]
  ring

/-- The energy of the mean. -/
theorem energy_meanF (h₁ : MemLp Y₁ 2 volume) (h₂ : MemLp Y₂ 2 volume) :
    energy (meanF Y₁ Y₂) = ENNReal.ofReal (1 / 2) * (energy Y₁ + energy Y₂) := by
  have h := energy_const_smul (memLp_joinF h₁ h₂) (√2)⁻¹
  rw [inv_sqrt_two_sq, energy_joinF] at h
  exact h

/-- The Gram form of the mean is at most one. -/
theorem gram_meanF (h₁ : MemLp Y₁ 2 volume) (h₂ : MemLp Y₂ 2 volume)
    (hG₁ : ∀ a : Vec n, ∫ x, ⟪a, Y₁ x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2)
    (hG₂ : ∀ b : Vec m, ∫ x, ⟪b, Y₂ x⟫_ℝ ^ 2 ≤ ‖b‖ ^ 2) (w : Vec (n + m)) :
    ∫ x, ⟪w, meanF Y₁ Y₂ x⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_joinV w
  have hi₁ := integrable_inner_field_sq h₁ a
  have hi₂ := integrable_inner_field_sq h₂ b
  calc ∫ x, ⟪joinV a b, meanF Y₁ Y₂ x⟫_ℝ ^ 2
      ≤ ∫ x, (⟪a, Y₁ x⟫_ℝ ^ 2 + ⟪b, Y₂ x⟫_ℝ ^ 2) := by
        refine integral_mono (integrable_inner_field_sq (memLp_meanF h₁ h₂) _) (hi₁.add hi₂)
          fun x => ?_
        simp only [meanF, inner_smul_right, mul_pow, inv_sqrt_two_sq, inner_joinV_joinF]
        nlinarith [sq_nonneg (⟪a, Y₁ x⟫_ℝ - ⟪b, Y₂ x⟫_ℝ)]
    _ = (∫ x, ⟪a, Y₁ x⟫_ℝ ^ 2) + ∫ x, ⟪b, Y₂ x⟫_ℝ ^ 2 := integral_add hi₁ hi₂
    _ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := add_le_add (hG₁ a) (hG₂ b)
    _ = ‖joinV a b‖ ^ 2 := (norm_joinV_sq a b).symm

/-- The sum of the squares of the Gram matrix of `(Y₁, Y₂)`. -/
theorem sum_gram_joinF_sq_le (h₁ : MemLp Y₁ 2 volume) (h₂ : MemLp Y₂ 2 volume)
    (hG₁ : ∀ a : Vec n, ∫ x, ⟪a, Y₁ x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2)
    (hG₂ : ∀ b : Vec m, ∫ x, ⟪b, Y₂ x⟫_ℝ ^ 2 ≤ ‖b‖ ^ 2) :
    ∑ k, ∑ l, (∫ x, joinF Y₁ Y₂ x k * joinF Y₁ Y₂ x l) ^ 2 ≤
      (∫ x, ‖Y₁ x‖ ^ 2) + 3 * ∫ x, ‖Y₂ x‖ ^ 2 := by
  have e1 : ∑ i, ∑ i', (∫ x, Y₁ x i * Y₁ x i') ^ 2 ≤ ∫ x, ‖Y₁ x‖ ^ 2 := by
    rw [integral_norm_sq_eq_sum h₁]
    exact Finset.sum_le_sum fun i _ => sum_gram_sq_le h₁ hG₁ i
  have e2 : ∑ j, ∑ j', (∫ x, Y₂ x j * Y₂ x j') ^ 2 ≤ ∫ x, ‖Y₂ x‖ ^ 2 := by
    rw [integral_norm_sq_eq_sum h₂]
    exact Finset.sum_le_sum fun j _ => sum_gram_sq_le h₂ hG₂ j
  have e3 : ∑ j, ∑ i, (∫ x, Y₂ x j * Y₁ x i) ^ 2 ≤ ∫ x, ‖Y₂ x‖ ^ 2 := by
    rw [integral_norm_sq_eq_sum h₂]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := sum_integral_mul_sq_le h₁ zero_le_one (fun a => by simpa using hG₁ a)
      (memLp_component h₂ j)
    rwa [one_mul] at h
  have e4 : ∑ i, ∑ j, (∫ x, Y₁ x i * Y₂ x j) ^ 2 = ∑ j, ∑ i, (∫ x, Y₂ x j * Y₁ x i) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm]
  simp only [Fin.sum_univ_add, joinF_castAdd, joinF_natAdd, Finset.sum_add_distrib]
  linarith

/-- **The slack of the mean** of two fields with different masses. -/
theorem le_slackMass_meanF (h₁ : MemLp Y₁ 2 volume) (h₂ : MemLp Y₂ 2 volume)
    (hG₁ : ∀ a : Vec n, ∫ x, ⟪a, Y₁ x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2)
    (hG₂ : ∀ b : Vec m, ∫ x, ⟪b, Y₂ x⟫_ℝ ^ 2 ≤ ‖b‖ ^ 2) :
    ((∫ x, ‖Y₁ x‖ ^ 2) - ∫ x, ‖Y₂ x‖ ^ 2) / 4 ≤ slackMass (meanF Y₁ Y₂) := by
  have e1 : ∫ x, ‖meanF Y₁ Y₂ x‖ ^ 2 = ((∫ x, ‖Y₁ x‖ ^ 2) + ∫ x, ‖Y₂ x‖ ^ 2) / 2 := by
    simp_rw [norm_meanF_sq]
    rw [integral_div, integral_add h₁.norm.integrable_sq h₂.norm.integrable_sq]
  have e2 (k l : Fin (n + m)) : (∫ x, meanF Y₁ Y₂ x k * meanF Y₁ Y₂ x l) ^ 2 =
      1 / 4 * (∫ x, joinF Y₁ Y₂ x k * joinF Y₁ Y₂ x l) ^ 2 := by
    have h (x : Rd d) : meanF Y₁ Y₂ x k * meanF Y₁ Y₂ x l =
        1 / 2 * (joinF Y₁ Y₂ x k * joinF Y₁ Y₂ x l) := by
      rw [← inv_sqrt_two_sq]
      simp only [meanF, PiLp.smul_apply, smul_eq_mul]
      ring
    simp_rw [h]
    rw [integral_const_mul]
    ring
  have e3 := sum_gram_joinF_sq_le h₁ h₂ hG₁ hG₂
  rw [slackMass, e1]
  simp_rw [e2, ← Finset.mul_sum]
  linarith

end Determinant
