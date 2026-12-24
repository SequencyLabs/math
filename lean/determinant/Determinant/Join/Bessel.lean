/-
Bessel's inequality for real vector fields, and the Gram form in coordinates.
-/
module

public import Determinant.Correction.L2
public import Determinant.Energy.Basic

/-!
# Bessel's inequality for a vector field

If `∫ ⟪a, V x⟫² dx ≤ η |a|²` for all `a`, then `∑_k (∫ f V_k)² ≤ η ∫ f²` for every real `f ∈ L²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n : ℕ} {V : Rd d → Vec n}

/-- `⟪a, v⟫ = ∑ a_k v_k`. -/
theorem inner_eq_sum_mul (a v : Vec n) : ⟪a, v⟫_ℝ = ∑ k, a k * v k := by
  simp [PiLp.inner_apply, mul_comm]

/-- `⟪a, V x⟫²` is integrable. -/
theorem integrable_inner_field_sq (hV : MemLp V 2 volume) (a : Vec n) :
    Integrable fun x => ⟪a, V x⟫_ℝ ^ 2 := (hV.const_inner (𝕜 := ℝ) a).integrable_sq

/-- Products of two components are integrable. -/
theorem integrable_component_mul (hV : MemLp V 2 volume) (k l : Fin n) :
    Integrable fun x => V x k * V x l :=
  (memLp_component hV k).integrable_mul (memLp_component hV l)

/-- `∫ f ⟪a, V⟫ = ∑_k a_k ∫ f V_k`. -/
theorem integral_mul_inner (hV : MemLp V 2 volume) {f : Rd d → ℝ} (hf : MemLp f 2 volume)
    (a : Vec n) : ∫ x, f x * ⟪a, V x⟫_ℝ = ∑ k, a k * ∫ x, f x * V x k := by
  have h1 (k : Fin n) : Integrable fun x => f x * V x k :=
    hf.integrable_mul (memLp_component hV k)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => (h1 k).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_eq_sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The Gram form in coordinates:** `∫ ⟪a, V⟫² = ∑_k ∑_l a_k a_l ∫ V_k V_l`. -/
theorem integral_sq_inner_eq_sum (hV : MemLp V 2 volume) (a : Vec n) :
    ∫ x, ⟪a, V x⟫_ℝ ^ 2 = ∑ k, ∑ l, a k * a l * ∫ x, V x k * V x l := by
  simp_rw [← integral_const_mul]
  have h1 (k l : Fin n) := (integrable_component_mul hV k l).const_mul (a k * a l)
  simp_rw [← integral_finsetSum _ fun l _ => h1 _ l]
  rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => h1 k l]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_eq_sum_mul]
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `∫ |V|² = ∑_k ∫ V_k²`. -/
theorem integral_norm_sq_eq_sum (hV : MemLp V 2 volume) :
    ∫ x, ‖V x‖ ^ 2 = ∑ k, ∫ x, V x k ^ 2 := by
  rw [← integral_finsetSum _ fun k _ => (memLp_component hV k).integrable_sq]
  exact integral_congr_ae (.of_forall fun x => EuclideanSpace.real_norm_sq_eq _)

/-- **Bessel's inequality for real fields.** -/
theorem sum_integral_mul_sq_le (hV : MemLp V 2 volume) {η : ℝ} (hη : 0 ≤ η)
    (hG : ∀ a : Vec n, ∫ x, ⟪a, V x⟫_ℝ ^ 2 ≤ η * ‖a‖ ^ 2) {f : Rd d → ℝ}
    (hf : MemLp f 2 volume) : ∑ k, (∫ x, f x * V x k) ^ 2 ≤ η * ∫ x, f x ^ 2 := by
  set a : Vec n := WithLp.toLp 2 fun k => ∫ x, f x * V x k with ha
  set I : ℝ := ∫ x, f x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have h1 : ∑ k, (∫ x, f x * V x k) ^ 2 = ‖a‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq a).symm
  have h2 : ‖a‖ ^ 2 = ∫ x, f x * ⟪a, V x⟫_ℝ := by
    rw [integral_mul_inner hV hf, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => sq _
  have h3 : SqBound volume f √I := ⟨Real.sqrt_nonneg _, hf, (Real.sq_sqrt hI0).ge⟩
  have h4 : SqBound volume (fun x => ⟪a, V x⟫_ℝ) (√η * ‖a‖) :=
    ⟨by positivity, hV.const_inner (𝕜 := ℝ) a, by
      rw [mul_pow, Real.sq_sqrt hη]
      exact hG a⟩
  have h5 : ‖a‖ ^ 2 ≤ √I * (√η * ‖a‖) := by
    rw [h2]
    exact (le_abs_self _).trans (h3.abs_integral_mul_le h4)
  rw [h1]
  have h6 : ‖a‖ ≤ √η * √I := by
    rcases (norm_nonneg a).eq_or_lt with h7 | h7
    · rw [← h7]
      positivity
    · refine le_of_mul_le_mul_right ?_ h7
      linarith [sq ‖a‖]
  calc ‖a‖ ^ 2 ≤ (√η * √I) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    _ = η * I := by rw [mul_pow, Real.sq_sqrt hη, Real.sq_sqrt hI0]

end Determinant
