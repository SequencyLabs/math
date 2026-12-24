/-
Concentration of Lipschitz functions of a standard Gaussian vector.
-/
module

public import Determinant.Defs
import Determinant.Gaussian.ExpMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Determinant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `π² ≤ 10`. -/
theorem pi_sq_le_ten : Real.pi ^ 2 ≤ 10 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  nlinarith

/-- **Gaussian concentration** (Maurey, Pisier). -/
theorem stdGaussian_concentration {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) {t : ℝ}
    (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t ≤ |f x - ∫ y, f y ∂stdGaussian E|} ≤
      2 * Real.exp (-t ^ 2 / (5 * (l : ℝ) ^ 2)) := by
  rcases (zero_le : 0 ≤ l).eq_or_lt with rfl | hl
  · refine measureReal_le_one.trans ?_
    simp
  have hl' : (0 : ℝ) < l := hl
  have h := hasSubgaussianMGF_lipschitz hf
  set m := ∫ y, f y ∂stdGaussian E
  have h1 := h.measure_ge_le ht
  have h2 := h.neg.measure_ge_le ht
  have hsub : {x | t ≤ |f x - m|} ⊆ {x | t ≤ f x - m} ∪ {x | t ≤ (-fun x => f x - m) x} :=
    fun x hx => by simpa [le_abs] using hx
  have he : Real.exp (-t ^ 2 / (2 * (Real.pi / 2 * l) ^ 2)) ≤
      Real.exp (-t ^ 2 / (5 * (l : ℝ) ^ 2)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    have := Real.pi_pos
    refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
    have := mul_le_mul_of_nonneg_right pi_sq_le_ten (sq_nonneg (l : ℝ))
    nlinarith
  calc (stdGaussian E).real {x | t ≤ |f x - m|}
      ≤ (stdGaussian E).real {x | t ≤ f x - m} +
          (stdGaussian E).real {x | t ≤ (-fun x => f x - m) x} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-t ^ 2 / (5 * (l : ℝ) ^ 2)) + Real.exp (-t ^ 2 / (5 * (l : ℝ) ^ 2)) :=
        add_le_add (h1.trans he) (h2.trans he)
    _ = _ := (two_mul _).symm

/-- A Lipschitz function is square integrable for the Gaussian measure. -/
theorem integrable_sq_of_lipschitz {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) :
    MemLp f 2 (stdGaussian E) :=
  memLp_of_lipschitz hf 2 (by simp)

/-- The variance of a Lipschitz function. -/
theorem stdGaussian_variance_le {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) :
    ∫ x, (f x - ∫ y, f y ∂stdGaussian E) ^ 2 ∂stdGaussian E ≤ 10 * (l : ℝ) ^ 2 := by
  rcases (zero_le : 0 ≤ l).eq_or_lt with rfl | hl
  · have hconst : ∀ x, f x = f 0 := fun x => by
      have := hf.dist_le_mul x 0
      rw [NNReal.coe_zero, zero_mul] at this
      exact dist_le_zero.1 this
    simp [hconst]
  have hl' : (0 : ℝ) < l := hl
  have hpi := Real.pi_pos
  have h := integral_sq_le_of_hasSubgaussianMGF (hasSubgaussianMGF_lipschitz hf)
    (show (0 : ℝ) < (Real.pi / 2 * l) ^ 2 by positivity)
  refine h.trans ?_
  change 2 * (Real.exp 1 - 1) * (Real.pi / 2 * l) ^ 2 ≤ _
  have h1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  calc 2 * (Real.exp 1 - 1) * (Real.pi / 2 * l) ^ 2 ≤ 2 * 2 * (Real.pi / 2 * l) ^ 2 := by gcongr
    _ = Real.pi ^ 2 * (l : ℝ) ^ 2 := by ring
    _ ≤ 10 * (l : ℝ) ^ 2 := by
        gcongr
        exact pi_sq_le_ten

end Determinant
