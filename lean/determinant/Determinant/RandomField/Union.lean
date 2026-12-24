/-
Concentration of finitely many Lipschitz functions of a Gaussian vector at the same time.
-/
module

public import Determinant.Gaussian.Concentration
public import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Determinant.Second

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `LipschitzWith` from an inequality with real numbers. -/
theorem lipschitzWith_of_abs_sub_le {f : E → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hf : ∀ z z', |f z - f z'| ≤ l * ‖z - z'‖) : LipschitzWith l.toNNReal f :=
  LipschitzWith.of_dist_le_mul fun z z' => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal l hl]; exact hf z z'

/-- Union bound: at most `B ^ k` functions, each `l`-Lipschitz, are all close to their means. -/
theorem union_bound {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) {l t B : ℝ} {k : ℕ} (hl : 0 < l)
    (ht : 0 ≤ t) (hB : 0 < B) (hF : ∀ i ∈ s, ∀ z z', |F i z - F i z'| ≤ l * ‖z - z'‖)
    (hs : (s.card : ℝ) ≤ B ^ k) (h : k * Real.log B + 5 ≤ t ^ 2 / (5 * l ^ 2)) :
    stdGaussian E {z | ∃ i ∈ s, t ≤ |F i z - ∫ y, F i y ∂stdGaussian E|} ≤
      ENNReal.ofReal (1 / 20) := by
  have h1 : ∀ i ∈ s, stdGaussian E {z | t ≤ |F i z - ∫ y, F i y ∂stdGaussian E|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (5 * l ^ 2))) := fun i hi => by
    have := stdGaussian_concentration (lipschitzWith_of_abs_sub_le hl.le (hF i hi)) ht
    rw [Real.coe_toNNReal l hl.le] at this
    rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussian E) _)]
    exact ENNReal.ofReal_le_ofReal this
  have h2 : {z | ∃ i ∈ s, t ≤ |F i z - ∫ y, F i y ∂stdGaussian E|} =
      ⋃ i ∈ s, {z | t ≤ |F i z - ∫ y, F i y ∂stdGaussian E|} := by ext; simp
  rw [h2]
  refine (measure_biUnion_finset_le s _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : B ^ k = Real.exp (k * Real.log B) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hB, Real.rpow_natCast]
  have h4 : Real.exp (-t ^ 2 / (5 * l ^ 2)) ≤ Real.exp (-(k * Real.log B) + -5) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div]; linarith
  have h5 : (40 : ℝ) ≤ Real.exp 5 := by
    have h6 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h7 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h7]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h6 5)
  calc (s.card : ℝ) * (2 * Real.exp (-t ^ 2 / (5 * l ^ 2)))
      ≤ Real.exp (k * Real.log B) * (2 * Real.exp (-(k * Real.log B) + -5)) := by
        rw [← h3]; gcongr
    _ = 2 * (Real.exp 5)⁻¹ := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_neg]
        field_simp
    _ ≤ 2 * (40 : ℝ)⁻¹ := by gcongr
    _ = 1 / 20 := by norm_num

end Determinant.Second
