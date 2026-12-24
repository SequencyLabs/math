/-
Reduction of the number of fractional eigenvalues by a second variation argument.
-/
module

public import Determinant.Rounding.Reduce.Variation

/-!
# Few fractional eigenvalues

Among all matrices `0 ≤ M ≤ 1` with the given trace a suitable functional has a minimiser with
`Tr (M - M²) ≤ 48`: otherwise its second variation in the directions
`√(x_k x_l) (e_k e_lᵀ + e_l e_kᵀ)` would be negative.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Determinant.Rounding

/-- Comparison of the test integrals of `C₀` with the normalised ones. -/
theorem integral_slackVal_le {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Test Ω n} (hT : T.Adm μ) {C₀ : Matrix (Fin n) (Fin n) ℝ} (c0 : C₀.PosSemidef)
    (c1 : (1 - C₀).PosSemidef) (hV : 0 < (slackMat C₀).trace) {g : Ω → ℝ} (g0 : ∀ x, 0 ≤ g x)
    (hg : ∀ x, g x ≤ 48 * (T.slackVal C₀ x / (slackMat C₀).trace)) :
    ∫ x, T.c x * g x ^ T.r ∂μ ≤
      48 ^ 6 * ∫ x, T.c x * (T.slackVal C₀ x / (slackMat C₀).trace) ^ T.r ∂μ := by
  have hb := fun x => T.slackVal_bounds c0 c1 x
  have h0 : ∀ x, 0 ≤ T.slackVal C₀ x / (slackMat C₀).trace := fun x => div_nonneg (hb x).1 hV.le
  have hi := hT.integrable ((hT.measurable_slackVal C₀).div_const (slackMat C₀).trace)
    (B := (slackMat C₀).trace⁻¹) h0 fun x => by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hb x).2 (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    mul_nonneg (hT.c_nonneg x) (pow_nonneg (g0 x) _)) (hi.const_mul _)
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : (48 : ℝ) ^ T.r ≤ 48 ^ 6 := pow_le_pow_right₀ (by norm_num) hT.le_six
  have h2 : g x ^ T.r ≤ 48 ^ 6 * (T.slackVal C₀ x / (slackMat C₀).trace) ^ T.r := by
    refine (pow_le_pow_left₀ (g0 x) (hg x) _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (h0 x) _)
  refine (mul_le_mul_of_nonneg_left h2 (hT.c_nonneg x)).trans (le_of_eq ?_)
  simp only
  ring

/-- **Reduction to few fractional eigenvalues.** -/
theorem exists_reduced (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n N : ℕ) (C₀ : Matrix (Fin n) (Fin n) ℝ), 1 ≤ N → C₀.PosSemidef → (1 - C₀).PosSemidef →
    C₀.trace = N → 0 < (C₀ - C₀ * C₀).trace →
    ∀ L : Matrix (Fin n) (Fin n) ℝ, L.PosSemidef →
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) (T : ι → Test Ω n),
      (∀ i, (T i).Adm μ) → ∀ ε : ℝ, 0 < ε →
      ∃ M : Matrix (Fin n) (Fin n) ℝ, M.PosSemidef ∧ (1 - M).PosSemidef ∧ M.trace = N ∧
        (M - M * M).trace ≤ 48 ∧
        (L * M).trace + 2 * (L * (M - M * M)).trace +
            K * ∑ i, ∫ x, (T i).c x * ((T i).val (M - C₀) x ^ 2 + (T i).slackVal M x) ^ (T i).r ∂μ ≤
          (L * C₀).trace + C * ((L * (C₀ - C₀ * C₀)).trace / √((C₀ - C₀ * C₀).trace)) +
          C * ∑ i, ∫ x, (T i).c x * ((T i).slackVal C₀ x / (C₀ - C₀ * C₀).trace) ^ (T i).r ∂μ +
          ε := by
  have h48 : √(48 : ℝ) * √48 = 48 := Real.mul_self_sqrt (by norm_num)
  have h480 : 0 < √(48 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨2 * √48 + K * 48 ^ 6, by positivity, ?_⟩
  intro n N C₀ _ c0 c1 htr hV L hL Ω ι _ _ μ T hT ε hε
  change 0 < (slackMat C₀).trace at hV
  have hK0 : 0 ≤ K := by linarith
  have hsV := Real.sqrt_pos.mpr hV
  have hl0 : 0 ≤ (L * slackMat C₀).trace := trace_mul_slack_nonneg c0 c1 hL
  -- the right side is larger than the bound with separate constants
  obtain ⟨I, hI⟩ : ∃ I, I = ∑ i, ∫ x, (T i).c x *
      ((T i).slackVal C₀ x / (slackMat C₀).trace) ^ (T i).r ∂μ := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hI]
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => mul_nonneg ((hT i).c_nonneg x)
      (pow_nonneg (div_nonneg ((T i).slackVal_bounds c0 c1 x).1 hV.le) _)
  have hR0 : 0 ≤ (L * slackMat C₀).trace / √(slackMat C₀).trace := by positivity
  suffices H : ∃ M : Matrix (Fin n) (Fin n) ℝ, M.PosSemidef ∧ (1 - M).PosSemidef ∧ M.trace = N ∧
      (slackMat M).trace ≤ 48 ∧ (L * M).trace + 2 * (L * slackMat M).trace +
        K * ∑ i, ∫ x, (T i).c x * ((T i).val (M - C₀) x ^ 2 + (T i).slackVal M x) ^ (T i).r ∂μ ≤
      (L * C₀).trace + 2 * √48 * ((L * slackMat C₀).trace / √(slackMat C₀).trace) +
        K * (48 ^ 6 * I) + ε by
    obtain ⟨M, h1, h2, h3, h4, h5⟩ := H
    refine ⟨M, h1, h2, h3, h4, h5.trans ?_⟩
    change _ ≤ (L * C₀).trace + (2 * √48 + K * 48 ^ 6) *
      ((L * slackMat C₀).trace / √(slackMat C₀).trace) + (2 * √48 + K * 48 ^ 6) * ∑ i, ∫ x,
        (T i).c x * ((T i).slackVal C₀ x / (slackMat C₀).trace) ^ (T i).r ∂μ + ε
    rw [← hI]
    have a1 : 0 ≤ K * 48 ^ 6 * ((L * slackMat C₀).trace / √(slackMat C₀).trace) := by positivity
    have a2 : 0 ≤ 2 * √48 * I := by positivity
    linarith
  rcases le_total (slackMat C₀).trace 48 with hc | hc
  · -- few fractional eigenvalues from the start
    refine ⟨C₀, c0, c1, htr, hc, ?_⟩
    have hs : √(slackMat C₀).trace ≤ √48 := Real.sqrt_le_sqrt hc
    have b1 : (L * slackMat C₀).trace ≤ √48 * ((L * slackMat C₀).trace / √(slackMat C₀).trace) := by
      rw [mul_div_assoc', le_div_iff₀ hsV, mul_comm]
      exact mul_le_mul_of_nonneg_right hs hl0
    have b2 : ∑ i, ∫ x, (T i).c x * ((T i).val (C₀ - C₀) x ^ 2 + (T i).slackVal C₀ x) ^
        (T i).r ∂μ ≤ 48 ^ 6 * I := by
      rw [hI, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hb := fun x => (T i).slackVal_bounds c0 c1 x
      have hv : ∀ x, (T i).val (C₀ - C₀) x = 0 := fun x => by
        rw [Test.val, sub_self, Matrix.zero_mulVec, dotProduct_zero]
      refine integral_slackVal_le (hT i) c0 c1 hV
        (fun x => add_nonneg (sq_nonneg _) (hb x).1) fun x => ?_
      rw [hv, mul_div_assoc', le_div_iff₀ hV]
      have := mul_le_mul_of_nonneg_left hc (hb x).1
      linarith
    have b3 := mul_le_mul_of_nonneg_left b2 hK0
    linarith
  · -- a minimiser
    have hC : C₀ ∈ feas n N := ⟨c0, c1, htr, hc⟩
    have hδ : 0 < ε / (slackMat C₀).trace := by positivity
    obtain ⟨M, hM, hmin⟩ := exists_minimiser (μ := μ) L hC K (ε / (slackMat C₀).trace) hT
    have hM48 : (slackMat M).trace = 48 :=
      le_antisymm (trace_slack_le_of_min hT hL hK0 hδ c0 c1 hM hmin) hM.2.2.2
    refine ⟨M, hM.1, hM.2.1, hM.2.2.1, hM48.le, ?_⟩
    have h := hmin C₀ hC
    rw [roundPsi, roundPsi, hM48, div_mul_cancel₀ _ hV.ne'] at h
    have b1 : 2 * √48 * ((L * slackMat M).trace / √48) = 2 * (L * slackMat M).trace := by
      field_simp
    have b2 : ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ C₀ x ^ (T i).r ∂μ ≤ 48 ^ 6 * I := by
      rw [hI, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hq := fun x => (T i).qVal_bounds c0 c1 c0 c1 hc x
      refine integral_slackVal_le (hT i) c0 c1 hV (fun x => (hq x).1) fun x => le_of_eq ?_
      rw [Test.qVal, Test.val, sub_self, Matrix.zero_mulVec, dotProduct_zero]
      ring
    have b3 : ∀ i, ∫ x, (T i).c x * (T i).qVal C₀ M x ^ (T i).r ∂μ =
        ∫ x, (T i).c x * ((T i).val (M - C₀) x ^ 2 + (T i).slackVal M x) ^ (T i).r ∂μ := by
      intro i
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Test.qVal, hM48]
      rw [mul_div_cancel_left₀ _ (by norm_num : (48 : ℝ) ≠ 0)]
    simp only [b3] at h
    rw [b1] at h
    have b4 := mul_le_mul_of_nonneg_left b2 hK0
    have b5 : 0 ≤ ε / (slackMat C₀).trace * 48 := by positivity
    linarith

end Determinant.Rounding
