/-
Rounding of a matrix with few fractional eigenvalues by random signs.
-/
module

public import Determinant.Rounding.Signs.Rotate
public import Determinant.Rounding.Signs.Tests

/-!
# Few fractional eigenvalues are rounded with random signs

The eigenvectors with eigenvalues below `1/2` are put into groups of total weight about one, and
each group is replaced by one vector with random signs.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Determinant.Rounding

namespace Signs

/-- The constant of the rounding with random signs. -/
def signConst : ℝ := 1 + ∑ r ∈ Finset.range 7, 4 ^ r * (1 + momConst r)

/-- The constant is at least one. -/
theorem one_le_signConst : 1 ≤ signConst :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun r _ =>
    mul_nonneg (by positivity) (add_nonneg zero_le_one (momConst_nonneg r))

/-- The constant bounds the constants of the exponents up to six. -/
theorem le_signConst {r : ℕ} (hr : r ≤ 6) : 4 ^ r * (1 + momConst r) ≤ signConst := by
  have h1 := Finset.single_le_sum (f := fun r => (4 : ℝ) ^ r * (1 + momConst r))
    (fun r _ => mul_nonneg (by positivity) (add_nonneg zero_le_one (momConst_nonneg r)))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hr))
  exact h1.trans (le_add_of_nonneg_left zero_le_one)

/-- The mean of a test over the signs at one point. -/
theorem sum_test_le {n : ℕ} {t : (Fin n → Bool) → ℝ} {m g : ℝ} (hg : 0 ≤ g) {r : ℕ}
    (hr : r ≤ 6) (ht : ∑ e, (t e ^ 2) ^ r ≤ 2 ^ n * (momConst r * g ^ r)) :
    ∑ e, ((m + t e) ^ 2) ^ r ≤ 2 ^ n * (signConst * (m ^ 2 + g) ^ r) := by
  have hm : 0 ≤ m ^ 2 := sq_nonneg m
  have hc := momConst_nonneg r
  have h1 : ∀ e, ((m + t e) ^ 2) ^ r ≤ 4 ^ r * ((m ^ 2) ^ r + (t e ^ 2) ^ r) := by
    intro e
    have h2 : (m + t e) ^ 2 ≤ 2 * (m ^ 2 + t e ^ 2) := by nlinarith [sq_nonneg (m - t e)]
    calc ((m + t e) ^ 2) ^ r ≤ (2 * (m ^ 2 + t e ^ 2)) ^ r := pow_le_pow_left₀ (sq_nonneg _) h2 r
      _ = 2 ^ r * (m ^ 2 + t e ^ 2) ^ r := mul_pow _ _ _
      _ ≤ 2 ^ r * (2 ^ (r - 1) * ((m ^ 2) ^ r + (t e ^ 2) ^ r)) :=
          mul_le_mul_of_nonneg_left (add_pow_le hm (sq_nonneg _) r) (by positivity)
      _ ≤ 2 ^ r * (2 ^ r * ((m ^ 2) ^ r + (t e ^ 2) ^ r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.sub_le r 1)) (by positivity)) (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  have h3 : (m ^ 2) ^ r ≤ (m ^ 2 + g) ^ r := pow_le_pow_left₀ hm (by linarith) r
  have h4 : g ^ r ≤ (m ^ 2 + g) ^ r := pow_le_pow_left₀ hg (by linarith) r
  have h5 : 0 ≤ (m ^ 2 + g) ^ r := by positivity
  calc ∑ e, ((m + t e) ^ 2) ^ r ≤ ∑ e, 4 ^ r * ((m ^ 2) ^ r + (t e ^ 2) ^ r) :=
        Finset.sum_le_sum fun e _ => h1 e
    _ = 4 ^ r * (2 ^ n * (m ^ 2) ^ r + ∑ e, (t e ^ 2) ^ r) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_signs_const]
    _ ≤ 4 ^ r * (2 ^ n * (m ^ 2 + g) ^ r + 2 ^ n * (momConst r * (m ^ 2 + g) ^ r)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (ht.trans ?_)) (by positivity)
        · exact mul_le_mul_of_nonneg_left h3 (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hc) (by positivity)
    _ = 2 ^ n * (4 ^ r * (1 + momConst r) * (m ^ 2 + g) ^ r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_signConst hr) h5)
        (by positivity)

end Signs

open Signs

/-- **Rounding with random signs.** -/
theorem exists_signs : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (n N : ℕ) (M D : Matrix (Fin n) (Fin n) ℝ), 1 ≤ N → M.PosSemidef → (1 - M).PosSemidef →
    M.trace = N → (M - M * M).trace ≤ 48 →
    ∀ L : Matrix (Fin n) (Fin n) ℝ, L.PosSemidef →
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) (T : ι → Test Ω n),
      (∀ i, (T i).Adm μ) →
      ∃ R : Matrix (Fin N) (Fin n) ℝ, R * Rᵀ = 1 ∧
        (L * (Rᵀ * R)).trace +
            ∑ i, ∫ x, (T i).c x * ((T i).val (Rᵀ * R - D) x ^ 2) ^ (T i).r ∂μ ≤
          (L * M).trace + 2 * (L * (M - M * M)).trace +
          K * ∑ i, ∫ x,
            (T i).c x * ((T i).val (M - D) x ^ 2 + (T i).slackVal M x) ^ (T i).r ∂μ := by
  refine ⟨signConst, one_le_signConst, ?_⟩
  intro n N M D _ hM hM' ht hV L hL Ω ι _ _ μ T hT
  obtain ⟨Q, hQ, hmean, hslack, hmom⟩ := exists_projections hM hM' ht hV
  set G : ι → ℝ := fun i =>
    ∫ x, (T i).c x * ((T i).val (M - D) x ^ 2 + (T i).slackVal M x) ^ (T i).r ∂μ with hG
  set F : (Fin n → Bool) → ι → ℝ := fun e i =>
    ∫ x, (T i).c x * ((T i).val (Q e - D) x ^ 2) ^ (T i).r ∂μ with hF
  have hpt : ∀ i x, ∑ e, (T i).c x * ((T i).val (Q e - D) x ^ 2) ^ (T i).r ≤
      2 ^ n * signConst *
        ((T i).c x * ((T i).val (M - D) x ^ 2 + (T i).slackVal M x) ^ (T i).r) := by
    intro i x
    have h1 : ∀ e, (T i).val (Q e - D) x = (T i).val (M - D) x + (T i).val (Q e - M) x := by
      intro e
      rw [← val_add]
      congr 1
      abel
    have h2 := sum_test_le (t := fun e => (T i).val (Q e - M) x) (m := (T i).val (M - D) x)
      (g := (T i).slackVal M x) (mul_nonneg (hslack _) (hslack _)) (hT i).le_six
      (hmom (T i).r (hT i).one_le ((T i).y x) ((T i).y' x))
    simp only [h1]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h2 ((hT i).c_nonneg x)).trans (le_of_eq ?_)
    ring
  have hFG : ∀ i, ∑ e, F e i ≤ 2 ^ n * signConst * G i := by
    intro i
    simp only [hF, hG]
    rw [← integral_finsetSum _ fun e _ => integrable_val (hT i) (Q e - D), ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun e _ => integrable_val (hT i) (Q e - D))
      ((integrable_val_add (hT i) (M - D) M).const_mul _) (hpt i)
  have hsum : ∑ e, ((L * Q e).trace + ∑ i, F e i) ≤
      ∑ _e : Fin n → Bool,
        ((L * M).trace + 2 * (L * (M - M * M)).trace + signConst * ∑ i, G i) := by
    rw [Finset.sum_add_distrib, sum_signs_const, Finset.sum_comm, mul_add]
    refine add_le_add (hmean L hL) ((Finset.sum_le_sum fun i _ => hFG i).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, mul_assoc]
  obtain ⟨e, -, he⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  obtain ⟨R, hR1, hR2⟩ := hQ e
  refine ⟨R, hR1, ?_⟩
  rw [hR2]
  exact he

end Determinant.Rounding
