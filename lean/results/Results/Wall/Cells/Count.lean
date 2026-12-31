import Results.Wall.Cells.Grid
import Results.Wall.Stability

/-! Package A12: the sum of the squares of the occupation numbers of the cells. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall

namespace CellsAux

/-- The number of electrons in `U` as a sum over the electrons, squared. -/
theorem cnt_sq (U : Set E3) {n : ℕ} (x : Pos n) :
    cnt U x ^ 2 = ∑ i, ∑ j, U.indicator (fun _ => (1 : ℝ)) (x i)
      * U.indicator (fun _ => (1 : ℝ)) (x j) := by
  rw [sq]
  exact Finset.sum_mul_sum _ _ _ _

/-- The square of the number of electrons in a cell, by the small boxes of the cell. -/
theorem cnt_sq_le_boxes {s t : ℝ} (ht : 0 < t) (k : Fin 3 → ℤ) {n : ℕ} (x : Pos n) :
    cnt (K s k) x ^ 2 ≤ (labs s t).card * ∑ i, ∑ j,
      (if lab t (gridPt s k) (x i) = lab t (gridPt s k) (x j) then
        (K s k).indicator (fun _ => (1 : ℝ)) (x i) * (K s k).indicator (fun _ => (1 : ℝ)) (x j)
      else 0) := by
  classical
  set q := gridPt s k
  set f : (Fin 3 → ℕ) → Fin n → ℝ := fun b i =>
    if lab t q (x i) = b then (K s k).indicator (fun _ => (1 : ℝ)) (x i) else 0 with hf
  have h1 : cnt (K s k) x = ∑ b ∈ labs s t, ∑ i, f b i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf, Finset.sum_ite_eq]
    by_cases h : x i ∈ K s k
    · rw [ite_eq_left (lab_mem ht h)]
    · simp [h]
  have h2 : ∑ b ∈ labs s t, (∑ i, f b i) ^ 2 ≤ ∑ i, ∑ j,
      (if lab t q (x i) = lab t q (x j) then
        (K s k).indicator (fun _ => (1 : ℝ)) (x i) * (K s k).indicator (fun _ => (1 : ℝ)) (x j)
      else 0) := by
    have e : ∀ b, (∑ i, f b i) ^ 2 = ∑ i, ∑ j, f b i * f b j := fun b => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 : ∀ y : E3, 0 ≤ (K s k).indicator (fun _ => (1 : ℝ)) y :=
      fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have e2 : ∀ b, f b i * f b j = if lab t q (x i) = b then
        (if lab t q (x i) = lab t q (x j) then
          (K s k).indicator (fun _ => (1 : ℝ)) (x i) * (K s k).indicator (fun _ => (1 : ℝ)) (x j)
        else 0) else 0 := by
      intro b
      simp only [hf]
      by_cases hi : lab t q (x i) = b
      · subst hi
        by_cases hj : lab t q (x j) = lab t q (x i)
        · simp [hj]
        · simp [hj, Ne.symm hj]
      · simp [hi]
    simp_rw [e2]
    rw [Finset.sum_ite_eq]
    by_cases hm : lab t q (x i) ∈ labs s t
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      split_ifs
      exacts [mul_nonneg (h0 _) (h0 _), le_rfl]
  rw [h1]
  exact sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- At most one of a family of different cells contains a given point. -/
theorem sum_indicator_le_one {s : ℝ} (hs : 0 < s) (S : Finset (Fin 3 → ℤ)) (y : E3) :
    ∑ k ∈ S, (K s k).indicator (fun _ => (1 : ℝ)) y ≤ 1 := by
  classical
  by_cases h : ∃ k ∈ S, y ∈ K s k
  · obtain ⟨k, hk, hy⟩ := h
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [hy]
    · intro k' _ hne
      exact Set.indicator_of_notMem (fun hy' => hne (K_unique hs hy' hy)) _
  · push Not at h
    rw [Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (h k hk) _]
    exact zero_le_one

/-- `Σ_K n_K² ≤ C (𝕍° + n)` for the cells of the grid. -/
theorem count_sq_cells (σ : Smear) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (x : Pos n), Function.Injective x → ∀ S : Finset (Fin 3 → ℤ),
      ∑ k ∈ S, cnt (K s k) x ^ 2 ≤ C * (vshort σ x + n) := by
  classical
  obtain ⟨κ, hκ, hk⟩ := σ.exists_kappa
  set t := σ.η / 4 with htdef
  have ht : 0 < t := by have := σ.η0; positivity
  set B : ℝ := ((labs s t).card : ℝ) with hB
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  refine ⟨B * (1 + 1 / κ), by positivity, fun n x hx S => ?_⟩
  have hg0 : ∀ i j : Fin n, i ≠ j → 0 ≤ σ.g0 (x i - x j) := fun i j hij =>
    Stab.g0_nonneg σ (sub_ne_zero.2 (hx.ne hij))
  set G : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else σ.g0 (x i - x j) with hG
  have hGsym : ∀ i j, G i j = G j i := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · have e : σ.g0 (x i - x j) = σ.g0 (x j - x i) := by
        unfold Smear.g0
        rw [← neg_sub (x j), norm_neg, σ.g_neg]
      simp [hG, h, Ne.symm h, e]
  have hGsum : ∑ i, ∑ j, G i j = 2 * vshort σ x := by
    rw [Stab.sum_sum_symm G hGsym]
    have h1 : ∑ i, G i i = 0 := Finset.sum_eq_zero fun i _ => by simp [hG]
    have h2 : ∑ i, ∑ j with i < j, G i j = vshort σ x := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have : i < j := (Finset.mem_filter.1 hj).2
      simp [hG, this.ne]
    rw [h1, h2, zero_add]
  set F : (Fin 3 → ℤ) → Fin n → Fin n → ℝ := fun k i j =>
    if lab t (gridPt s k) (x i) = lab t (gridPt s k) (x j) then
      (K s k).indicator (fun _ => (1 : ℝ)) (x i) * (K s k).indicator (fun _ => (1 : ℝ)) (x j)
    else 0 with hF
  have h0 : ∀ (k : Fin 3 → ℤ) (y : E3), 0 ≤ (K s k).indicator (fun _ => (1 : ℝ)) y :=
    fun k y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have h1 : ∀ (k : Fin 3 → ℤ) (y : E3), (K s k).indicator (fun _ => (1 : ℝ)) y ≤ 1 :=
    fun k y => Set.indicator_le_self' (fun _ _ => zero_le_one) y
  have hpair : ∀ i j, ∑ k ∈ S, F k i j ≤ (if i = j then 1 else 0) + G i j / (2 * κ) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have : ∑ k ∈ S, F k i i ≤ 1 := by
        refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_indicator_le_one hs S (x i))
        simp only [hF, ite_true]
        exact mul_le_of_le_one_left (h0 k _) (h1 k _)
      simpa [hG] using this
    · have hGij : G i j = σ.g0 (x i - x j) := by simp [hG, hij]
      rw [ite_eq_right hij, zero_add, hGij]
      by_cases hnear : ‖x i - x j‖ ≤ σ.η / 2
      · have h2κ : 1 ≤ σ.g0 (x i - x j) / (2 * κ) := by
          rw [one_le_div (by positivity)]
          have := hk (x i - x j) (sub_ne_zero.2 (hx.ne hij)) hnear
          unfold cou at this
          unfold Smear.g0
          linarith
        refine le_trans ?_ h2κ
        refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_indicator_le_one hs S (x i))
        simp only [hF]
        split_ifs
        · exact mul_le_of_le_one_right (h0 k _) (h1 k _)
        · exact h0 k _
      · have : ∑ k ∈ S, F k i j = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [hF]
          split_ifs with hl
          · by_cases hi : x i ∈ K s k
            · by_cases hj : x j ∈ K s k
              · exact absurd (le_trans (norm_sub_le_of_lab ht hi hj hl)
                  (by rw [htdef]; linarith)) hnear
              · simp [hj]
            · simp [hi]
          · rfl
        rw [this]
        exact div_nonneg (hg0 i j hij) (by positivity)
  calc ∑ k ∈ S, cnt (K s k) x ^ 2
      ≤ ∑ k ∈ S, B * ∑ i, ∑ j, F k i j :=
        Finset.sum_le_sum fun k _ => cnt_sq_le_boxes ht k x
    _ = B * ∑ i, ∑ j, ∑ k ∈ S, F k i j := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ B * ∑ i, ∑ j, ((if i = j then (1 : ℝ) else 0) + G i j / (2 * κ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j) hB0
    _ = B * (n + vshort σ x / κ) := by
        congr 1
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
        rw [hGsum]
        simp
        field_simp
    _ ≤ B * (1 + 1 / κ) * (vshort σ x + n) := by
        have hv : 0 ≤ vshort σ x := by
          refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
          exact hg0 i j (Finset.mem_filter.1 hj).2.ne
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hB0
        have e : (1 + 1 / κ) * (vshort σ x + n)
            = (n + vshort σ x / κ) + (vshort σ x + n / κ) := by ring
        rw [e]
        have : 0 ≤ (n : ℝ) / κ := div_nonneg hn hκ.le
        linarith

end CellsAux

end Results.Wall
