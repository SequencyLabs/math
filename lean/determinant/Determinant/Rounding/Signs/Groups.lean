/-
Groups of small weights, and the coefficients of the missing vectors.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Groups of light indices

Weights in `[0, 1/2]` with sum at least `k` can be divided into `k` disjoint groups of weight at
least `1/2`.  A group is given by its label.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Matrix

namespace Determinant.Rounding.Signs

/-- `k` disjoint groups of weight at least `1/2`. -/
theorem exists_labels {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∀ (k : ℕ) (L : Finset ι), (∀ i ∈ L, w i ≤ 1 / 2) → (k : ℝ) ≤ ∑ i ∈ L, w i →
      ∃ f : ι → ℕ, ∀ s < k, 1 / 2 ≤ ∑ i ∈ L with f i = s, w i := by
  intro k
  induction k with
  | zero => exact fun L _ _ => ⟨fun _ => 0, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ k ih =>
    intro L hL hk
    push_cast at hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hne : (L.powerset.filter fun S => 1 / 2 ≤ ∑ i ∈ S, w i).Nonempty :=
      ⟨L, by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.Subset.refl L, by linarith⟩⟩
    obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hSL, hS1⟩ := hS
    have hS2 : ∑ i ∈ S, w i ≤ 1 := by
      have hSne : S.Nonempty := by
        rcases S.eq_empty_or_nonempty with h | h
        · rw [h, Finset.sum_empty] at hS1; norm_num at hS1
        · exact h
      obtain ⟨a, ha⟩ := hSne
      have h1 : ∑ i ∈ S.erase a, w i < 1 / 2 := by
        by_contra hcon
        have := hmin (S.erase a) (by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨(Finset.erase_subset a S).trans hSL, not_lt.1 hcon⟩)
        have h2 := Finset.card_erase_lt_of_mem ha
        omega
      have h3 := Finset.add_sum_erase S w ha
      have h4 := hL a (hSL ha)
      linarith
    have hsd := Finset.sum_sdiff hSL (f := w)
    obtain ⟨f, hf⟩ := ih (L \ S) (fun i hi => hL i (Finset.sdiff_subset hi)) (by linarith)
    refine ⟨fun i => if i ∈ S then k else f i, fun s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | h
    · refine (hf s h).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i)
      intro i hi
      rw [Finset.mem_filter, Finset.mem_sdiff] at hi
      rw [Finset.mem_filter]
      exact ⟨hi.1.1, (ite_eq_right hi.1.2).trans hi.2⟩
    · refine hS1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i)
      intro i hi
      rw [Finset.mem_filter]
      exact ⟨hSL hi, (ite_eq_left hi).trans h.symm⟩

/-- **The coefficients of the missing vectors.**  The rows of `a` are orthonormal with disjoint
supports outside `H`, and the squares of the entries are at most twice the weights. -/
theorem exists_coeff {n : ℕ} (lam : Fin n → ℝ) (h0 : ∀ i, 0 ≤ lam i) (H : Finset (Fin n))
    (hH : ∀ i, i ∉ H → lam i ≤ 1 / 2) (k : ℕ) (hk : (k : ℝ) ≤ ∑ i ∈ Hᶜ, lam i) :
    ∃ a : Matrix (Fin k) (Fin n) ℝ, a * aᵀ = 1 ∧ (∀ s, ∀ j ∈ H, a s j = 0) ∧
      (∀ s j, a s j ^ 2 ≤ 2 * lam j) ∧ ∀ j, ∑ s, a s j ^ 2 ≤ 2 * lam j := by
  obtain ⟨f, hf⟩ := exists_labels lam h0 k Hᶜ
    (fun i hi => hH i (Finset.mem_compl.1 hi)) hk
  set W : Fin k → ℝ := fun s => ∑ i ∈ Hᶜ with f i = s, lam i with hW
  have hW2 : ∀ s, 1 / 2 ≤ W s := fun s => hf s s.2
  set a : Matrix (Fin k) (Fin n) ℝ :=
    fun s j => if j ∈ Hᶜ ∧ f j = s then √(lam j / W s) else 0 with ha
  have hW0 : ∀ s, 0 < W s := fun s => lt_of_lt_of_le (by norm_num) (hW2 s)
  have hsq : ∀ s j, a s j ^ 2 = if j ∈ Hᶜ ∧ f j = s then lam j / W s else 0 := by
    intro s j
    simp only [ha]
    split_ifs with h
    · exact Real.sq_sqrt (div_nonneg (h0 j) (hW0 s).le)
    · norm_num
  have hle : ∀ s j, a s j ^ 2 ≤ if f j = s then 2 * lam j else 0 := by
    intro s j
    rw [hsq]
    by_cases h1 : f j = s
    · rw [ite_eq_left h1]
      split_ifs with h
      · rw [div_le_iff₀ (hW0 s)]
        nlinarith [h0 j, hW2 s]
      · linarith [h0 j]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.2]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · ext s t
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    by_cases hst : s = t
    · subst hst
      rw [Matrix.one_apply_eq]
      simp only [← pow_two, hsq]
      rw [← Finset.sum_filter]
      have h1 : (Finset.univ.filter fun j => j ∈ Hᶜ ∧ f j = s) =
          Finset.filter (fun j => f j = s) Hᶜ := by
        ext j; simp
      rw [h1, ← Finset.sum_div]
      exact div_self (hW0 s).ne'
    · rw [Matrix.one_apply_ne hst]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [ha]
      by_cases h1 : f j = s
      · have h2 : ¬ f j = t := fun h => hst (Fin.ext (h1.symm.trans h))
        rw [ite_eq_right fun h : j ∈ Hᶜ ∧ f j = t => h2 h.2, mul_zero]
      · rw [ite_eq_right fun h : j ∈ Hᶜ ∧ f j = s => h1 h.2, zero_mul]
  · intro s j hj
    simp only [ha]
    rw [ite_eq_right fun h => Finset.mem_compl.1 h.1 hj]
  · intro s j
    refine (hle s j).trans ?_
    split_ifs
    · exact le_rfl
    · linarith [h0 j]
  · intro j
    refine (Finset.sum_le_sum fun s _ => hle s j).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : (Finset.univ.filter fun s : Fin k => f j = s).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      rw [Finset.mem_filter] at hs ht
      exact Fin.ext (hs.2.symm.trans ht.2)
    have h2 : ((Finset.univ.filter fun s : Fin k => f j = s).card : ℝ) ≤ 1 := by
      exact_mod_cast h1
    nlinarith [h0 j]

end Determinant.Rounding.Signs
