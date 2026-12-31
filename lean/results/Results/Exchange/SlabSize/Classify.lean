import Results.Exchange.SlabSize.Channel
import Results.Exchange.SlabSize.Table

/-! The channels on the slab which are not negligible (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The triangle inequalities for the excess of one electron. -/
theorem two_le_excess {a : ℝ} {ci cj y : E3} (h : ‖ci - cj‖ = a) :
    2 * (‖y - ci‖ - a) ≤ ‖y - ci‖ + ‖y - cj‖ - a ∧ 0 ≤ ‖y - ci‖ + ‖y - cj‖ - a ∧
      ‖y - ci‖ ≤ ‖y - cj‖ + a ∧ ‖y - cj‖ ≤ ‖y - ci‖ + a := by
  have t1 := norm_sub_le_norm_sub_add_norm_sub y cj ci
  rw [norm_sub_rev cj ci, h] at t1
  have t2 := norm_sub_le_norm_sub_add_norm_sub ci y cj
  rw [norm_sub_rev ci y, h] at t2
  have t3 := norm_sub_le_norm_sub_add_norm_sub y ci cj
  rw [h] at t3
  exact ⟨by linarith, by linarith, t1, t3⟩

/-- A sum of exponents from bounds for the two moving electrons and the others. -/
theorem tb_sum {C : Fin n → E3} {a : ℝ} {p q : Fin n} (hpq : p ≠ q) {α : Fin n → Fin n}
    (x : Pos n)
    (h2 : tb C a p q α p (x p) + tb C a p q α q (x q)
      ≤ -(51 / 25) * a - ‖x p - C (α p)‖ / 20 - ‖x q - C (α q)‖ / 20 + 2)
    (ho : ∀ i ∈ others p q, tb C a p q α i (x i) ≤ -‖x i - C (α i)‖ / 20) :
    ∑ i, tb C a p q α i (x i) ≤ -(51 / 25) * a - ∑ i, ‖x i - C (α i)‖ / 20 + 2 := by
  rw [sum_pq hpq, sum_pq hpq (fun i => ‖x i - C (α i)‖ / 20)]
  have := Finset.sum_le_sum ho
  have e : ∑ i ∈ others p q, -‖x i - C (α i)‖ / 20
      = -∑ i ∈ others p q, ‖x i - C (α i)‖ / 20 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- The channel in which `p` goes to the nucleus of `q`. -/
def al (p q : Fin n) : Fin n → Fin n := Function.update id p q

/-- The wrong electron of `al p q`. -/
theorem al_p (p q : Fin n) : al p q p = q := Function.update_self _ _ _

/-- The other electrons of `al p q`. -/
theorem al_ne {p q i : Fin n} (h : i ≠ p) : al p q i = i := Function.update_of_ne h _ _

/-- The identity channel has no wrong electron. -/
theorem nw_id : nw (id : Fin n → Fin n) = 0 := by simp [nw]

/-- The channel `al p q` has one wrong electron. -/
theorem nw_al {p q : Fin n} (hpq : p ≠ q) : nw (al p q) = 1 := by
  unfold nw
  have : (Finset.univ.filter fun i => al p q i ≠ i) = {p} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hi
      exact h (al_ne hi)
    · rintro rfl
      rw [al_p]; exact hpq.symm
  rw [this, Finset.card_singleton]

/-- Only three channels are not negligible on the slab. -/
theorem classify {C : Fin n → E3} {a : ℝ} (ha : 100 ≤ a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) (α : Fin n → Fin n) (x : Pos n) (hs : |slab C a p q x| ≤ 2) :
    α = id ∨ α = al p q ∨ α = al q p ∨
      ∑ i, tb C a p q α i (x i) ≤ -(51 / 25) * a - ∑ i, ‖x i - C (α i)‖ / 20 + 2 := by
  have a0 : 0 ≤ a := by linarith
  have pp : Pair p q p q := Or.inl ⟨rfl, rfl⟩
  have qq : Pair p q q p := Or.inr ⟨rfl, rfl⟩
  have mp := tb_moving (α := α) a0 hC hpq pp (x p)
  have mq := tb_moving (α := α) a0 hC hpq qq (x q)
  have np : 0 ≤ ‖x p - C (α p)‖ := norm_nonneg _
  have nq : 0 ≤ ‖x q - C (α q)‖ := norm_nonneg _
  by_cases ho : ∃ o ∈ others p q, α o ≠ o
  · obtain ⟨o, ho, hαo⟩ := ho
    refine Or.inr (Or.inr (Or.inr ?_))
    have key : ∑ i ∈ others p q, tb C a p q α i (x i)
        ≤ -2 * a - ∑ i ∈ others p q, ‖x i - C (α i)‖ / 20 := by
      rw [← Finset.add_sum_erase _ _ ho,
        ← Finset.add_sum_erase _ (fun i => ‖x i - C (α i)‖ / 20) ho]
      have h1 := tb_other' (C := C) (a := a) (α := α) ho (x o) hαo
      have h2 : ∑ i ∈ (others p q).erase o, tb C a p q α i (x i)
          ≤ ∑ i ∈ (others p q).erase o, -(‖x i - C (α i)‖ / 20) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := tb_rest (C := C) (α := α) a0 (Finset.mem_of_mem_erase hi) (x i)
        have := norm_nonneg (x i - C (α i))
        linarith
      rw [Finset.sum_neg_distrib] at h2
      have := norm_nonneg (x o - C (α o))
      linarith
    rw [sum_pq hpq, sum_pq hpq (fun i => ‖x i - C (α i)‖ / 20)]
    linarith
  push Not at ho
  have rest : ∀ i ∈ others p q, tb C a p q α i (x i) ≤ -‖x i - C (α i)‖ / 20 := by
    intro i hi
    have := tb_rest (C := C) (α := α) a0 hi (x i)
    have := norm_nonneg (x i - C (α i))
    linarith
  have fin : tb C a p q α p (x p) + tb C a p q α q (x q)
      ≤ -(51 / 25) * a - ‖x p - C (α p)‖ / 20 - ‖x q - C (α q)‖ / 20 + 2 →
      ∑ i, tb C a p q α i (x i) ≤ -(51 / 25) * a - ∑ i, ‖x i - C (α i)‖ / 20 + 2 :=
    fun h => tb_sum hpq x h rest
  have all : ∀ β : Fin n → Fin n, α p = β p → α q = β q → (∀ i ∈ others p q, β i = i) →
      α = β := by
    intro β h1 h2 h3
    funext i
    by_cases hp : i = p
    · rw [hp, h1]
    by_cases hq : i = q
    · rw [hq, h2]
    have hi : i ∈ others p q := mem_others.2 ⟨hp, hq⟩
    rw [ho i hi, h3 i hi]
  have oth : ∀ i ∈ others p q, al p q i = i ∧ al q p i = i := fun i hi =>
    ⟨al_ne (mem_others.1 hi).1, al_ne (mem_others.1 hi).2⟩
  by_cases hp3 : α p ≠ p ∧ α p ≠ q
  · refine Or.inr (Or.inr (Or.inr (fin ?_)))
    have := tb_third (α := α) a0 hC hpq pp hp3.1 hp3.2 (x p)
    linarith
  by_cases hq3 : α q ≠ q ∧ α q ≠ p
  · refine Or.inr (Or.inr (Or.inr (fin ?_)))
    have := tb_third (α := α) a0 hC hpq qq hq3.1 hq3.2 (x q)
    linarith
  have hp : α p = p ∨ α p = q := by
    by_cases h : α p = p
    · exact Or.inl h
    · exact Or.inr (by_contra fun h' => hp3 ⟨h, h'⟩)
  have hq : α q = q ∨ α q = p := by
    by_cases h : α q = q
    · exact Or.inl h
    · exact Or.inr (by_contra fun h' => hq3 ⟨h, h'⟩)
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inl (all id hp hq fun i _ => rfl)
  · refine Or.inr (Or.inr (Or.inl (all (al q p) ?_ ?_ fun i hi => (oth i hi).2)))
    · rw [al_ne hpq, hp]
    · rw [al_p, hq]
  · refine Or.inr (Or.inl (all (al p q) ?_ ?_ fun i hi => (oth i hi).1))
    · rw [al_p, hp]
    · rw [al_ne hpq.symm, hq]
  · refine Or.inr (Or.inr (Or.inr (fin ?_)))
    have h1 := tb_partner (α := α) a0 hC hpq pp hp (x p)
    have h2 := tb_partner (α := α) a0 hC hpq qq hq (x q)
    rw [hp, hq]
    have h3 := (slab_table (by linarith) hC hpq x).1 hs
    linarith

end Slab
end Results.Exchange
