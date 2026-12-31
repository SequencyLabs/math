import Results.Exchange.Localise.Partition

/-! Package B4: estimates of the potential on the supports of the branches. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Loc

variable {n : ℕ} {a b : ℝ} {C : Fin n → E3}

/-- A sum over ordered pairs of different indices is a sum over unordered pairs. -/
theorem sum_ne_pairs (g : Fin n → Fin n → ℝ) :
    ∑ j, ∑ k, (if j ≠ k then g j k else 0) = ∑ p ∈ allPairs n, (g p.1 p.2 + g p.2 p.1) := by
  have h : ∀ j k : Fin n, (if j ≠ k then g j k else 0)
      = (if j < k then g j k else 0) + (if k < j then g j k else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, lt_asymm h]
    · simp [h]
    · simp [h, h.ne', lt_asymm h]
  simp only [h, Finset.sum_add_distrib, allPairs, Finset.sum_filter, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_comm

/-- There are at most `n²` pairs. -/
theorem card_allPairs_le : ((allPairs n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : (allPairs n).card ≤ n * n := by
    refine (Finset.card_le_univ _).trans ?_
    simp
  rw [sq]
  exact_mod_cast h

/-- Equidistant nuclei are distinct. -/
theorem equi_injective (ha : 0 < a) (hC : Equi a C) : Function.Injective C := fun i j h => by
  by_contra hij
  have h1 := hC i j hij
  rw [h, sub_self, norm_zero] at h1
  linarith

/-- The attraction summed over the nuclei, not over the set of their positions. -/
theorem pot_eq (ha : 0 < a) (hC : Equi a C) (x : Pos n) :
    pot C a x = -(∑ j, ∑ i, 1 / ‖x j - C i‖) + (∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖)
      + n * (n - 1) / (2 * a) := by
  have h : ∀ j : Fin n, ∑ c ∈ Finset.univ.image C, 1 / ‖x j - c‖ = ∑ i, 1 / ‖x j - C i‖ :=
    fun j => Finset.sum_image fun _ _ _ _ h => equi_injective ha hC h
  simp only [pot, labPot, h]

/-- The repulsion of the nuclei as a sum over pairs. -/
theorem const_eq : ∑ _p ∈ allPairs n, 1 / a = n * (n - 1) / (2 * a) := by
  have h : ((allPairs n).card : ℝ) * 2 = n * (n - 1) := by
    have h1 := sum_ne_pairs (n := n) fun _ _ => 1
    have h2 : ∀ j : Fin n, ∑ k : Fin n, (if j ≠ k then (1 : ℝ) else 0) = n - 1 := fun j => by
      have h3 : ∀ k : Fin n, (if j ≠ k then (1 : ℝ) else 0) = 1 - if j = k then 1 else 0 :=
        fun k => by split_ifs <;> simp_all
      simp [h3, Finset.sum_sub_distrib]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, ← h]
  ring

/-- The potential of `H` as that of separate atoms plus a sum over pairs, for a bijection `q`. -/
theorem pot_perm (ha : 0 < a) (hC : Equi a C) (q : Equiv.Perm (Fin n)) (x : Pos n) :
    pot C a x + ∑ j, 1 / ‖x j - C (q j)‖
      = ∑ p ∈ allPairs n, (1 / ‖x p.1 - x p.2‖ + 1 / a - 1 / ‖x p.1 - C (q p.2)‖
          - 1 / ‖x p.2 - C (q p.1)‖) := by
  have h : ∑ j, ∑ i, 1 / ‖x j - C i‖ = (∑ j, 1 / ‖x j - C (q j)‖)
      + ∑ p ∈ allPairs n, (1 / ‖x p.1 - C (q p.2)‖ + 1 / ‖x p.2 - C (q p.1)‖) := by
    rw [← sum_ne_pairs fun j k => 1 / ‖x j - C (q k)‖, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ k, (if j ≠ k then 1 / ‖x j - C (q k)‖ else 0)
        = 1 / ‖x j - C (q k)‖ - if j = k then 1 / ‖x j - C (q k)‖ else 0 := fun k => by
      split_ifs <;> simp_all
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Equiv.sum_comp q fun i => 1 / ‖x j - C i‖]
    ring
  rw [pot_eq ha hC, h, ← const_eq (n := n) (a := a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The distances near the configuration of a bijection. -/
theorem dists (hC : Equi a C) (q : Equiv.Perm (Fin n)) {x : Pos n}
    (hx : ∀ j, ‖x j - C (q j)‖ < b) {j k : Fin n} (hjk : j ≠ k) :
    a - b ≤ ‖x j - C (q k)‖ ∧ ‖x j - C (q k)‖ ≤ a + b ∧
      a - 2 * b ≤ ‖x j - x k‖ ∧ ‖x j - x k‖ ≤ a + 2 * b := by
  have h : ‖C (q j) - C (q k)‖ = a := hC _ _ fun h => hjk (q.injective h)
  have hj := hx j
  have hk := hx k
  have e1 : x j - C (q k) = (C (q j) - C (q k)) + (x j - C (q j)) := by abel
  have e2 : x j - x k = (x j - C (q k)) - (x k - C (q k)) := by abel
  have h1 : a - b ≤ ‖x j - C (q k)‖ := by
    have := norm_sub_norm_le (C (q j) - C (q k)) (-(x j - C (q j)))
    rw [sub_neg_eq_add, ← e1, norm_neg] at this
    linarith
  have h2 : ‖x j - C (q k)‖ ≤ a + b := by
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)
  have e3 : x j - x k = (C (q j) - C (q k)) + ((x j - C (q j)) - (x k - C (q k))) := by abel
  have h3 : ‖(x j - C (q j)) - (x k - C (q k))‖ ≤ 2 * b :=
    (norm_sub_le _ _).trans (by linarith)
  refine ⟨h1, h2, ?_, ?_⟩
  · have := norm_sub_norm_le (C (q j) - C (q k)) (-((x j - C (q j)) - (x k - C (q k))))
    rw [sub_neg_eq_add, ← e3, norm_neg] at this
    linarith
  · rw [e3]
    exact (norm_add_le _ _).trans (by linarith)

/-- Lower bound near a bijection. -/
theorem pot_ge_perm (hC : Equi a C) (hb : 0 < b) (hab : 8 * b < a) (q : Equiv.Perm (Fin n))
    {x : Pos n} (hx : ∀ j, ‖x j - C (q j)‖ < b) :
    -(∑ j, 1 / ‖x j - C (q j)‖) - 5 * (n : ℝ) ^ 2 * (b / a ^ 2) ≤ pot C a x := by
  have ha : 0 < a := by linarith
  have key : ∀ p ∈ allPairs n, -(5 * (b / a ^ 2)) ≤ 1 / ‖x p.1 - x p.2‖ + 1 / a
      - 1 / ‖x p.1 - C (q p.2)‖ - 1 / ‖x p.2 - C (q p.1)‖ := by
    intro p hp
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    obtain ⟨u1, -, u3, u4⟩ := dists hC q hx hp'.ne
    obtain ⟨v1, -, -, -⟩ := dists hC q hx hp'.ne'
    have h1 : 1 / ‖x p.1 - C (q p.2)‖ ≤ 1 / (a - b) := one_div_le_one_div_of_le (by linarith) u1
    have h2 : 1 / ‖x p.2 - C (q p.1)‖ ≤ 1 / (a - b) := one_div_le_one_div_of_le (by linarith) v1
    have h3 : 1 / (a + 2 * b) ≤ 1 / ‖x p.1 - x p.2‖ :=
      one_div_le_one_div_of_le (lt_of_lt_of_le (by linarith) u3) u4
    have h4 : -(5 * (b / a ^ 2)) ≤ 1 / (a + 2 * b) + 1 / a - 2 * (1 / (a - b)) := by
      have d1 : 0 < a - b := by linarith
      have d2 : 0 < a + 2 * b := by linarith
      have e : 1 / (a + 2 * b) + 1 / a - 2 * (1 / (a - b))
          = -(3 * b / ((a + 2 * b) * (a - b)) + b / (a * (a - b))) := by
        field_simp
        ring
      have f1 : 3 * b / ((a + 2 * b) * (a - b)) ≤ 3 * b / (a * (7 / 8 * a)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      have f2 : b / (a * (a - b)) ≤ b / (a * (7 / 8 * a)) :=
        div_le_div_of_nonneg_left hb.le (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) ha.le)
      have f3 : 3 * b / (a * (7 / 8 * a)) + b / (a * (7 / 8 * a)) = 32 / 7 * (b / a ^ 2) := by
        field_simp
        ring
      have f4 : 0 ≤ b / a ^ 2 := by positivity
      rw [e]
      linarith
    linarith
  have h := Finset.sum_le_sum key
  rw [← pot_perm ha hC, Finset.sum_const, nsmul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_right (card_allPairs_le (n := n))
    (show 0 ≤ 5 * (b / a ^ 2) by positivity)
  linarith

/-- Upper bound near a bijection. -/
theorem pot_le_perm (hC : Equi a C) (hb : 0 < b) (hab : 8 * b < a) (q : Equiv.Perm (Fin n))
    {x : Pos n} (hx : ∀ j, ‖x j - C (q j)‖ < b) :
    pot C a x ≤ -(∑ j, 1 / ‖x j - C (q j)‖) + 5 * (n : ℝ) ^ 2 * (b / a ^ 2) := by
  have ha : 0 < a := by linarith
  have key : ∀ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ + 1 / a
      - 1 / ‖x p.1 - C (q p.2)‖ - 1 / ‖x p.2 - C (q p.1)‖ ≤ 5 * (b / a ^ 2) := by
    intro p hp
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    obtain ⟨u1, u2, u3, -⟩ := dists hC q hx hp'.ne
    obtain ⟨v1, v2, -, -⟩ := dists hC q hx hp'.ne'
    have d0 : 0 < a - b := by linarith
    have d1 : 0 < a - 2 * b := by linarith
    have d2 : 0 < a + b := by linarith
    have h1 : 1 / (a + b) ≤ 1 / ‖x p.1 - C (q p.2)‖ :=
      one_div_le_one_div_of_le (d0.trans_le u1) u2
    have h2 : 1 / (a + b) ≤ 1 / ‖x p.2 - C (q p.1)‖ :=
      one_div_le_one_div_of_le (d0.trans_le v1) v2
    have h3 : 1 / ‖x p.1 - x p.2‖ ≤ 1 / (a - 2 * b) := one_div_le_one_div_of_le d1 u3
    have h4 : 1 / (a - 2 * b) + 1 / a - 2 * (1 / (a + b)) ≤ 5 * (b / a ^ 2) := by
      have e : 1 / (a - 2 * b) + 1 / a - 2 * (1 / (a + b))
          = 3 * b / ((a - 2 * b) * (a + b)) + b / (a * (a + b)) := by
        field_simp
        ring
      have f1 : 3 * b / ((a - 2 * b) * (a + b)) ≤ 3 * b / (3 / 4 * a * a) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (by linarith) (by linarith) ha.le d1.le)
      have f2 : b / (a * (a + b)) ≤ b / (a * a) :=
        div_le_div_of_nonneg_left hb.le (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) ha.le)
      have f3 : 3 * b / (3 / 4 * a * a) + b / (a * a) = 5 * (b / a ^ 2) := by
        field_simp
        ring
      rw [e]
      linarith
    linarith
  have h := Finset.sum_le_sum key
  rw [← pot_perm ha hC, Finset.sum_const, nsmul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_right (card_allPairs_le (n := n))
    (show 0 ≤ 5 * (b / a ^ 2) by positivity)
  linarith

/-! ## A branch that is not a bijection -/

/-- The potential of the separate clusters of the assignment `lab`. -/
def clV (C : Fin n → E3) (lab : Fin n → Option (Fin n)) (x : Pos n) : ℝ :=
  -(∑ j, (lab j).elim 0 fun i => 1 / ‖x j - C i‖)
    + ∑ p ∈ allPairs n, if lab p.1 = lab p.2 ∧ lab p.1 ≠ none then 1 / ‖x p.1 - x p.2‖ else 0

/-- On a branch the potential is at least that of the clusters, up to `4n²/b`. -/
theorem pot_ge_cluster (ha : 0 < a) (hC : Equi a C) (hb : 0 < b) (hab : 8 * b < a)
    (lab : Fin n → Option (Fin n)) {x : Pos n}
    (hin : ∀ j i, lab j = some i → ‖x j - C i‖ < b)
    (hout : ∀ j, lab j = none → ∀ i, b / 2 < ‖x j - C i‖) :
    clV C lab x - 4 * (n : ℝ) ^ 2 / b ≤ pot C a x := by
  have hatt : ∀ j, ∑ i, 1 / ‖x j - C i‖
      ≤ ((lab j).elim 0 fun i => 1 / ‖x j - C i‖) + n * (2 / b) := by
    intro j
    have hn : ∑ _i : Fin n, 2 / b = n * (2 / b) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    cases h : lab j with
    | none =>
      rw [Option.elim_none, zero_add, ← hn]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := one_div_le_one_div_of_le (half_pos hb) (hout j h i).le
      rwa [one_div_div] at h1
    | some i =>
      rw [Option.elim_some, ← hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      refine add_le_add le_rfl ((Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun _ _ _ => by positivity))
      have h1 : ‖C i - C k‖ = a := hC _ _ (Finset.ne_of_mem_erase hk).symm
      have h2 := hin j i h
      have h3 : b / 2 ≤ ‖x j - C k‖ := by
        have e : x j - C k = (C i - C k) - (C i - x j) := by abel
        have h4 := norm_sub_norm_le (C i - C k) (C i - x j)
        rw [← e, norm_sub_rev (C i) (x j)] at h4
        linarith
      have h5 := one_div_le_one_div_of_le (half_pos hb) h3
      rwa [one_div_div] at h5
  have hrep : (∑ p ∈ allPairs n, if lab p.1 = lab p.2 ∧ lab p.1 ≠ none
        then 1 / ‖x p.1 - x p.2‖ else 0) ≤ ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ :=
    Finset.sum_le_sum fun p _ => by
      split_ifs
      · exact le_rfl
      · positivity
  have hconst : (0 : ℝ) ≤ n * (n - 1) / (2 * a) := by
    rw [← const_eq (n := n) (a := a)]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hatt j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have e : (n : ℝ) * (n * (2 / b)) ≤ 4 * (n : ℝ) ^ 2 / b := by
    have h1 : (n : ℝ) * (n * (2 / b)) = 2 * (n : ℝ) ^ 2 / b := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) hb.le
  rw [pot_eq ha hC, clV]
  linarith

/-! ## The energy of the clusters -/

/-- The integral of the cluster potential. -/
theorem clV_integrable (C : Fin n → E3) (lab : Fin n → Option (Fin n)) (g : H1Fun n) :
    Integrable (fun x => clV C lab x * ‖g.ψ x‖ ^ 2) ∧
    ∫ x, clV C lab x * ‖g.ψ x‖ ^ 2
      = -(∑ j, (lab j).elim 0 fun i => ∫ x : Pos n, 1 / ‖x j - C i‖ * ‖g.ψ x‖ ^ 2)
        + ∑ p ∈ allPairs n, if lab p.1 = lab p.2 ∧ lab p.1 ≠ none then rep g p.1 p.2 else 0 := by
  have h1 : ∀ j, Integrable fun x : Pos n =>
      ((lab j).elim 0 fun i => 1 / ‖x j - C i‖) * ‖g.ψ x‖ ^ 2 := fun j => by
    cases lab j with
    | none => simp
    | some i => exact (ScalarSpace.isWeight_attraction j (C i)).integrable g
  have h1' : ∀ j, ∫ x : Pos n, ((lab j).elim 0 fun i => 1 / ‖x j - C i‖) * ‖g.ψ x‖ ^ 2
      = (lab j).elim 0 fun i => ∫ x : Pos n, 1 / ‖x j - C i‖ * ‖g.ψ x‖ ^ 2 := fun j => by
    cases lab j with
    | none => simp
    | some i => rfl
  have h2 : ∀ p : Fin n × Fin n, Integrable fun x : Pos n =>
      (if lab p.1 = lab p.2 ∧ lab p.1 ≠ none then 1 / ‖x p.1 - x p.2‖ else 0) * ‖g.ψ x‖ ^ 2 :=
    fun p => by
      split_ifs
      · exact (ScalarSpace.isWeight_repulsion p.1 p.2).integrable g
      · simp
  have h2' : ∀ p : Fin n × Fin n, ∫ x : Pos n,
      (if lab p.1 = lab p.2 ∧ lab p.1 ≠ none then 1 / ‖x p.1 - x p.2‖ else 0) * ‖g.ψ x‖ ^ 2
      = if lab p.1 = lab p.2 ∧ lab p.1 ≠ none then rep g p.1 p.2 else 0 := fun p => by
    split_ifs
    · rfl
    · simp
  have i1 : Integrable fun x : Pos n =>
      ∑ j, ((lab j).elim 0 fun i => 1 / ‖x j - C i‖) * ‖g.ψ x‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => h1 j
  have i2 : Integrable fun x : Pos n => ∑ p ∈ allPairs n,
      (if lab p.1 = lab p.2 ∧ lab p.1 ≠ none then 1 / ‖x p.1 - x p.2‖ else 0) * ‖g.ψ x‖ ^ 2 :=
    integrable_finsetSum _ fun p _ => h2 p
  have e : (fun x => clV C lab x * ‖g.ψ x‖ ^ 2) = fun x =>
      -(∑ j, ((lab j).elim 0 fun i => 1 / ‖x j - C i‖) * ‖g.ψ x‖ ^ 2)
        + ∑ p ∈ allPairs n, (if lab p.1 = lab p.2 ∧ lab p.1 ≠ none
            then 1 / ‖x p.1 - x p.2‖ else 0) * ‖g.ψ x‖ ^ 2 := by
    funext x
    simp only [clV, add_mul, neg_mul, Finset.sum_mul]
  have i3 : Integrable fun x : Pos n =>
      -(∑ j, ((lab j).elim 0 fun i => 1 / ‖x j - C i‖) * ‖g.ψ x‖ ^ 2) := i1.neg
  rw [e]
  refine ⟨i3.add i2, ?_⟩
  rw [integral_add i3 i2, integral_neg, integral_finsetSum _ fun j _ => h1 j,
    integral_finsetSum _ fun p _ => h2 p]
  simp only [h1', h2']

/-- The share of electron `j` in the ground state energy of the clusters. -/
def beta (lab : Fin n → Option (Fin n)) (j : Fin n) : ℝ :=
  if lab j = none then 0
  else if 2 ≤ (Finset.univ.filter fun k => lab k = lab j).card then 1 / 3 else 1 / 2

/-- The lower bound for the separate clusters. -/
theorem sform_clV (C : Fin n → E3) (lab : Fin n → Option (Fin n)) (g : H1Fun n) :
    -(∑ j, beta lab j) * g.nSq ≤ sform (clV C lab) g := by
  set G : Fin n → ℝ := fun j => 1 / 2 * ScalarSpace.kinOf g j
    - ((lab j).elim 0 fun i => ∫ x : Pos n, 1 / ‖x j - C i‖ * ‖g.ψ x‖ ^ 2)
    + ∑ k, (if j < k ∧ lab j = lab k ∧ lab j ≠ none then rep g j k else 0) with hG
  have hsf : sform (clV C lab) g = ∑ j, G j := by
    have hp : (∑ p ∈ allPairs n, if lab p.1 = lab p.2 ∧ lab p.1 ≠ none
          then rep g p.1 p.2 else 0)
        = ∑ j, ∑ k, (if j < k ∧ lab j = lab k ∧ lab j ≠ none then rep g j k else 0) := by
      simp only [allPairs, Finset.sum_filter, Fintype.sum_prod_type, ite_and]
    have hk : ∑ j, ∑ a, ∫ x, ‖g.grad j a x‖ ^ 2 = ∑ j, ScalarSpace.kinOf g j := rfl
    rw [sform, (clV_integrable C lab g).2, hp, hk]
    simp only [hG, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have key : ∀ o : Option (Fin n),
      -(∑ j with lab j = o, beta lab j) * g.nSq ≤ ∑ j with lab j = o, G j := by
    intro o
    set S := Finset.univ.filter fun j => lab j = o with hS
    have hmem : ∀ j ∈ S, lab j = o := fun j hj => (Finset.mem_filter.1 hj).2
    cases o with
    | none =>
      have h1 : ∑ j ∈ S, beta lab j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [beta, hmem j hj]
      rw [h1, neg_zero, zero_mul]
      refine Finset.sum_nonneg fun j hj => ?_
      have h2 := ScalarSpace.kinOf_nonneg g j
      simp only [hG, hmem j hj, Option.elim_none, ne_eq, not_true_eq_false, and_false, ite_false,
        Finset.sum_const_zero]
      linarith
    | some i =>
      have h1 : ∑ j ∈ S, G j = (∑ j ∈ S, one g (C i) j)
          + ∑ j ∈ S, ∑ k ∈ S with j < k, rep g j k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have h2 : ∑ k, (if j < k ∧ lab j = lab k ∧ lab j ≠ none then rep g j k else 0)
            = ∑ k ∈ S with j < k, rep g j k := by
          rw [hS, Finset.filter_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine if_congr ?_ rfl rfl
          rw [hmem j hj]
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true]
          rw [and_comm, eq_comm]
        simp only [hG]
        rw [h2]
        simp only [one, hmem j hj, Option.elim_some]
      have h3 : ∀ j ∈ S, beta lab j = if 2 ≤ S.card then 1 / 3 else 1 / 2 := fun j hj => by
        simp only [beta, hmem j hj, reduceCtorEq, ite_false, ← hS]
      rw [h1, Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
      by_cases hc : 2 ≤ S.card
      · rw [ite_eq_left hc]
        have h4 := cluster_ge g (C i) S hc
        have e : -((S.card : ℝ) * (1 / 3)) = -((S.card : ℝ) / 3) := by ring
        rw [e]
        exact h4
      · rw [ite_eq_right hc]
        have h4 := Finset.sum_le_sum fun j (_ : j ∈ S) => one_ge g (C i) j
        rw [Finset.sum_const, nsmul_eq_mul] at h4
        have h5 : 0 ≤ ∑ j ∈ S, ∑ k ∈ S with j < k, rep g j k :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => rep_nonneg g j k
        have e : -((S.card : ℝ) * (1 / 2)) * g.nSq = (S.card : ℝ) * (-(1 / 2) * g.nSq) := by ring
        rw [e]
        linarith
  rw [hsf, ← Finset.sum_fiberwise Finset.univ lab G,
    ← Finset.sum_fiberwise Finset.univ lab (beta lab), ← Finset.sum_neg_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun o _ => key o

/-- An assignment that is not a bijection loses at least `1/3`. -/
theorem sum_beta_le (lab : Fin n → Option (Fin n))
    (h : ¬∃ q : Equiv.Perm (Fin n), lab = fun j => some (q j)) :
    ∑ j, beta lab j ≤ n / 2 - 1 / 3 := by
  have hle : ∀ j, beta lab j ≤ 1 / 2 := fun j => by
    unfold beta
    split_ifs <;> norm_num
  have htot : ∑ _j : Fin n, (1 / 2 : ℝ) = n / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have key : ∃ j, beta lab j ≤ 1 / 6 ∨ ∃ k, k ≠ j ∧ beta lab j ≤ 1 / 3 ∧ beta lab k ≤ 1 / 3 := by
    by_cases hn : ∃ j, lab j = none
    · obtain ⟨j, hj⟩ := hn
      refine ⟨j, .inl ?_⟩
      simp [beta, hj]
    · have hs : ∀ j, ∃ i, lab j = some i := fun j =>
        Option.ne_none_iff_exists'.1 fun hj => hn ⟨j, hj⟩
      choose q hq using hs
      have hni : ¬Function.Injective q := fun hi =>
        h ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.1 hi), funext hq⟩
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨j, k, hjk, hne⟩ := hni
      have h2 : ∀ l, lab l = lab j → ∀ m, lab m = lab j → l ≠ m → beta lab l ≤ 1 / 3 := by
        intro l hl m hm hlm
        have hc : 2 ≤ (Finset.univ.filter fun p => lab p = lab l).card :=
          Finset.one_lt_card.2 ⟨l, by simp, m, by simp [hm, hl], hlm⟩
        have h0 : lab l ≠ none := by rw [hq l]; simp
        simp only [beta, ite_eq_right h0, ite_eq_left hc, le_refl]
      have hk : lab k = lab j := by rw [hq k, hq j, hjk]
      exact ⟨j, .inr ⟨k, Ne.symm hne, h2 j rfl k hk hne, h2 k hk j rfl (Ne.symm hne)⟩⟩
  obtain ⟨j, hj⟩ := key
  have hsum : ∀ S : Finset (Fin n),
      ∑ i ∈ S, (1 / 2 - beta lab i) ≤ ∑ i, (1 / 2 - beta lab i) := fun S =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => by
      have := hle i
      linarith
  have htot' : ∑ i, (1 / 2 - beta lab i) = n / 2 - ∑ i, beta lab i := by
    rw [Finset.sum_sub_distrib, htot]
  rcases hj with hj | ⟨k, hk, hj, hk'⟩
  · have := hsum {j}
    rw [Finset.sum_singleton] at this
    linarith
  · have := hsum {j, k}
    rw [Finset.sum_pair hk.symm] at this
    linarith

end Results.Exchange.Loc
