import Results.Exchange.SlabSize.End

/-! Section 9.2, items 4 and 5: the exponents of the two dominant classes for the front
and lateral versions (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The versions occurring in the barriers. -/
def Adm (p q : Fin n) (v : Fin n → Ver n) : Prop :=
  (v p = .plain ∨ v p = .front ∨ v p = .lat q) ∧
    (v q = .plain ∨ v q = .front ∨ v q = .lat p) ∧
    ∀ o ∈ others p q, v o = .plain ∨ v o = .front

/-- One if a moving electron is in the front version. -/
def Gv (p q : Fin n) (v : Fin n → Ver n) : ℝ := by
  classical exact if v p = .front ∨ v q = .front then 1 else 0

/-- The other electrons do not depend on the order of `p`, `q`. -/
theorem others_swap (p q : Fin n) : others q p = others p q := by
  unfold others
  exact Finset.erase_right_comm

/-- Admissibility is symmetric in `p`, `q`. -/
theorem Adm.swap {p q : Fin n} {v : Fin n → Ver n} (h : Adm p q v) : Adm q p v :=
  ⟨h.2.1, h.1, fun o ho => h.2.2 o (by rwa [others_swap] at ho)⟩

/-- `Gv` is symmetric in `p`, `q`. -/
theorem Gv_swap (p q : Fin n) (v : Fin n → Ver n) : Gv q p v = Gv p q v := by
  classical
  unfold Gv
  exact if_congr or_comm rfl rfl

/-- The size of the extra exponent in units of `c₀`. -/
def stf (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n)
    (y : E3) : ℝ :=
  if α i = i then
    match v i with
    | .plain => 0
    | .front => ‖y - C i‖
    | .lat j => max (exc (C i) (C j) a y) 0
  else
    match v i with
    | .plain => 0
    | .front => a + ‖y - C (α i)‖
    | .lat l => (if α i = l then 0 else a) + 2 * ‖y - C (α i)‖

/-- The extra exponent is at most `c₀` times `stf`, up to the losses. -/
theorem bet_stf {A a : ℝ} (hT : TauOK A) (B : BigY A a) (C : Fin n → E3)
    (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n) (y : E3) :
    bet C a v α i y ≤ c0 * stf C a v α i y + (A + 1) * Real.log a
      + (A + 1) * ‖y - C (α i)‖ / a := by
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have lA := B.log
  have A0' := hT.1
  have x1 : 0 ≤ (A + 1) * Real.log a := mul_nonneg (by linarith) (by linarith)
  have x2 : 0 ≤ (A + 1) * ‖y - C (α i)‖ / a :=
    div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) a0.le
  unfold bet stf
  split_ifs with h
  · rw [h] at x2 ⊢
    cases v i with
    | plain => change (0 : ℝ) ≤ _; simp only [mul_zero]; linarith
    | front => exact betaO_front hT B C i y
    | lat j => exact betaO_lat hT B C i j y
  · cases v i with
    | plain => change (0 : ℝ) ≤ _; simp only [mul_zero]; linarith
    | front =>
      have := betaW_front hT B C (α i) y
      simp only
      linarith
    | lat l =>
      have := betaW_lat hT B C (α i) l y
      simp only
      split_ifs at this ⊢ <;> linarith

/-- The exponent of one electron in terms of `stf`. -/
theorem ev_stf {c : Ch} {A A' a : ℝ} (hT : TauOK A) (B : BigY A a) {C : Fin n → E3}
    {p q : Fin n}
    (h : ∀ k ≤ n, ∀ (i : Fin n) (v : Ver n) (y : E3),
      logO c C a k i v y ≤ -‖y - C i‖ + betaO C a i v y + A' * Real.log a
        + A' * ‖y - C i‖ / a ∧
      logQ c C a k i v y
        ≤ -a - ‖y - C i‖ + betaW C a i v y + A' * Real.log a + A' * ‖y - C i‖ / a)
    (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n) (y : E3) :
    ev c C a p q v α i y ≤ tb C a p q α i y + 2 * c0 * stf C a v α i y
      + 2 * ((A' + (A + 1)) * Real.log a) + 2 * (A' + (A + 1)) * (‖y - C (α i)‖ / a) := by
  have h1 := ev_le (p := p) (q := q) h v α i y
  have h2 := bet_stf hT B C v α i y
  have e : 2 * (A' + (A + 1)) * (‖y - C (α i)‖ / a)
      = 2 * (A' * ‖y - C (α i)‖ / a) + 2 * ((A + 1) * ‖y - C (α i)‖ / a) := by ring
  have e2 : (A' + (A + 1)) * Real.log a = A' * Real.log a + (A + 1) * Real.log a := by ring
  linarith

/-- The exponents of the two dominant classes. -/
theorem dom_sum {a k : ℝ} (ha : 100 ≤ a) (k0 : 0 ≤ k) (ka : 16 * k ≤ a) {C : Fin n → E3}
    (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) {v : Fin n → Ver n} (hv : Adm p q v)
    {α : Fin n → Fin n} (hα : α = id ∨ α = al p q) (x : Pos n) (hs : |slab C a p q x| ≤ 2) :
    ∑ i, (tb C a p q α i (x i) + 2 * c0 * stf C a v α i (x i)
        + k * (‖x i - C (α i)‖ / a))
      ≤ -2 * a + 2 * c0 * (Gv p q v * a) + 4 * c0 + 2 * k := by
  have a0 : 0 < a := by linarith
  have c00 : 0 < c0 := by unfold c0; norm_num
  have cv : c0 = 1 / 40000 := rfl
  have pp : Pair p q p q := Or.inl ⟨rfl, rfl⟩
  have qq : Pair p q q p := Or.inr ⟨rfl, rfl⟩
  have slabR := (slab_table (by linarith) hC hpq x).1 hs
  have ka' : k / a ≤ 1 / 16 := by
    rw [div_le_iff₀ a0]; linarith
  have kk : ∀ r E : ℝ, 0 ≤ E → 2 * (r - a) ≤ E → 0 ≤ r → k * (r / a) ≤ k + E / 16 := by
    intro r E E0 hr r0
    have e : k * (r / a) = k / a * r := by ring
    have e2 : k / a * (a + E / 2) = k + k / a * (E / 2) := by field_simp
    have h1 := mul_le_mul_of_nonneg_left (show r ≤ a + E / 2 by linarith)
      (show 0 ≤ k / a from div_nonneg k0 a0.le)
    have h2 := mul_le_mul_of_nonneg_right ka' (show 0 ≤ E / 2 by linarith)
    linarith
  have al_o : ∀ i ∈ others p q, α i = i := by
    intro i hi
    rcases hα with rfl | rfl
    · rfl
    · exact al_ne (mem_others.1 hi).1
  have rest : ∑ i ∈ others p q, (tb C a p q α i (x i) + 2 * c0 * stf C a v α i (x i)
      + k * (‖x i - C (α i)‖ / a)) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => ?_
    have r0 : 0 ≤ ‖x i - C i‖ := norm_nonneg _
    have st : stf C a v α i (x i) ≤ ‖x i - C i‖ := by
      unfold stf
      rw [ite_eq_left (al_o i hi)]
      rcases hv.2.2 i hi with h | h <;> rw [h]
      exact r0
    have h1 := mul_le_mul_of_nonneg_left st (show 0 ≤ 2 * c0 by linarith)
    have h2 : k * (‖x i - C i‖ / a) ≤ ‖x i - C i‖ / 16 := by
      have := mul_le_mul_of_nonneg_right ka' r0
      have e : k * (‖x i - C i‖ / a) = k / a * ‖x i - C i‖ := by ring
      linarith
    rw [tb_other hi _ (al_o i hi), al_o i hi]
    rw [cv] at h1 ⊢
    linarith
  rw [sum_pq hpq]
  refine (add_le_add_right rest _).trans ?_
  rw [add_zero]
  classical
  have G0 : 0 ≤ Gv p q v * a := by
    unfold Gv
    split_ifs
    · linarith
    · simp
  have Gf : v p = .front ∨ v q = .front → Gv p q v * a = a := by
    intro h
    unfold Gv
    rw [ite_eq_left h, one_mul]
  rcases hα with rfl | rfl
  · -- every electron at its own nucleus
    obtain ⟨p1, p2, p3, p4⟩ := two_le_excess (y := x p) (hC p q hpq)
    obtain ⟨q1, q2, q3, q4⟩ := two_le_excess (y := x q) (hC q p hpq.symm)
    set rp := ‖x p - C p‖ with hrp
    set rq := ‖x q - C q‖ with hrq
    set Ep := rp + ‖x p - C q‖ - a with hEp
    set Eq' := rq + ‖x q - C p‖ - a with hEq
    have rp0 : 0 ≤ rp := norm_nonneg _
    have rq0 : 0 ≤ rq := norm_nonneg _
    have both : rp + rq ≤ a + 2 + Ep + Eq' := by rw [hEp, hEq]; linarith
    have st : stf C a v id p (x p) + stf C a v id q (x q)
        ≤ Gv p q v * a + 2 + Ep + Eq' := by
      have xp : max (exc (C p) (C q) a (x p)) 0 = Ep := max_eq_left p2
      have xq : max (exc (C q) (C p) a (x q)) 0 = Eq' := max_eq_left q2
      unfold stf
      rw [ite_eq_left (id_eq p), ite_eq_left (id_eq q)]
      rcases hv.1 with h1 | h1 | h1 <;> rcases hv.2.1 with h2 | h2 | h2 <;>
        simp only [h1, h2, xp, xq, ← hrp, ← hrq] <;>
        first
          | (rw [Gf (Or.inl h1)]; linarith)
          | (rw [Gf (Or.inr h2)]; linarith)
          | linarith
    have kp := kk rp Ep p2 p1 rp0
    have kq := kk rq Eq' q2 q1 rq0
    have st' := mul_le_mul_of_nonneg_left st (show 0 ≤ 2 * c0 by linarith)
    rw [tb_own hpq pp (id_eq p), tb_own hpq qq (id_eq q), ← hrp, ← hrq, ← hEp, ← hEq]
    simp only [id_eq, ← hrp, ← hrq]
    rw [cv] at st' ⊢
    linarith
  · -- the electron `p` at the nucleus of `q`
    have ap : al p q p = q := al_p p q
    have aq : al p q q = q := al_ne hpq.symm
    obtain ⟨q1, q2, q3, q4⟩ := two_le_excess (y := x q) (hC q p hpq.symm)
    have p4 := (two_le_excess (y := x p) (hC p q hpq)).2.2.1
    set rp := ‖x p - C p‖ with hrp
    set R := ‖x p - C q‖ with hR
    set rq := ‖x q - C q‖ with hrq
    set Eq' := rq + ‖x q - C p‖ - a with hEq
    have R0' : 0 ≤ R := norm_nonneg _
    have rq0 : 0 ≤ rq := norm_nonneg _
    have rE : rq ≤ Eq' + R + 2 := by rw [hEq]; linarith
    have st : stf C a v (al p q) p (x p) + stf C a v (al p q) q (x q)
        ≤ Gv p q v * a + 2 + 3 * R + 2 * Eq' := by
      have xq : max (exc (C q) (C p) a (x q)) 0 = Eq' := max_eq_left q2
      unfold stf
      rw [ite_eq_right (show al p q p ≠ p by rw [ap]; exact hpq.symm), ite_eq_left aq, ap]
      rcases hv.1 with h1 | h1 | h1 <;> rcases hv.2.1 with h2 | h2 | h2 <;>
        simp only [h1, h2, xq, ite_true, ← hR, ← hrq] <;>
        first
          | (rw [Gf (Or.inl h1)]; linarith)
          | (rw [Gf (Or.inr h2)]; linarith)
          | linarith
    have kq := kk rq Eq' q2 q1 rq0
    have kR : k * (R / a) ≤ R / 16 := by
      have := mul_le_mul_of_nonneg_right ka' R0'
      have e : k * (R / a) = k / a * R := by ring
      linarith
    have st' := mul_le_mul_of_nonneg_left st (show 0 ≤ 2 * c0 by linarith)
    have tp : tb C a p q (al p q) p (x p) ≤ -a - 2 * R := tb_partner a0.le hC hpq pp ap (x p)
    rw [tb_own hpq qq aq, ← hrq, ← hEq, ap, aq, ← hR, ← hrq]
    rw [cv] at st' ⊢
    linarith

end Slab
end Results.Exchange
