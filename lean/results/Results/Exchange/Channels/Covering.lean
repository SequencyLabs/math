import Results.Exchange.Channels.Moves

/-! The covering lemma (Lemma 13 of `notes/B/PROOF-2.md`), part of package B14. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- The new channel of the covering lemma: a bad electron goes to the nucleus next to it. -/
def IsMove (C : Fin n → E3) (a : ℝ) (x : Pos n) (α β : Fin n → Fin n) : Prop := ∀ i,
  (α i = i → goodO C a i (x i) → β i = i) ∧
  (α i = i → ∀ j, j ≠ i → ‖x i - C j‖ ≤ mm a → xij (C i) (C j) a (x i) ≤ 1000 → β i = j) ∧
  (α i ≠ i → (∀ l, l ≠ α i → a / 4 ≤ ‖x i - C l‖) → β i = α i) ∧
  (α i ≠ i → ∀ l, l ≠ α i → ‖x i - C l‖ < a / 4 → β i = l)

namespace Chan

/-- The logarithm of a channel. -/
def lY (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n)
    (x : Pos n) : ℝ :=
  nw α * Real.log (c.C8 * a * mm a * Real.log a)
    + (nw α * (nw α - 1) / 2 : ℕ) * Real.log a
    + ∑ i, (base c C a i (v i) (α i) (x i)
        + nw α * Real.log (Pch n a (tau (R0 a) ‖x i - C (α i)‖)))

/-- `Y_α = exp (lY α)`. -/
theorem Ychan_eq_exp (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n)
    (x : Pos n) (ha : 0 < a) (hB : 0 < c.C8 * a * mm a * Real.log a) :
    Ychan c C a v α x = Real.exp (lY c C a v α x) := by
  unfold Ychan lY
  rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hB,
    Real.exp_log ha, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [factor_split]

/-- The powers of `B`. -/
theorem e_add {k q : ℕ} (h : k + q ≤ 3) :
    k * (k - 1) / 2 + k * q ≤ (k + q) * (k + q - 1) / 2 := by
  have hk : k ≤ 3 := by omega
  have hq : q ≤ 3 := by omega
  interval_cases k <;> interval_cases q <;> omega

/-- The powers of `B` are at most `3`. -/
theorem e_le {k : ℕ} (h : k ≤ 3) : k * (k - 1) / 2 ≤ 3 := by
  interval_cases k <;> omega

/-- There are at most `n` wrong electrons. -/
theorem nw_le (α : Fin n → Fin n) : nw α ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- All large `a` are large. -/
theorem eventually_big (K : ℝ) : ∀ᶠ a in atTop, Big K a := by
  have h1 : ∀ᶠ a : ℝ in atTop, 600 ≤ Real.log a := Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 25 by norm_num)).bound
    (show (0 : ℝ) < 1 / 5 by norm_num)
  have h4 : ∀ᶠ a : ℝ in atTop, 100 ≤ a ^ (24 / 25 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h5 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 2000 by norm_num)
  filter_upwards [eventually_ge_atTop (100000 : ℝ), eventually_ge_atTop (2 * K), h1, h3, h4,
    h5] with a ha hK l1 m2 m3 l2
  have ha0 : 0 < a := by linarith
  have hm0 : 0 ≤ a ^ (1 / 25 : ℝ) := Real.rpow_nonneg ha0.le _
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hm0] at m2
  rw [id, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ha0.le] at l2
  refine ⟨ha, l1, ?_, ?_, by linarith⟩
  · unfold mm; linarith
  · have h6 : a ^ (1 / 25 : ℝ) * a ^ (24 / 25 : ℝ) = a := by
      rw [← Real.rpow_add ha0]; norm_num
    have := mul_le_mul_of_nonneg_left m3 hm0
    unfold mm; linarith

/-- The two claims of the covering lemma, for one large `a`. -/
theorem covering_at (hn : n = 2 ∨ n = 3) {c : Ch} (h1c : 1 ≤ c.C1) (h3c : 1 ≤ c.C3)
    (h8c : 1 ≤ c.C8) {a : ℝ} (h : Big (100 * K1 c + 100) a) (h8a : c.C8 ≤ a)
    (h8b : K1 c ≤ Real.log c.C8)
    {C : Fin n → E3} (hC : Equi a C) {v : Fin n → Ver n} (hv : Vok v) {x : Pos n}
    {α β : Fin n → Fin n} (hm : IsMove C a x α β) (hne : α ≠ β) :
    ((∃ i, α i ≠ i ∧ β i ≠ α i) →
      Real.exp (a / 4) * Ychan c C a v α x ≤ Ychan c C a v β x) ∧
    ((∀ i, α i ≠ i → β i = α i) →
      c.C8 * Real.exp (-K1 c) * Real.log a
          * (∏ i, Pch n a (tau (R0 a) ‖x i - C (β i)‖))
          * Ychan c C a v α x ≤ Ychan c C a v β x) := by
  have hn3 : n ≤ 3 := by omega
  have hn1 : 1 ≤ n := by omega
  have a1 := h.a_ge
  have a2 := h.log_ge
  have a3 := h.log_m
  have a4 := h.m_le
  have a5 := h.log_a
  have ha0 : 0 < a := by linarith
  have hK1 : 1100 ≤ K1 c := by unfold K1; linarith
  have hK : (0 : ℝ) ≤ 100 * K1 c + 100 := by linarith
  have hKC : 100 * c.C1 + 100 ≤ 100 * K1 c + 100 := by unfold K1; linarith
  have hm300 : 3000 ≤ mm a := by linarith
  have hm0 : 0 < mm a := by linarith
  have hlog0 : 0 < Real.log a := by linarith
  have hB : 0 < c.C8 * a * mm a * Real.log a := by
    have : 0 < c.C8 := by linarith
    positivity
  have hlogB : Real.log (c.C8 * a * mm a * Real.log a)
      = Real.log c.C8 + Real.log a + Real.log (mm a) + Real.log (Real.log a) := by
    have c8 : c.C8 ≠ 0 := by positivity
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero c8 ha0.ne') hm0.ne') hlog0.ne',
      Real.log_mul (mul_ne_zero c8 ha0.ne') hm0.ne', Real.log_mul c8 ha0.ne']
  have hlogam : Real.log (a * mm a) = Real.log a + Real.log (mm a) :=
    Real.log_mul ha0.ne' hm0.ne'
  have l8 : Real.log c.C8 ≤ Real.log a := Real.log_le_log (by linarith) h8a
  have l8' : 0 ≤ Real.log c.C8 := Real.log_nonneg h8c
  have lm : Real.log (mm a) ≤ Real.log a := Real.log_le_log hm0 (by linarith)
  have lm0 : 0 ≤ Real.log (mm a) := Real.log_nonneg (by linarith)
  have llog : Real.log (Real.log a) ≤ Real.log a := Real.log_le_self hlog0.le
  have llog0 : 0 ≤ Real.log (Real.log a) := Real.log_nonneg (by linarith)
  set D := Real.log (a * mm a) + K1 c with hD
  have hD0 : 0 ≤ D := by rw [hD, hlogam]; linarith
  -- one electron
  have one : ∀ i, base c C a i (v i) (α i) (x i) - D ≤ base c C a i (v i) (β i) (x i) ∧
      (α i ≠ i → β i ≠ α i →
        base c C a i (v i) (α i) (x i) + a / 3 ≤ base c C a i (v i) (β i) (x i)) := by
    intro i
    obtain ⟨m1, m2, m3, m4⟩ := hm i
    by_cases hb : β i = α i
    · rw [hb]
      exact ⟨by linarith, fun _ q => absurd rfl q⟩
    by_cases hi : α i = i
    · refine ⟨?_, fun q => absurd hi q⟩
      have hbad : ¬ goodO C a i (x i) := fun g => hb ((m1 hi g).trans hi.symm)
      unfold goodO at hbad
      push Not at hbad
      obtain ⟨j, hji, hR, hx⟩ := hbad
      rw [m2 hi j hji hR hx, hi]
      have := move_own hn3 h1c h3c h hK hC hji (v i) (hv i) (x i) hR hx
      linarith
    · have : ∃ l, l ≠ α i ∧ ‖x i - C l‖ < a / 4 := by
        by_contra q
        push Not at q
        exact hb (m3 hi q)
      obtain ⟨l, hl, hR⟩ := this
      rw [m4 hi l hl hR]
      have := move_wrong hn3 h1c h3c h hKC hC hi hl (v i) (hv i) (x i) hR
      exact ⟨by linarith, fun _ _ => this⟩
  have t0 : ∀ i j, 0 ≤ tau (R0 a) ‖x i - C j‖ := fun i j =>
    tau_nonneg _ (norm_nonneg _)
  set L : Fin n → Fin n → ℝ := fun i j => Real.log (Pch n a (tau (R0 a) ‖x i - C j‖)) with hL
  have L0 : ∀ i j, 0 ≤ L i j := fun i j => logP_nonneg (t0 i j)
  have L2 : ∀ i j, L i j ≤ 2 * Real.log a := fun i j =>
    logP_le_two hn1 (by linarith) (t0 i j)
  have hk : nw α ≤ 3 := (nw_le α).trans hn3
  have hk' : nw β ≤ 3 := (nw_le β).trans hn3
  rw [Ychan_eq_exp c C a v α x ha0 hB, Ychan_eq_exp c C a v β x ha0 hB]
  unfold lY
  have kR : (nw α : ℝ) ≤ 3 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ nw α := Nat.cast_nonneg _
  have k0' : (0 : ℝ) ≤ nw β := Nat.cast_nonneg _
  constructor
  · rintro ⟨i0, w1, w2⟩
    rw [← Real.exp_add, Real.exp_le_exp]
    have per : ∀ i, (if i = i0 then a / 3 + D else 0) - (D + 6 * Real.log a)
        ≤ (base c C a i (v i) (β i) (x i) + nw β * L i (β i))
          - (base c C a i (v i) (α i) (x i) + nw α * L i (α i)) := by
      intro i
      have u1 : 0 ≤ (nw β : ℝ) * L i (β i) := mul_nonneg k0' (L0 _ _)
      have u2 : (nw α : ℝ) * L i (α i) ≤ 3 * (2 * Real.log a) :=
        mul_le_mul kR (L2 _ _) (L0 _ _) (by norm_num)
      split_ifs with hi
      · subst hi
        have := (one i).2 w1 w2
        linarith
      · have := (one i).1
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i0,
      ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have nR : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
    have u3 : (n : ℝ) * (D + 6 * Real.log a) ≤ 3 * (D + 6 * Real.log a) :=
      mul_le_mul_of_nonneg_right nR (by linarith)
    have u4 : (nw α : ℝ) * Real.log (c.C8 * a * mm a * Real.log a)
        ≤ 3 * (4 * Real.log a) :=
      mul_le_mul kR (by rw [hlogB]; linarith) (by rw [hlogB]; linarith) (by norm_num)
    have u5 : 0 ≤ (nw β : ℝ) * Real.log (c.C8 * a * mm a * Real.log a) :=
      mul_nonneg k0' (by rw [hlogB]; linarith)
    have u6 : ((nw α * (nw α - 1) / 2 : ℕ) : ℝ) * Real.log a ≤ 3 * Real.log a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast e_le hk) hlog0.le
    have u7 : 0 ≤ ((nw β * (nw β - 1) / 2 : ℕ) : ℝ) * Real.log a :=
      mul_nonneg (Nat.cast_nonneg _) hlog0.le
    have u8 : D ≤ 2 * Real.log a + K1 c := by rw [hD, hlogam]; linarith
    simp only [hL] at hsum
    linarith
  · intro only
    set J := Finset.univ.filter fun i => α i = i ∧ β i ≠ i with hJ
    have memJ : ∀ i, i ∈ J ↔ α i = i ∧ β i ≠ i := fun i => by simp [hJ]
    have same : ∀ i, i ∉ J → β i = α i := by
      intro i hi
      by_cases q : α i = i
      · rw [q]
        by_contra r
        exact hi ((memJ i).2 ⟨q, r⟩)
      · exact only i q
    have hq : 1 ≤ J.card := by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
      intro e
      exact hne (funext fun i => (same i (by rw [e]; simp)).symm)
    have hnw : nw β = nw α + J.card := by
      unfold nw
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, memJ]
        constructor
        · intro hb
          by_cases q : α i = i
          · exact Or.inr ⟨q, hb⟩
          · exact Or.inl q
        · rintro (q | q)
          · rwa [only i q]
          · exact q.2
      · rw [Finset.disjoint_left]
        intro i hi hj
        exact (Finset.mem_filter.1 hi).2 ((memJ i).1 hj).1
    have qR : (1 : ℝ) ≤ J.card := by exact_mod_cast hq
    have hkR : (nw β : ℝ) = nw α + J.card := by exact_mod_cast hnw
    have per : ∀ i, L i (β i) - (if i ∈ J then D + nw α * Real.log a else 0)
        ≤ (base c C a i (v i) (β i) (x i) + nw β * L i (β i))
          - (base c C a i (v i) (α i) (x i) + nw α * L i (α i)) := by
      intro i
      have u1 : L i (β i) ≤ (J.card : ℝ) * L i (β i) := le_mul_of_one_le_left (L0 _ _) qR
      rw [hkR, add_mul]
      split_ifs with hi
      · obtain ⟨q1, q2⟩ := (memJ i).1 hi
        have hbad : ¬ goodO C a i (x i) := fun g => q2 ((hm i).1 q1 g)
        unfold goodO at hbad
        push Not at hbad
        obtain ⟨j, hji, hR, -⟩ := hbad
        have hr : ‖x i - C i‖ ≤ a + mm a := by
          have := norm_sub_le_norm_sub_add_norm_sub (x i) (C j) (C i)
          have := hC j i hji
          linarith
        have La : L i (α i) ≤ Real.log a := by
          rw [q1]
          refine logP_le_one hn1 (by linarith) (t0 i i) ?_
          have := (h.tau0 hK (norm_nonneg (x i - C i)) (by linarith)).2.1
          linarith
        have u2 := mul_le_mul_of_nonneg_left La k0
        have u3 : 0 ≤ (nw α : ℝ) * L i (β i) := mul_nonneg k0 (L0 _ _)
        have := (one i).1
        linarith
      · rw [same i hi] at u1 ⊢
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at hsum
    have hP : ∏ i, Pch n a (tau (R0 a) ‖x i - C (β i)‖) = Real.exp (∑ i, L i (β i)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ =>
        (Real.exp_log (lt_of_lt_of_le one_pos (one_le_Pch (t0 _ _)))).symm
    have hw : c.C8 * Real.exp (-K1 c) * Real.log a
        = Real.exp (Real.log c.C8 - K1 c + Real.log (Real.log a)) := by
      rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith),
        Real.exp_log hlog0]
    rw [hP, hw, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have u4 : Real.log c.C8 - K1 c + Real.log (Real.log a)
        ≤ J.card * (Real.log c.C8 - K1 c + Real.log (Real.log a)) :=
      le_mul_of_one_le_left (by linarith) qR
    have u5 : ((nw α * (nw α - 1) / 2 : ℕ) : ℝ) + nw α * J.card
        ≤ ((nw β * (nw β - 1) / 2 : ℕ) : ℝ) := by
      have : nw α * (nw α - 1) / 2 + nw α * J.card ≤ nw β * (nw β - 1) / 2 := by
        rw [hnw]; exact e_add (by omega)
      exact_mod_cast this
    have u6 := mul_le_mul_of_nonneg_right u5 hlog0.le
    have eB : (nw β : ℝ) * Real.log (c.C8 * a * mm a * Real.log a)
        = nw α * Real.log (c.C8 * a * mm a * Real.log a)
          + J.card * (Real.log c.C8 - K1 c + Real.log (Real.log a))
          + J.card * D := by
      rw [hkR, hD, hlogam, hlogB]; ring
    simp only [hL] at hsum ⊢
    linarith

end Chan

open Chan in
/-- Lemma 13. -/
theorem covering (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∃ b : ℝ, 0 < b ∧ ∀ C8 : ℝ, 1 ≤ C8 → 1 ≤ C8 * b → ∀ᶠ a in atTop, ∀ C : Fin n → E3,
    Equi a C → ∀ v : Fin n → Ver n, Vok v → ∀ (x : Pos n) (α β : Fin n → Fin n),
    IsMove C a x α β → α ≠ β →
      ((∃ i, α i ≠ i ∧ β i ≠ α i) →
        Real.exp (a / 4) * Ychan ⟨c.C1, c.C3, C8⟩ C a v α x
          ≤ Ychan ⟨c.C1, c.C3, C8⟩ C a v β x) ∧
      ((∀ i, α i ≠ i → β i = α i) →
        C8 * b * Real.log a * (∏ i, Pch n a (tau (R0 a) ‖x i - C (β i)‖))
            * Ychan ⟨c.C1, c.C3, C8⟩ C a v α x
          ≤ Ychan ⟨c.C1, c.C3, C8⟩ C a v β x) := by
  refine ⟨Real.exp (-K1 c), Real.exp_pos _, fun C8 h8 h8b => ?_⟩
  have hl : K1 c ≤ Real.log C8 := by
    have := Real.log_nonneg h8b
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  filter_upwards [eventually_big (100 * K1 c + 100), eventually_ge_atTop C8] with a ha h8a
  intro C hC v hv x α β hm hne
  exact covering_at (c := ⟨c.C1, c.C3, C8⟩) hn h1 h3 h8 ha h8a hl hC hv hm hne

end Results.Exchange
