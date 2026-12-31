import Results.Exchange.Uniform.Channel

/-! Bounds for the supersolutions `Y` on `M_δ` (part of package B21). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Unif

variable {n : ℕ} {d B a : ℝ} {c : Ch} {C : Fin n → E3} {p q : Fin n} {x : Pos n}

/-- The prefactor of a channel is at most `a^15`. -/
theorem pref_le (hn : n ≤ 3) (h : Big d B c.C8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (h8 : 1 ≤ c.C8) (α : Fin n → Fin n) :
    0 ≤ (c.C8 * a * mm a * Real.log a) ^ nw α * a ^ (nw α * (nw α - 1) / 2) ∧
      (c.C8 * a * mm a * Real.log a) ^ nw α * a ^ (nw α * (nw α - 1) / 2)
        ≤ Real.exp (15 * Real.log a) := by
  obtain ⟨ha, l4, -, -, -, m1, ma, la⟩ := h.facts hd hd1
  have a1 : 1 ≤ a := by linarith [h.base]
  have h80 : 0 ≤ c.C8 := by linarith
  have m0 : 0 ≤ mm a := by linarith
  have l0 : 0 ≤ Real.log a := by linarith
  have hb0 : 0 ≤ c.C8 * a * mm a * Real.log a :=
    mul_nonneg (mul_nonneg (mul_nonneg h80 ha.le) m0) l0
  have hb : c.C8 * a * mm a * Real.log a ≤ a ^ 4 := by
    have h1 : c.C8 * a * mm a * Real.log a ≤ a * a * a * a :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h.c8le ha.le) ma m0
        (mul_nonneg ha.le ha.le)) (by linarith) l0 (by positivity)
    exact h1.trans_eq (by ring)
  have hk : nw α ≤ 3 := by
    refine le_trans ?_ hn
    unfold nw
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  have hk2 : nw α * (nw α - 1) / 2 ≤ 3 := by
    have : nw α * (nw α - 1) ≤ 3 * 2 := Nat.mul_le_mul hk (by omega)
    omega
  refine ⟨mul_nonneg (pow_nonneg hb0 _) (pow_nonneg ha.le _), ?_⟩
  have e : Real.exp (15 * Real.log a) = a ^ 15 := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log ha]
  have h1 : (c.C8 * a * mm a * Real.log a) ^ nw α ≤ a ^ 12 := by
    calc (c.C8 * a * mm a * Real.log a) ^ nw α ≤ (a ^ 4) ^ nw α := pow_le_pow_left₀ hb0 hb _
      _ ≤ (a ^ 4) ^ 3 := pow_le_pow_right₀ (one_le_pow₀ a1) hk
      _ = a ^ 12 := by ring
  rw [e, show a ^ 15 = a ^ 12 * a ^ 3 by ring]
  exact mul_le_mul h1 (pow_le_pow_right₀ a1 hk2) (pow_nonneg ha.le _) (pow_nonneg ha.le _)

/-- Every channel is nonnegative. -/
theorem Ychan_nonneg (hn : n ≤ 3) (h : Big d B c.C8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (h8 : 1 ≤ c.C8) (v : Fin n → Ver n) (α : Fin n → Fin n) (y : Pos n) :
    0 ≤ Ychan c C a v α y :=
  mul_nonneg (pref_le hn h hd hd1 h8 α).1
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- One channel on `M_δ`, with the loss `a^A`. -/
theorem Ychan_M (hn : n ≤ 3) (h : Big d B c.C8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (h8 : 1 ≤ c.C8)
    (hB : ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧ tau R r - max (r - R) 0
      ≤ B + Real.log (max 1 (r / R)))
    (hC : Equi a C) (hx : Pt C a d p q x) {A : ℝ}
    (hA : ∀ k ≤ n, ∀ (i : Fin n) (v : Ver n) (y : E3), logO c C a k i v y
        ≤ -‖y - C i‖ + betaO C a i v y + A * Real.log a + A * ‖y - C i‖ / a ∧
      logQ c C a k i v y
        ≤ -a - ‖y - C i‖ + betaW C a i v y + A * Real.log a + A * ‖y - C i‖ / a)
    {v : Fin n → Ver n} (hv : Vpq p q v) (α : Fin n → Fin n) :
    Ychan c C a v α x ≤ Real.exp ((18 + 3 * |A|) * Real.log a + 12 * |A|
      + (∑ i, (-‖x i - C i‖ + Bfr C x v i)) - (if α = id then 0 else d / 2 * a)) := by
  obtain ⟨ha, l4, -, -, -, -, -, la⟩ := h.facts hd hd1
  have l0 : 0 ≤ Real.log a := by linarith
  have hk : nw α ≤ n := by
    unfold nw
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  have da0 : 0 ≤ d / 2 * a := by positivity
  have hAl : A * Real.log a ≤ |A| * Real.log a := mul_le_mul_of_nonneg_right (le_abs_self A) l0
  have hAr : ∀ D : ℝ, 0 ≤ D → D ≤ 4 * a → A * D / a ≤ 4 * |A| := by
    intro D D0 D4
    rw [div_le_iff₀ ha]
    have := mul_le_mul (le_abs_self A) D4 D0 (abs_nonneg A)
    linarith
  have hr : ∀ i, ‖x i - C i‖ ≤ a := fun i =>
    (hx.r_le i).trans (mul_le_of_le_one_left ha.le (by linarith))
  have hD : ∀ i j, j ≠ i → ‖x i - C j‖ ≤ 4 * a := by
    intro i j hij
    have := norm_sub_le_norm_sub_add_norm_sub (x i) (C i) (C j)
    rw [hC i j hij.symm] at this
    linarith [hr i]
  have one : ∀ i, (if α i = i then logO c C a (nw α) i (v i) (x i)
        else logQ c C a (nw α) (α i) (v i) (x i))
      ≤ (-‖x i - C i‖ + Bfr C x v i) + ((|A| + 1) * Real.log a + 4 * |A|)
        - (if α i = i then 0 else d / 2 * a) := by
    intro i
    split_ifs with hi
    · have h1 := (hA _ hk i (v i) (x i)).1
      have h2 := betaO_M h hd hd1 hB hC hx hv i
      have h3 := hAr _ (norm_nonneg (x i - C i)) (by linarith [hr i])
      linarith
    · have h1 := (hA _ hk (α i) (v i) (x i)).2
      have h2 := betaW_M h hd hd1 hB hC hx hv hi
      have h3 := hAr _ (norm_nonneg (x i - C (α i))) (hD i _ hi)
      linarith
  have pen : (if α = id then 0 else d / 2 * a) ≤ ∑ i, (if α i = i then 0 else d / 2 * a) := by
    split_ifs with h1
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> linarith
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
      have hi' : α i ≠ i := by simpa using hi
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => if α i = i then (0 : ℝ) else d / 2 * a)
        (fun i _ => by split_ifs <;> linarith) (Finset.mem_univ i))
      simp [hi']
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul] at hs
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  have h3 : (n : ℝ) * ((|A| + 1) * Real.log a + 4 * |A|)
      ≤ 3 * ((|A| + 1) * Real.log a + 4 * |A|) :=
    mul_le_mul_of_nonneg_right hn'
      (add_nonneg (mul_nonneg (by positivity) l0) (by positivity))
  unfold Ychan
  rw [← Real.exp_sum]
  refine (mul_le_mul_of_nonneg_right (pref_le hn h hd hd1 h8 α).2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The number of channels. -/
theorem sum_const_le (hn : n ≤ 3) {M : ℝ} (hM : 0 ≤ M) :
    ∑ _α : Fin n → Fin n, M ≤ 27 * M := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have : Fintype.card (Fin n → Fin n) ≤ 27 := by
    interval_cases n <;> decide
  exact_mod_cast this

/-- `Y` on `M_δ`, with the loss `a^A`. -/
theorem Y_M (hn : n ≤ 3) (h : Big d B c.C8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (h8 : 1 ≤ c.C8)
    (hB : ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧ tau R r - max (r - R) 0
      ≤ B + Real.log (max 1 (r / R)))
    (hC : Equi a C) (hx : Pt C a d p q x) {A : ℝ}
    (hA : ∀ k ≤ n, ∀ (i : Fin n) (v : Ver n) (y : E3), logO c C a k i v y
        ≤ -‖y - C i‖ + betaO C a i v y + A * Real.log a + A * ‖y - C i‖ / a ∧
      logQ c C a k i v y
        ≤ -a - ‖y - C i‖ + betaW C a i v y + A * Real.log a + A * ‖y - C i‖ / a)
    {v : Fin n → Ver n} (hv : Vpq p q v) :
    0 ≤ Yfun c C a v x ∧ Yfun c C a v x ≤ 27 * Real.exp ((18 + 3 * |A|) * Real.log a + 12 * |A|
      + ∑ i, (-‖x i - C i‖ + Bfr C x v i)) := by
  obtain ⟨ha, -, -, -, -, -, -, -⟩ := h.facts hd hd1
  refine ⟨Finset.sum_nonneg fun α _ => Ychan_nonneg hn h hd hd1 h8 v α x, ?_⟩
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (sum_const_le hn (Real.exp_pos _).le)
  refine (Ychan_M hn h hd hd1 h8 hB hC hx hA hv α).trans (Real.exp_le_exp.2 ?_)
  have : 0 ≤ (if α = id then 0 else d / 2 * a) := by
    split_ifs
    · exact le_rfl
    · positivity
  linarith

/-- `σ = 1` beyond `1`. -/
theorem sig_one {t : ℝ} (h : 1 ≤ t) : sig t = 1 := by
  unfold sig
  rw [ite_eq_right (by linarith), ite_eq_left h]

/-- Far from its nucleus, an electron is not smoothed. -/
theorem star_far {R : ℝ} {c₀ y : E3} (hR : 0 < R0 a) (hy : 2 * R0 a ≤ R) (e : ‖y - c₀‖ = R) :
    star a c₀ y = y := by
  have : 1 ≤ ‖y - c₀‖ / R0 a - 1 := by
    have : 2 ≤ ‖y - c₀‖ / R0 a := by rw [le_div_iff₀ hR, e]; exact hy
    linarith
  unfold star
  rw [sig_one this, one_smul, add_sub_cancel]

/-- Near its nucleus, an electron is moved onto it. -/
theorem star_near {c₀ y : E3} (hR : 0 < R0 a) (hy : ‖y - c₀‖ ≤ R0 a) : star a c₀ y = c₀ := by
  have : ‖y - c₀‖ / R0 a - 1 ≤ 0 := by
    have : ‖y - c₀‖ / R0 a ≤ 1 := by rwa [div_le_one hR]
    linarith
  unfold star
  rw [Chan.sig_of_nonpos this, zero_smul, add_zero]

/-- The smoothed positions of the moving and of the resting electrons. -/
theorem stars_M (h : Big d B c.C8 a) (hd : 0 < d) (hd1 : d < 1 / 4) (hx : Pt C a d p q x) :
    (∀ i, i = p ∨ i = q → star a (C i) (x i) = x i) ∧
      ∀ i, i ≠ p → i ≠ q → star a (C i) (x i) = C i := by
  obtain ⟨ha, l4, ld, -, eR, -, -, -⟩ := h.facts hd hd1
  have hR : 0 < R0 a := by rw [eR]; linarith
  refine ⟨fun i hi => star_far hR ?_ rfl, fun i h1 h2 => star_near hR ?_⟩
  · have := hx.own i hi
    have := h.loga
    rw [eR]; linarith
  · have := hx.rest i h1 h2
    rw [eR]; linarith

/-- The identity channel on `M_δ`, without a loss. -/
theorem Yid_M (hn : n ≤ 3) (h : Big d B c.C8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (hC : Equi a C) (hpq : p ≠ q) (hx : Pt C a d p q x) {A : ℝ}
    (hA : ∀ (k : ℕ) (i : Fin n) (y : E3),
      logO c C a k i .plain y ≤ -‖y - C i‖ + (∑ j ∈ Finset.univ.erase i,
          (-Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
            + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y)))
        + A + A * ‖y - C i‖ / a + A * Real.log (1 + max (‖y - C i‖ - a) 0 / mm a)
        + k * Real.log (Pch n a (tau (R0 a) ‖y - C i‖))) :
    Ychan c C a (fun _ => .plain) id x
      ≤ Real.exp ((∑ i, -‖x i - C i‖) + (6 * Real.log (3 / d) + 6 * |A|))
        * ((1 + 2 * a) / (1 + xij (C p) (C q) a (x p)))
        * ((1 + 2 * a) / (1 + xij (C q) (C p) a (x q))) := by
  obtain ⟨ha, l4, ld, -, eR, m1, -, -⟩ := h.facts hd hd1
  have a1 : 1 ≤ a := by linarith [h.base]
  have m0 : 0 < mm a := by linarith
  obtain ⟨S1, S2⟩ := stars_M h hd hd1 hx
  set ξp := xij (C p) (C q) a (x p) with hξp
  set ξq := xij (C q) (C p) a (x q) with hξq
  have p0 : 0 ≤ ξp := Chan.xij_nonneg (hC p q hpq)
  have q0 : 0 ≤ ξq := Chan.xij_nonneg (hC q p hpq.symm)
  set lp := Real.log ((1 + 2 * a) / (1 + ξp)) with hlp
  set lq := Real.log ((1 + 2 * a) / (1 + ξq)) with hlq
  have l3 : 0 ≤ Real.log (3 / d) :=
    Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hr : ∀ i, ‖x i - C i‖ ≤ a := fun i =>
    (hx.r_le i).trans (mul_le_of_le_one_left ha.le (by linarith))
  have hbe : ∀ i, be a ‖x i - C i‖ = 0 := by
    intro i
    refine Chan.sig_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ m0.le)
    have h1 := hx.r_le i
    have h2 := h.mmle
    have : 0 ≤ d * a := by positivity
    linarith
  have third : ∀ i j, i = p ∨ i = q → j ≠ i →
      -Real.log ((1 + xij (C i) (C j) a (x i)) / (1 + 2 * a)) ≤ Real.log (3 / d) := by
    intro i j _ hij
    have h1 : a ≤ ‖x i - C j‖ + ‖x i - C i‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (C i) (x i) (C j)
      rw [hC i j hij.symm, norm_sub_rev (C i)] at this
      linarith
    have h2 := hx.r_le i
    have h3 : d * a ≤ xij (C i) (C j) a (x i) := by unfold xij; linarith
    have h4 : 0 < 1 + xij (C i) (C j) a (x i) := by
      have : 0 ≤ d * a := by positivity
      linarith
    rw [← Real.log_inv, inv_div]
    refine Real.log_le_log (div_pos (by linarith) h4) ?_
    rw [div_le_div_iff₀ h4 hd]
    have := mul_le_mul_of_nonneg_left a1 hd.le
    nlinarith
  have key : ∀ i, (∑ j ∈ Finset.univ.erase i,
        (-Real.log ((1 + xij (C i) (C j) a (star a (C i) (x i))) / (1 + 2 * a))
          + be a ‖x i - C i‖ * ell a (xij (C i) (C j) a (x i))))
      ≤ (if i = p then lp else 0) + (if i = q then lq else 0) + 2 * Real.log (3 / d) := by
    intro i
    simp only [hbe i, zero_mul, add_zero]
    have card : ∀ s : Finset (Fin n), s.card ≤ 2 → ∀ f : Fin n → ℝ,
        (∀ j ∈ s, f j ≤ Real.log (3 / d)) → ∑ j ∈ s, f j ≤ 2 * Real.log (3 / d) := by
      intro s hs f hf
      refine (Finset.sum_le_card_nsmul s f _ hf).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) l3
    have c2 : (Finset.univ.erase i).card ≤ 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
    have own : ∀ k, (i = p ∧ k = q) ∨ (i = q ∧ k = p) →
        ∑ j ∈ Finset.univ.erase i,
            -Real.log ((1 + xij (C i) (C j) a (star a (C i) (x i))) / (1 + 2 * a))
          ≤ Real.log ((1 + 2 * a) / (1 + xij (C i) (C k) a (x i)))
            + 2 * Real.log (3 / d) := by
      intro k hk
      have hi : i = p ∨ i = q := hk.imp And.left And.left
      have hki : k ≠ i := by
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpq.symm
        · exact hpq
      have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
      rw [S1 i hi, ← Finset.add_sum_erase _ _ hmem]
      refine add_le_add (le_of_eq (by rw [← Real.log_inv, inv_div]))
        (card _ ((Finset.card_erase_le).trans c2) _ fun j hj => ?_)
      exact third i j hi (Finset.mem_erase.1 (Finset.mem_of_mem_erase hj)).1
    by_cases hip : i = p
    · have hiq : i ≠ q := hip ▸ hpq
      rw [ite_eq_left hip, ite_eq_right hiq, add_zero]
      refine (own q (Or.inl ⟨hip, rfl⟩)).trans_eq ?_
      rw [hlp, hξp, hip]
    by_cases hiq : i = q
    · rw [ite_eq_right hip, ite_eq_left hiq, zero_add]
      refine (own p (Or.inr ⟨hiq, rfl⟩)).trans_eq ?_
      rw [hlq, hξq, hiq]
    rw [ite_eq_right hip, ite_eq_right hiq, zero_add, zero_add]
    refine card _ c2 _ fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have e : xij (C i) (C j) a (C i) = 2 * a := by
      unfold xij
      rw [sub_self, norm_zero, hC i j hji.symm]; ring
    rw [S2 i hip hiq, e, div_self (by positivity), Real.log_one, neg_zero]
    exact l3
  have one : ∀ i, logO c C a 0 i .plain (x i)
      ≤ -‖x i - C i‖ + (if i = p then lp else 0) + (if i = q then lq else 0)
        + (2 * Real.log (3 / d) + 2 * |A|) := by
    intro i
    have h1 := hA 0 i (x i)
    have z : max (‖x i - C i‖ - a) 0 = 0 := max_eq_right (by linarith [hr i])
    have h2 : A * ‖x i - C i‖ / a ≤ |A| := by
      rw [div_le_iff₀ ha]
      exact mul_le_mul (le_abs_self A) (hr i) (norm_nonneg _) (abs_nonneg A)
    rw [z, zero_div, add_zero, Real.log_one, mul_zero, add_zero, Nat.cast_zero, zero_mul,
      add_zero] at h1
    linarith [key i, le_abs_self A]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ p (fun _ => lp),
    Finset.sum_ite_eq' Finset.univ q (fun _ => lq), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ite_eq_left (Finset.mem_univ p), ite_eq_left (Finset.mem_univ q)] at hs
  have nw0 : nw (id : Fin n → Fin n) = 0 := by simp [nw]
  have Y : Ychan c C a (fun _ => .plain) id x
      = Real.exp (∑ i, logO c C a 0 i .plain (x i)) := by
    unfold Ychan
    rw [nw0, Real.exp_sum]
    simp
  have ep : Real.exp lp = (1 + 2 * a) / (1 + ξp) :=
    Real.exp_log (div_pos (by linarith) (by linarith))
  have eq' : Real.exp lq = (1 + 2 * a) / (1 + ξq) :=
    Real.exp_log (div_pos (by linarith) (by linarith))
  rw [Y, ← ep, ← eq', ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  have h3 : (n : ℝ) * (2 * Real.log (3 / d) + 2 * |A|)
      ≤ 3 * (2 * Real.log (3 / d) + 2 * |A|) :=
    mul_le_mul_of_nonneg_right hn' (by positivity)
  linarith

end Unif
end Results.Exchange
