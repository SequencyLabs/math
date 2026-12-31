import Results.Exchange.Channels.Gain
import Results.Exchange.Channels.Sum

/-! Lemma 14 and Proposition 10 at one large `a`, part of package B14. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Chan

variable {n : ℕ}

/-- A channel is positive. -/
theorem Ychan_pos {c : Ch} {a : ℝ} (h8 : 0 < c.C8) (ha : 0 < a) (hl : 0 < Real.log a)
    (C : Fin n → E3) (v : Fin n → Ver n) (α : Fin n → Fin n) (x : Pos n) :
    0 < Ychan c C a v α x := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  unfold Ychan
  exact mul_pos (mul_pos (pow_pos (mul_pos (mul_pos (mul_pos h8 ha) hm) hl) _) (pow_pos ha _))
    (Finset.prod_pos fun i _ => Real.exp_pos _)

/-- The moves of the covering lemma exist and lead to a good channel. -/
theorem exists_move {a : ℝ} (ha : 0 < a) (hm : 4 * mm a < a) {C : Fin n → E3} (hC : Equi a C)
    (x : Pos n) (α : Fin n → Fin n) : ∃ β, IsMove C a x α β ∧ GoodAt C a x β := by
  classical
  have two : ∀ (y : E3) (j l : Fin n) (s t : ℝ), ‖y - C j‖ ≤ s → ‖y - C l‖ ≤ t → s + t < a →
      j = l := by
    intro y j l s t h1 h2 h3
    by_contra h
    have u := norm_sub_le_norm_sub_add_norm_sub (C j) y (C l)
    rw [norm_sub_rev (C j) y, hC j l h] at u
    linarith
  have wrongfar : ∀ (y : E3) (l : Fin n) (t : ℝ), ‖y - C l‖ ≤ t → t ≤ 3 * a / 4 →
      ∀ l', l' ≠ l → a / 4 ≤ ‖y - C l'‖ := by
    intro y l t h1 h2 l' h
    have u := norm_sub_le_norm_sub_add_norm_sub (C l') y (C l)
    rw [norm_sub_rev (C l') y, hC l' l h] at u
    linarith
  have one : ∀ i, ∃ b : Fin n,
      ((α i = i → goodO C a i (x i) → b = i) ∧
      (α i = i → ∀ j, j ≠ i → ‖x i - C j‖ ≤ mm a → xij (C i) (C j) a (x i) ≤ 1000 → b = j) ∧
      (α i ≠ i → (∀ l, l ≠ α i → a / 4 ≤ ‖x i - C l‖) → b = α i) ∧
      (α i ≠ i → ∀ l, l ≠ α i → ‖x i - C l‖ < a / 4 → b = l)) ∧
      (b = i → goodO C a i (x i)) ∧ (b ≠ i → ∀ l, l ≠ b → a / 4 ≤ ‖x i - C l‖) := by
    intro i
    by_cases own : α i = i
    · by_cases g : goodO C a i (x i)
      · refine ⟨i, ⟨fun _ _ => rfl, fun _ j hji hR hx => ?_, fun q => absurd own q,
          fun q => absurd own q⟩, fun _ => g, fun q => absurd rfl q⟩
        exact absurd (g j hji hR) (not_lt.2 hx)
      · have g' := g
        unfold goodO at g'
        push Not at g'
        obtain ⟨j, hji, hR, hx⟩ := g'
        refine ⟨j, ⟨fun _ q => absurd q g, fun _ j' _ hR' _ => ?_, fun q => absurd own q,
          fun q => absurd own q⟩, fun q => absurd q hji, fun _ => ?_⟩
        · exact two (x i) j j' _ _ hR hR' (by linarith)
        · exact wrongfar (x i) j _ hR (by linarith)
    · by_cases near : ∃ l, l ≠ α i ∧ ‖x i - C l‖ < a / 4
      · obtain ⟨l, hl, hR⟩ := near
        refine ⟨l, ⟨fun q => absurd q own, fun q => absurd q own, fun _ q => ?_,
          fun _ l' _ hR' => ?_⟩, fun q => ?_, fun _ => ?_⟩
        · exact absurd (q l hl) (not_le.2 hR)
        · exact two (x i) l l' _ _ hR.le hR'.le (by linarith)
        · intro j hj hRj
          have := wrongfar (x i) l _ hR.le (by linarith) j (fun e => hj (e.trans q))
          linarith
        · exact wrongfar (x i) l _ hR.le (by linarith)
      · push Not at near
        refine ⟨α i, ⟨fun q => absurd q own, fun q => absurd q own, fun _ _ => rfl,
          fun _ l hl hR => absurd (near l hl) (not_le.2 hR)⟩, fun q => absurd q own,
          fun _ => near⟩
  choose β hβ using one
  exact ⟨β, fun i => (hβ i).1, fun i => (hβ i).2⟩

/-- What the covering lemma says at one large `a`. -/
def Cover (c : Ch) (b a : ℝ) (C : Fin n → E3) (v : Fin n → Ver n) : Prop :=
  ∀ (x : Pos n) (α β : Fin n → Fin n), IsMove C a x α β → α ≠ β →
    ((∃ i, α i ≠ i ∧ β i ≠ α i) →
      Real.exp (a / 4) * Ychan c C a v α x ≤ Ychan c C a v β x) ∧
    ((∀ i, α i ≠ i → β i = α i) →
      c.C8 * b * Real.log a * (∏ i, Pch n a (tau (R0 a) ‖x i - C (β i)‖))
        * Ychan c C a v α x ≤ Ychan c C a v β x)

/-- Lemma 14: a bad channel is small against a good one. -/
theorem lemma14 {c : Ch} {Cb K b a : ℝ} {C : Fin n → E3} (hn : n = 2 ∨ n = 3)
    (L : Local c Cb a C) (h : Big K a) (hl : Large (c.C8 * b / 12) a) (h1c : 200 ≤ c.C1)
    (h3c : 0 ≤ c.C3) (h8 : 0 < c.C8) (hb : 0 < b) (hC : Equi a C) {v : Fin n → Ver n}
    (x : Pos n) (cov : Cover c b a C v) (α : Fin n → Fin n) (hbad : ¬ GoodAt C a x α) :
    ∃ β, GoodAt C a x β ∧
      c.C8 * b / 12 * Ychan c C a v α x ≤ gain c C a v x β * Ychan c C a v β x := by
  classical
  have a1 := hl.a_ge
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log a := by linarith [hl.log_ge]
  have hm0 : 0 < mm a := by linarith [h.log_m]
  have hR3 : R0 a = 3 * Real.log a := rfl
  have hR0 : 0 < R0 a := by linarith
  have hn3 : n ≤ 3 := by omega
  have hn1 : 1 ≤ n := by omega
  have nR : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have nR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨β, hm, hgood⟩ := exists_move ha0
    (show 4 * mm a < a by linarith [h.m_le]) hC x α
  have hne : α ≠ β := fun e => hbad (e ▸ hgood)
  refine ⟨β, hgood, ?_⟩
  have Yα := Ychan_pos h8 ha0 hlog C v α x
  have Yβ := Ychan_pos h8 ha0 hlog C v β x
  have A0p := A0_pos ha0
  have CB : 0 < c.C8 * b := mul_pos h8 hb
  have M0 : 0 ≤ c.C8 * b / 12 := by linarith
  have P1 : ∀ i, 1 ≤ Pch n a (tau (R0 a) ‖x i - C (β i)‖) := fun i =>
    one_le_Pch (tau_nonneg _ (norm_nonneg _))
  have k0 : ∀ i, 0 ≤ kslope c C a v x β i := fun i =>
    le_trans (div_nonneg (by linarith) ha0.le) (kslope_bounds L v x β i).1
  obtain ⟨c1, c2⟩ := cov x α β hm hne
  by_cases wr : ∃ i, α i ≠ i ∧ β i ≠ α i
  · have u := c1 wr
    have g : A0 a / 2 ≤ gain c C a v x β := by
      unfold gain
      split_ifs with far hid
      · obtain ⟨i, hi⟩ := far
        have s : c.C1 / a ≤ ∑ j ∈ Finset.univ.filter (fun j => R0 a ≤ ‖x j - C (β j)‖),
            kslope c C a v x β j :=
          (kslope_bounds L v x β i).1.trans (Finset.single_le_sum (fun j _ => k0 j)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
        have s' : 200 / a ≤ c.C1 / a := div_le_div_of_nonneg_right h1c ha0.le
        have e1 : 200 / a = 1600 * (1 / (8 * a)) := by field_simp; ring
        have q : 0 ≤ 1 / (8 * a) := by positivity
        linarith [hl.A0_le]
      · have q : 1 / (8 * a) ≤ 1 / (4 * R0 a) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have := h.R0_bounds (K := K)
          have := h.log_a
          have := Real.log_le_sub_one_of_pos (show 0 < a / 100 by positivity)
          rw [Real.log_div ha0.ne' (by norm_num)] at this
          have l100 : Real.log 100 ≤ 7 := by
            have h27 := Real.log_le_log (show (0 : ℝ) < 100 by norm_num)
              (show (100 : ℝ) ≤ 2 ^ 7 by norm_num)
            rw [Real.log_pow] at h27
            have := Real.log_two_lt_d9
            push_cast at h27
            linarith
          linarith
        have q0 : 0 ≤ 1 / (8 * a) := by positivity
        linarith [hl.A0_le]
      · exact le_rfl
    calc c.C8 * b / 12 * Ychan c C a v α x
        ≤ Real.exp (a / 4) * (A0 a / 2) * Ychan c C a v α x :=
          mul_le_mul_of_nonneg_right hl.exp Yα.le
      _ = A0 a / 2 * (Real.exp (a / 4) * Ychan c C a v α x) := by ring
      _ ≤ gain c C a v x β * Ychan c C a v β x :=
          mul_le_mul g u (mul_nonneg (Real.exp_pos _).le Yα.le) (le_trans (by linarith) g)
  · push Not at wr
    have u := c2 wr
    have hid : β ≠ id := by
      intro e
      apply hne
      funext i
      by_cases q : α i = i
      · rw [q, e]; rfl
      · exact (wr i q).symm
    have nwβ : (1 : ℝ) ≤ nw β := by
      have : 0 < nw β := by
        obtain ⟨i, hi⟩ : ∃ i, β i ≠ i := by
          by_contra q
          push Not at q
          exact hid (funext q)
        exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      exact_mod_cast this
    set P := ∏ i, Pch n a (tau (R0 a) ‖x i - C (β i)‖) with hP
    have prod1 : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, Pch n a (tau (R0 a) ‖x i - C (β i)‖) :=
      fun s => Finset.one_le_prod₀ fun j _ => P1 j
    have Pge : ∀ i, Pch n a (tau (R0 a) ‖x i - C (β i)‖) ≤ P := by
      intro i
      rw [hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine le_mul_of_one_le_right (le_trans zero_le_one (P1 i)) ?_
      exact prod1 _
    have P0 : 1 ≤ P := prod1 _
    -- it is enough to bound `gain * log a * P` below
    have finish : ∀ G : ℝ, 0 ≤ G → 1 / 12 ≤ G * Real.log a * P →
        c.C8 * b / 12 * Ychan c C a v α x ≤ G * Ychan c C a v β x := by
      intro G G0 hG
      have w := mul_le_mul_of_nonneg_left u G0
      have w2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG CB.le) Yα.le
      refine le_trans (le_of_eq ?_) (w2.trans (le_trans (le_of_eq ?_) w))
      · ring
      · ring
    by_cases far : ∃ i, R0 a ≤ ‖x i - C (β i)‖
    swap
    · have e : gain c C a v x β = 1 / (4 * R0 a) := by
        unfold gain
        rw [ite_eq_right far, ite_eq_left hid]
      rw [e]
      refine finish _ (by positivity) ?_
      have e2 : 1 / (4 * R0 a) * Real.log a = 1 / 12 := by
        rw [hR3]; field_simp; ring
      rw [e2]
      exact le_mul_of_one_le_right (by norm_num) P0
    · obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i - C (β i)‖)
        (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
      have hi : R0 a ≤ ‖x i - C (β i)‖ := by
        obtain ⟨j, hj⟩ := far
        exact hj.trans (hmax j (Finset.mem_univ j))
      have e : gain c C a v x β
          = 1 / 4 * ∑ j ∈ Finset.univ.filter (fun j => R0 a ≤ ‖x j - C (β j)‖),
            kslope c C a v x β j := by
        unfold gain
        rw [ite_eq_left far]
      have ge : kslope c C a v x β i / 4 ≤ gain c C a v x β := by
        have : kslope c C a v x β i
            ≤ ∑ j ∈ Finset.univ.filter (fun j => R0 a ≤ ‖x j - C (β j)‖),
              kslope c C a v x β j :=
          Finset.single_le_sum (fun j _ => k0 j)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        rw [e]; linarith
      set t := tau (R0 a) ‖x i - C (β i)‖ with ht
      have t0 : 0 ≤ t := tau_nonneg _ (norm_nonneg _)
      have G0 : 0 ≤ gain c C a v x β := le_trans (div_nonneg (k0 i) (by norm_num)) ge
      refine finish _ G0 ?_
      have Pt : Pch n a t ≤ P := Pge i
      have T : Pch n a t = 1 + t / (1 + t / a ^ 2) / (20000 * n) := rfl
      have den : 0 < 1 + t / a ^ 2 := by positivity
      have R1 : (0 : ℝ) < 20000 * n := by positivity
      rcases le_or_gt t (a ^ 2) with small | large
      · have d := deriv_logP_ge hn1 ha0 t0 small
        have dpos : 0 ≤ deriv (fun t => Real.log (Pch n a t)) t :=
          le_trans (by positivity) d
        have κ : 1 / (4 * (20000 * n + t)) ≤ kslope c C a v x β i := by
          refine d.trans (le_trans (le_mul_of_one_le_left dpos nwβ) ?_)
          unfold kslope
          rw [← ht]
          split_ifs
          · exact (slO_parts ha0 (by linarith) h3c hm0.le hR0 (nw β) (v i) t0 dpos).2
          · exact slW_parts ha0 (by linarith) (nw β) (v i)
        have Pl : (20000 * n + t) / (2 * (20000 * n)) ≤ Pch n a t := by
          have h2 : t / 2 ≤ t / (1 + t / a ^ 2) := by
            refine div_le_div_of_nonneg_left t0 den ?_
            have : t / a ^ 2 ≤ 1 := (div_le_one (by positivity)).2 small
            linarith
          have h3 := div_le_div_of_nonneg_right h2 R1.le
          have e1 : (20000 * n + t) / (2 * (20000 * n)) = 1 / 2 + t / 2 / (20000 * n) := by
            field_simp
          rw [T, e1]
          linarith
        have G1 : 1 / (16 * (20000 * n + t)) ≤ gain c C a v x β := by
          have e1 : 1 / (16 * (20000 * n + t)) = 1 / (4 * (20000 * n + t)) / 4 := by
            rw [div_div]; ring
          rw [e1]
          linarith
        have GP : 1 / (32 * (20000 * n)) ≤ gain c C a v x β * P := by
          have w := mul_le_mul G1 (Pl.trans Pt) (by positivity) G0
          refine le_trans (le_of_eq ?_) w
          have : (20000 : ℝ) * n + t ≠ 0 := by positivity
          field_simp
          ring
        have lg : 32 * (20000 * n) ≤ Real.log a := by
          linarith [hl.log_ge]
        have w := mul_le_mul lg GP (by positivity) hlog.le
        have e1 : 32 * (20000 * (n : ℝ)) * (1 / (32 * (20000 * n))) = 1 := by
          field_simp
        rw [e1] at w
        have e2 : gain c C a v x β * Real.log a * P
            = Real.log a * (gain c C a v x β * P) := by ring
        linarith
      · have κ : 1 / a ≤ kslope c C a v x β i := by
          refine le_trans (div_le_div_of_nonneg_right ?_ ha0.le) (kslope_bounds L v x β i).1
          linarith
        have Pl : a ^ 2 / (2 * (20000 * n)) ≤ Pch n a t := by
          have h2 : a ^ 2 / 2 ≤ t / (1 + t / a ^ 2) := by
            rw [le_div_iff₀ den]
            have e1 : a ^ 2 / 2 * (1 + t / a ^ 2) = a ^ 2 / 2 + t / 2 := by field_simp
            rw [e1]
            linarith
          have h3 := div_le_div_of_nonneg_right h2 R1.le
          have e1 : a ^ 2 / (2 * (20000 * n)) = a ^ 2 / 2 / (20000 * n) := by rw [div_div]
          rw [T, e1]
          linarith
        have G1 : 1 / (4 * a) ≤ gain c C a v x β := by
          have e1 : 1 / (4 * a) = 1 / a / 4 := by rw [div_div, mul_comm]
          rw [e1]
          linarith
        have GP : 1 ≤ gain c C a v x β * P := by
          have w := mul_le_mul G1 (Pl.trans Pt) (by positivity) G0
          refine le_trans ?_ w
          have e1 : 1 / (4 * a) * (a ^ 2 / (2 * (20000 * n))) = a / (160000 * n) := by
            field_simp
            ring
          rw [e1, one_le_div (by positivity)]
          linarith
        have w := mul_le_mul (show (1 : ℝ) ≤ Real.log a by linarith [hl.log_ge]) GP
          zero_le_one hlog.le
        have e2 : gain c C a v x β * Real.log a * P
            = Real.log a * (gain c C a v x β * P) := by ring
        linarith

/-- Proposition 10 at one large `a`. -/
theorem prop10_at {c : Ch} {Cb K b a δ : ℝ} {C : Fin n → E3} (hn : n = 2 ∨ n = 3)
    (L : Local c Cb a C) (h : Big K a) (hK : 0 ≤ K) (hl : Large (c.C8 * b / 12) a)
    (h1c : 200 ≤ c.C1) (h3c : 0 ≤ c.C3) (h8 : 0 < c.C8) (hb : 0 < b)
    (hM1 : 4 * 27 * (3 * max Cb 1 + 1) ≤ c.C8 * b / 12) (hM2 : 2 * 27 ≤ c.C8 * b / 12)
    (hC : Equi a C) (hδ : |δ| ≤ A0 a / 1000) {v : Fin n → Ver n} (hv : Vok v)
    (cov : Cover c b a C v) (x : Pos n) (hs : x ∉ sing C) (hks : x ∉ Ks C a) :
    A0 a / 4 * Yfun c C a v x
      ≤ Hcl (pot1 C a) (Yfun c C a v) x - (δ - n / 2) * Yfun c C a v x ∧
    ((∀ i, goodO C a i (x i)) →
      (∃ i j, j ≠ i ∧ a - mm a ≤ ‖x i - C i‖ ∧ ‖x i - C j‖ ≤ mm a) →
      3 * c.C3 / (80 * mm a) * Ychan c C a v id x
        ≤ Hcl (pot1 C a) (Yfun c C a v) x - (δ - n / 2) * Yfun c C a v x) := by
  classical
  have a1 := hl.a_ge
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log a := by linarith [hl.log_ge]
  have hm0 : 0 < mm a := by linarith [h.log_m]
  have hn3 : n ≤ 3 := by omega
  have hx : ∀ i l, x i ≠ C l := fun i l e => hs (Or.inl ⟨i, l, e⟩)
  have hxx : ∀ i j, i ≠ j → x i ≠ x j := fun i j hij e => hs (Or.inr ⟨i, j, hij, e⟩)
  have hCi : Function.Injective C := by
    intro i j e
    by_contra hij
    have := hC i j hij
    rw [e, sub_self, norm_zero] at this
    linarith
  set Kα : (Fin n → Fin n) → ℝ := fun α =>
    (c.C8 * a * mm a * Real.log a) ^ nw α * a ^ (nw α * (nw α - 1) / 2) with hKα
  have eY : Yfun c C a v = fun y => ∑ α, Kα α * ∏ i, Real.exp (gex c C a v α i (y i)) := rfl
  have eB : ∀ α, Ychan c C a v α x = Kα α * ∏ i, Real.exp (gex c C a v α i (x i)) :=
    fun α => rfl
  have eH : Hcl (pot1 C a) (Yfun c C a v) x - (δ - n / 2) * Yfun c C a v x
      = ∑ α, Ychan c C a v α x * ratio c C a δ v x α := by
    have sm : ∀ (α : Fin n → Fin n) (i : Fin n),
        ContDiffAt ℝ 2 (gex c C a v α i) (x i) := by
      intro α i
      by_cases q : α i = i
      · have e : gex c C a v α i = logO c C a (nw α) i (v i) := by
          funext y; unfold gex; rw [ite_eq_left q]
        rw [e]
        exact (L.smooth (nw α) i (v i) (x i) (hx i)).1
      · have e : gex c C a v α i = logQ c C a (nw α) (α i) (v i) := by
          funext y; unfold gex; rw [ite_eq_right q]
        rw [e]
        exact (L.smooth (nw α) (α i) (v i) (x i) (hx i)).2
    rw [eY]
    exact hcl_sum hCi a δ (x := x) Kα (gex c C a v) sm
  have card : (Fintype.card (Fin n → Fin n) : ℝ) ≤ 27 := by
    have : Fintype.card (Fin n → Fin n) ≤ 27 := by
      rcases hn with rfl | rfl <;> simp
    exact_mod_cast this
  have M1 : (1 : ℝ) ≤ max Cb 1 := le_max_right _ _
  have S := sum_channels (ι := Fin n → Fin n) (GoodAt C a x)
    (fun α => Ychan c C a v α x) (ratio c C a δ v x) (gain c C a v x)
    (M := c.C8 * b / 12) (Cm := 3 * max Cb 1 + 1) (A := A0 a) (N := 27) card
    (fun α => Ychan_pos h8 ha0 hlog C v α x) (by linarith) (by linarith) hM1 hM2
    (fun α => ratio_ge hn L h hl (by linarith) hC hδ hv hx α)
    (fun α hg => gain_bounds hn L h hK hl h1c hC hδ hv hx hxx hks α hg)
    (A0_pos ha0).le
    (fun α hbad => lemma14 hn L h hl h1c h3c h8 hb hC x cov α hbad)
  rw [eH]
  refine ⟨S.1, fun good far => ?_⟩
  have gid : GoodAt C a x id := fun i => ⟨fun _ => good i, fun q => absurd rfl q⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Ychan_pos h8 ha0 hlog C v id x).le)
    (S.2 id gid)
  obtain ⟨i, j, hji, hr1, hr2⟩ := far
  have hR3 : R0 a = 3 * Real.log a := rfl
  have hr3 : ‖x i - C i‖ ≤ a + mm a := by
    have := norm_sub_le_norm_sub_add_norm_sub (x i) (C j) (C i)
    have := hC j i hji
    linarith
  have m4 := h.m_le
  have m5 := h.log_m
  have l6 := h.log_ge
  have hRi : R0 a ≤ ‖x i - C i‖ := by linarith
  obtain ⟨t0, t1, t2⟩ := h.tau0 hK (norm_nonneg (x i - C i)) (by linarith)
  set t := tau (R0 a) ‖x i - C i‖ with ht
  have κ : c.C3 / (5 * mm a) ≤ kslope c C a v x id i := by
    have dpos : 0 ≤ deriv (fun t => Real.log (Pch n a t)) t := by
      have sq : t ≤ a ^ 2 := by nlinarith
      exact le_trans (by positivity) (deriv_logP_ge (by omega) ha0 t0 sq)
    have e : kslope c C a v x id i = slO c a (nw (id : Fin n → Fin n)) (v i) t := by
      unfold kslope
      rw [ite_eq_left (show id i = i from rfl)]
      rfl
    rw [e]
    refine le_trans ?_ (slO_parts ha0 (by linarith) h3c hm0.le (by linarith) _ (v i) t0 dpos).1
    have s1 : sig ((t + R0 a - a + 3 * mm a) / mm a) = 1 := by
      have : 1 ≤ (t + R0 a - a + 3 * mm a) / mm a := by
        rw [one_le_div hm0]; linarith
      unfold sig
      rw [ite_eq_right (by linarith), ite_eq_left this]
    have q1 : max (t + R0 a - a) 0 ≤ 2 * mm a := max_le (by linarith) (by linarith)
    have q2 : √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) ≤ 5 * mm a := by
      rw [Real.sqrt_le_iff]
      have := le_max_right (t + R0 a - a) 0
      exact ⟨by linarith, by nlinarith⟩
    have q3 : 0 < √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hm0 2) (sq_nonneg _))
    have u1 : 0 ≤ c.C1 / a := div_nonneg (by linarith) ha0.le
    have u2 : 0 ≤ c.C3 / (mm a ^ 2 + (a - (t + R0 a)) ^ 2) := div_nonneg h3c (by positivity)
    have u3 := div_le_div_of_nonneg_left h3c q3 q2
    unfold ke1
    rw [s1, mul_one]
    linarith
  have g : c.C3 / (20 * mm a) ≤ gain c C a v x id := by
    have far' : ∃ l, R0 a ≤ ‖x l - C (id l)‖ := ⟨i, hRi⟩
    have k0 : ∀ l, 0 ≤ kslope c C a v x id l := fun l =>
      le_trans (div_nonneg (by linarith) ha0.le) (kslope_bounds L v x id l).1
    have s : kslope c C a v x id i
        ≤ ∑ l ∈ Finset.univ.filter (fun l => R0 a ≤ ‖x l - C (id l)‖), kslope c C a v x id l :=
      Finset.single_le_sum (fun l _ => k0 l) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hRi⟩)
    have e : c.C3 / (20 * mm a) = 1 / 4 * (c.C3 / (5 * mm a)) := by
      field_simp
      ring
    unfold gain
    rw [ite_eq_left far', e]
    exact mul_le_mul_of_nonneg_left (κ.trans s) (by norm_num)
  have e : 3 * c.C3 / (80 * mm a) = 3 / 4 * (c.C3 / (20 * mm a)) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left g (by norm_num)

end Chan
end Results.Exchange
