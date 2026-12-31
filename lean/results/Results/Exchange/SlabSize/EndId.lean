import Results.Exchange.SlabSize.EndPoint

/-! Section 9.2, item 2: the identity channel (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The kernel of the identity channel. -/
def kI (a : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  if |v.2.2.1 - v.1| ≤ 2 then
    ENNReal.ofReal (((1 + Hl a v.1) ^ 2)⁻¹
      * (Tr (1 / 4) (Hl a v.1) v.2.1 * Real.exp (-(Dl a v.1 / 2)))
      * (Tr (1 / 4) (Hl a v.2.2.1) v.2.2.2 * Real.exp (-(Dl a v.2.2.1 / 2))))
  else 0

attribute [local irreducible] Hl Tr Dl

/-- The kernel of the identity channel is measurable. -/
theorem measurable_kI (a : ℝ) : Measurable (kI a) := by
  have h : Measurable (Hl a) := by
    refine Continuous.measurable ?_
    unfold Hl; fun_prop
  have d : Measurable (Dl a) := by
    refine Continuous.measurable ?_
    unfold Dl; fun_prop
  have hT := (continuous_Tr (1 / 4)).measurable
  have p1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => v.1) := measurable_fst
  have r1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => v.2.1) := by fun_prop
  have p2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1) := by fun_prop
  have r2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.2) := by fun_prop
  have h1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Hl a v.1) := h.comp p1
  have h2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Hl a v.2.2.1) := h.comp p2
  have T1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Tr (1 / 4) (Hl a v.1) v.2.1) :=
    hT.comp (h1.prodMk r1)
  have T2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Tr (1 / 4) (Hl a v.2.2.1) v.2.2.2) :=
    hT.comp (h2.prodMk r2)
  have E1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Real.exp (-(Dl a v.1 / 2))) :=
    ((d.comp p1).div_const 2).neg.exp
  have E2' : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Real.exp (-(Dl a v.2.2.1 / 2))) :=
    ((d.comp p2).div_const 2).neg.exp
  have S : MeasurableSet {v : ℝ × ℝ × ℝ × ℝ | |v.2.2.1 - v.1| ≤ 2} :=
    measurableSet_le (by fun_prop : Measurable fun v : ℝ × ℝ × ℝ × ℝ => |v.2.2.1 - v.1|)
      measurable_const
  refine Measurable.ite S ?_ measurable_const
  exact (((((measurable_const.add h1).pow_const 2).inv.mul (T1.mul E1)).mul
    (T2.mul E2'))).ennreal_ofReal

/-- The kernel of the identity channel as a function of the positions. -/
def GI (C : Fin n → E3) (a : ℝ) (p q : Fin n) : E3 → E3 → ℝ≥0∞ := fun y y' =>
  kI a (lon C a p q y, rad C a p q y, lon C a p q y', rad C a p q y')

/-- The same as a function of the positions. -/
theorem measurable_GI (C : Fin n → E3) (a : ℝ) (p q : Fin n) :
    Measurable (Function.uncurry (GI C a p q)) :=
  measurable_ker2 (kI a) (measurable_kI a) C a p q

/-- The integral of the kernel of the identity channel. -/
theorem id_int {A : ℝ} (hA : TrOK A (1 / 4)) {a : ℝ} (ha : 4 ≤ a) {C : Fin n → E3}
    {p q : Fin n} (F : Frame C a p q) (hpq : p ≠ q) (g : Fin n → E3 → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Pos n, GI C a p q (x p) (x q) * ∏ i ∈ others p q, g i (x i)
      ≤ ENNReal.ofReal (24 * A ^ 2 * a) * ∏ i ∈ others p q, ∫⁻ y, g i y := by
  obtain ⟨A0', hT⟩ := hA
  have a0 : 0 ≤ a := by linarith
  set Q : ℝ → E2 → ℝ≥0∞ := fun l ρ => ENNReal.ofReal
    (3 * A * (1 + Hl a l)⁻¹ * Real.exp (-(Dl a l / 2)) * Tr (1 / 4) (Hl a l) ‖ρ‖) with hQ
  have Gf : ∀ z z' : Cyl, GI C a p q (F.φ z) (F.φ z')
      = kI a (z.1, ‖z.2‖, z'.1, ‖z'.2‖) := fun z z' => by
    unfold GI; rw [F.lon_eq, F.lon_eq, F.rad_eq, F.rad_eq]
  refine (kernel_le F hpq (measurable_GI C a p q) Q ?_ ?_ g hg).trans
    (mul_le_mul_left ?_ _)
  · intro z z' h
    rw [Gf]
    unfold kI
    exact ite_eq_right (not_le.2 h)
  · intro z l' hl
    obtain ⟨l, ρ⟩ := z
    simp only [Gf]
    simp only at hl
    set H := Hl a l with hH
    set H' := Hl a l' with hH'
    have H0 : 0 ≤ H := Hl_nonneg a l
    have H'0 : 0 ≤ H' := Hl_nonneg a l'
    have H'H : H' ≤ H + 2 := Hl_window hl
    set c := ((1 + H) ^ 2)⁻¹ * (Tr (1 / 4) H ‖ρ‖ * Real.exp (-(Dl a l / 2))) with hc
    have c0 : 0 ≤ c := mul_nonneg (inv_nonneg.2 (sq_nonneg _))
      (mul_nonneg (Tr_pos _ _ _).le (Real.exp_pos _).le)
    have e : ∀ ρ' : E2, kI a (l, ‖ρ‖, l', ‖ρ'‖)
        ≤ ENNReal.ofReal c * ENNReal.ofReal (Tr (1 / 4) H' ‖ρ'‖) := by
      intro ρ'
      have k : kI a (l, ‖ρ‖, l', ‖ρ'‖) = ENNReal.ofReal (c
          * (Tr (1 / 4) H' ‖ρ'‖ * Real.exp (-(Dl a l' / 2)))) := ite_eq_left hl
      rw [k, ← ENNReal.ofReal_mul c0]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c0)
      refine mul_le_of_le_one_right (Tr_pos _ _ _).le (Real.exp_le_one_iff.2 ?_)
      have := Dl_nonneg a l'
      linarith
    refine (lintegral_mono e).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hT H' H'0).1 _).trans ?_
    rw [← ENNReal.ofReal_mul c0]
    refine ENNReal.ofReal_le_ofReal ?_
    have b : A * (1 + H') ≤ A * (3 * (1 + H)) := mul_le_mul_of_nonneg_left (by linarith) A0'.le
    refine (mul_le_mul_of_nonneg_left b c0).trans (le_of_eq ?_)
    rw [hc]
    have : (1 + H) ≠ 0 := by linarith
    simp only [← hH]
    field_simp
  · have b : ∀ l, ∫⁻ ρ : E2, 4 * Q l ρ
        ≤ ENNReal.ofReal (12 * A ^ 2) * ENNReal.ofReal (Real.exp (-(Dl a l / 2))) := by
      intro l
      set H := Hl a l with hH
      have H0 : 0 ≤ H := Hl_nonneg a l
      set c := 12 * A * (1 + H)⁻¹ * Real.exp (-(Dl a l / 2)) with hc
      have c0 : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) A0'.le)
        (inv_nonneg.2 (by linarith))) (Real.exp_pos _).le
      have e : ∀ ρ : E2, 4 * Q l ρ
          = ENNReal.ofReal c * ENNReal.ofReal (Tr (1 / 4) H ‖ρ‖) := by
        intro ρ
        simp only [hQ, ← hH]
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul c0, hc]
        congr 1
        ring
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hT H H0).1 _).trans ?_
      rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hc]
      have : (1 + H) ≠ 0 := by linarith
      field_simp
    refine (lintegral_mono b).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_expD a0) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (show a + 4 ≤ 2 * a by linarith)
      (show 0 ≤ 12 * A ^ 2 by positivity)
    linarith

/-- The identity channel: the sharp bound near the segment, negligible elsewhere. -/
theorem id_point (hn : n = 2 ∨ n = 3) {c : Ch} (h8 : 1 ≤ c.C8) {A A' As : ℝ} (hT : TauOK A)
    (hF : FacOK n c A') (hS : SharpOK n c As) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a in atTop,
    ∀ C : Fin n → E3, Equi a C → ∀ (p q : Fin n), p ≠ q → ∀ x : Pos n, |slab C a p q x| ≤ 2 →
      ENNReal.ofReal (Ychan c C a (fun _ => .plain) id x ^ 2 * omg C p q x)
        ≤ ENNReal.ofReal (K * a ^ 2 * mm a ^ 4 * Real.exp (-2 * a))
            * (GI C a p q (x p) (x q) * ∏ i ∈ others p q, gw C i (x i))
          + ENNReal.ofReal (Real.exp (-2 * a - 9 * Real.log a) * dec C a id x) := by
  have As0 := hS.1
  set CA := 2 * As * Real.log (8 * As + 8) with hCA
  have CA0 : 0 ≤ CA := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set E := 12 + 5 * As + CA with hE
  refine ⟨Real.exp (4 * E + 4 + 4 * As + 12) * 54 ^ 2 * 9 ^ 4, by positivity, ?_⟩
  filter_upwards [hS.2, neg_point hn h8 hT hF, eventually_bigY A] with a hs hng B
    C hC p q hpq x hsl
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have m8 := B.m8
  have m4 := B.m4
  have m0 : 0 < mm a := by linarith
  by_cases good : (‖x p - C p‖ + ‖x p - C q‖ - a ≤ a / 2)
      ∧ (‖x q - C q‖ + ‖x q - C p‖ - a ≤ a / 2) ∧ ∀ o ∈ others p q, ‖x o - C o‖ ≤ a / 4
  swap
  · refine le_add_left (ENNReal.ofReal_le_ofReal (hng C hC p q hpq _ _ x ?_))
    have a0' := a0.le
    have pp : Pair p q p q := Or.inl ⟨rfl, rfl⟩
    have qq : Pair p q q p := Or.inr ⟨rfl, rfl⟩
    have mp := tb_moving (α := id) a0' hC hpq pp (x p)
    have mq := tb_moving (α := id) a0' hC hpq qq (x q)
    simp only [id_eq] at mp mq
    have np : 0 ≤ ‖x p - C p‖ := norm_nonneg _
    have nq : 0 ≤ ‖x q - C q‖ := norm_nonneg _
    have rest : ∀ i ∈ others p q, tb C a p q id i (x i) ≤ -‖x i - C (id i)‖ / 20 := by
      intro i hi
      rw [tb_other hi _ (id_eq i), id_eq]
      have := norm_nonneg (x i - C i)
      linarith
    have far : ∀ i s, Pair p q i s → a / 2 < ‖x i - C i‖ + ‖x i - C s‖ - a →
        tb C a p q id i (x i) ≤ -(5 / 4) * a - ‖x i - C i‖ / 5 := by
      intro i s h hE'
      rw [tb_own hpq h (id_eq i)]
      have := (two_le_excess (y := x i) (hC i s (h.ne hpq))).1
      linarith
    rcases not_and_or.1 good with h | h
    · refine tb_sum hpq x ?_ rest
      have := far p q pp (lt_of_not_ge h)
      simp only [id_eq]
      linarith
    rcases not_and_or.1 h with h | h
    · refine tb_sum hpq x ?_ rest
      have := far q p qq (lt_of_not_ge h)
      simp only [id_eq]
      linarith
    · push Not at h
      obtain ⟨o, ho, hfar⟩ := h
      have key : ∑ i ∈ others p q, tb C a p q id i (x i)
          ≤ -(a / 4) - ∑ i ∈ others p q, ‖x i - C i‖ / 20 := by
        rw [← Finset.add_sum_erase _ _ ho,
          ← Finset.add_sum_erase _ (fun i => ‖x i - C i‖ / 20) ho,
          tb_other ho _ (id_eq o)]
        have h2 : ∑ i ∈ (others p q).erase o, tb C a p q id i (x i)
            ≤ ∑ i ∈ (others p q).erase o, -(‖x i - C i‖ / 20) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [tb_other (Finset.mem_of_mem_erase hi) _ (id_eq i)]
          have := norm_nonneg (x i - C i)
          linarith
        rw [Finset.sum_neg_distrib] at h2
        linarith
      rw [sum_pq hpq, sum_pq hpq (fun i => ‖x i - C (id i)‖ / 20)]
      simp only [id_eq]
      linarith
  obtain ⟨gp, gq, go⟩ := good
  refine le_add_right ?_
  set lp := lon C a p q (x p) with hlp
  set lq := lon C a p q (x q) with hlq
  set P := rad C a p q (x p) with hP
  set P' := rad C a p q (x q) with hP'
  have P0 : 0 ≤ P := norm_nonneg _
  have P'0 : 0 ≤ P' := norm_nonneg _
  have win : |lq - lp| ≤ 2 := by rw [← slab_eq]; exact hsl
  set H := Hl a lp with hH
  have H0 : 0 ≤ H := Hl_nonneg _ _
  set Ep := ‖x p - C p‖ + ‖x p - C q‖ - a with hEp
  set Eq' := ‖x q - C q‖ + ‖x q - C p‖ - a with hEq
  have Epx : Ep = excl a lp P := excess_eq a0 hC hpq (x p)
  have Eqx : Eq' = excl a lq P' := by
    rw [hEq, add_comm (‖x q - C q‖)]; exact excess_eq a0 hC hpq (x q)
  have pp : Pair p q p q := Or.inl ⟨rfl, rfl⟩
  have qq : Pair p q q p := Or.inr ⟨rfl, rfl⟩
  have Ep0 : 0 ≤ Ep := (two_le_excess (y := x p) (hC p q hpq)).2.1
  have Eq0 : 0 ≤ Eq' := (two_le_excess (y := x q) (hC q p hpq.symm)).2.1
  set ξp := xij (C p) (C q) a (x p) with hξp
  set ξq := xij (C q) (C p) a (x q) with hξq
  have ξp0 : 0 ≤ ξp := Chan.xij_nonneg (hC p q hpq)
  have ξq0 : 0 ≤ ξq := Chan.xij_nonneg (hC q p hpq.symm)
  have xp1 : 2 * (a - lp) - Ep ≤ ξp := by
    have h : a - lp ≤ ‖x p - C q‖ := by
      rw [norm_Q a0 hC hpq]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have e : ξp = 2 * ‖x p - C q‖ - Ep := by rw [hξp, hEp]; unfold xij; ring
    linarith
  have xq1 : 2 * lq - Eq' ≤ ξq := by
    have h : lq ≤ ‖x q - C p‖ := by
      rw [norm_P a0 hC hpq]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have e : ξq = 2 * ‖x q - C p‖ - Eq' := by rw [hξq, hEq]; unfold xij; ring
    linarith
  -- one moving electron
  have mov : ∀ i s : Fin n, Pair p q i s →
      ‖x i - C i‖ + ‖x i - C s‖ - a ≤ a / 2 →
      Real.exp (ev c C a p q (fun _ => .plain) id i (x i))
        ≤ Real.exp (2 * E) * ((1 + 2 * a) / (1 + xij (C i) (C s) a (x i))) ^ 2
          * (9 * mm a) ^ 2 * Real.exp (-a)
          * Real.exp (-(7 / 8) * (‖x i - C i‖ + ‖x i - C s‖ - a)) := by
    intro i s h hE2
    have ne := h.ne hpq
    obtain ⟨t1, t2, t3, t4⟩ := two_le_excess (y := x i) (hC i s ne)
    set r := ‖x i - C i‖ with hr
    set Ei := r + ‖x i - C s‖ - a with hEi
    have r0 : 0 ≤ r := norm_nonneg _
    have hsharp := hs C hC 0 i (x i)
    have r32 : r ≤ 2 * a := by linarith
    have Ar : As * r / a ≤ 2 * As := by
      rw [div_le_iff₀ a0]
      have := mul_le_mul_of_nonneg_left r32 As0
      linarith
    have lg := log_excess As0 (show 1 ≤ mm a by linarith) t1 t2
    have third : ∑ j ∈ (Finset.univ.erase i).erase s, Tj C a i j (x i) ≤ 6 := by
      have card : ((Finset.univ.erase i).erase s).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have each : ∀ j ∈ (Finset.univ.erase i).erase s, Tj C a i j (x i) ≤ 6 := by
        intro j hj
        obtain ⟨js, hj2⟩ := Finset.mem_erase.1 hj
        have ji := (Finset.mem_erase.1 hj2).1
        refine Tj_third B hC ji.symm ?_
        have u := norm_sub_le_norm_sub_add_norm_sub (C j) (x i) (C s)
        rw [norm_sub_rev (C j) (x i), hC j s js] at u
        unfold xij; rw [← hr]; linarith
      refine (Finset.sum_le_card_nsmul _ _ 6 each).trans ?_
      rw [nsmul_eq_mul]
      have : (((Finset.univ.erase i).erase s).card : ℝ) ≤ 1 := by exact_mod_cast card
      linarith
    have split : ∑ j ∈ Finset.univ.erase i, Tj C a i j (x i)
        = Tj C a i s (x i) + ∑ j ∈ (Finset.univ.erase i).erase s, Tj C a i j (x i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ _⟩)).symm
    have partner := Tj_partner (y := x i) B hC ne
    have evle : ev c C a p q (fun _ => .plain) id i (x i)
        ≤ 2 * E + 2 * Tj C a i s (x i) - a - (7 / 8) * Ei := by
      have e : ev c C a p q (fun _ => .plain) id i (x i)
          = 2 * logO c C a 0 i .plain (x i) + (r - ‖x i - C s‖) := by
        unfold ev Fx
        rw [ite_eq_left (id_eq i), nw_id, om_pair hpq h]
      have z : ((0 : ℕ) : ℝ) * Real.log (Pch n a (tau (R0 a) ‖x i - C i‖)) = 0 := by
        rw [Nat.cast_zero, zero_mul]
      rw [z, ← hr] at hsharp
      rw [e, hE]
      linarith
    have x0 : 0 ≤ xij (C i) (C s) a (x i) := Chan.xij_nonneg (hC i s ne)
    have r9 : 0 ≤ (1 + 2 * a) / (1 + xij (C i) (C s) a (x i)) * (9 * mm a) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    refine (Real.exp_le_exp.2 evle).trans ?_
    have e : Real.exp (2 * E + 2 * Tj C a i s (x i) - a - (7 / 8) * Ei)
        = Real.exp (2 * E) * Real.exp (Tj C a i s (x i)) ^ 2 * Real.exp (-a)
          * Real.exp (-(7 / 8) * Ei) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    have sq2 := pow_le_pow_left₀ (Real.exp_pos _).le partner 2
    rw [mul_pow] at sq2
    have := mul_le_mul_of_nonneg_left sq2 (Real.exp_pos (2 * E)).le
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (Real.exp_pos (-a)).le)
      (Real.exp_pos (-(7 / 8) * Ei)).le
    exact this.trans_eq (by ring)
  -- another electron
  have oth : ∀ o ∈ others p q, Real.exp (ev c C a p q (fun _ => .plain) id o (x o))
      ≤ Real.exp (4 + 4 * As) * Real.exp (-‖x o - C o‖) := by
    intro o ho
    have hr := go o ho
    set r := ‖x o - C o‖ with hr'
    have r0 : 0 ≤ r := norm_nonneg _
    have hsharp := hs C hC 0 o (x o)
    have z : ((0 : ℕ) : ℝ) * Real.log (Pch n a (tau (R0 a) ‖x o - C o‖)) = 0 := by
      rw [Nat.cast_zero, zero_mul]
    rw [z, ← hr', add_zero] at hsharp
    have m0' : max (r - a) 0 = 0 := max_eq_right (by linarith)
    rw [m0', zero_div, add_zero, Real.log_one, mul_zero, add_zero] at hsharp
    have Ar : As * r / a ≤ As := by
      rw [div_le_iff₀ a0]
      exact mul_le_mul_of_nonneg_left (by linarith) As0
    have sumT : ∑ j ∈ Finset.univ.erase o, Tj C a o j (x o) ≤ 2 := by
      have card : (Finset.univ.erase o).card ≤ 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have each : ∀ j ∈ Finset.univ.erase o, Tj C a o j (x o) ≤ 1 := by
        intro j hj
        exact Tj_near B hC (Finset.mem_erase.1 hj).1.symm (by linarith)
      refine (Finset.sum_le_card_nsmul _ _ 1 each).trans ?_
      rw [nsmul_eq_mul, mul_one]
      exact_mod_cast card
    have e : ev c C a p q (fun _ => .plain) id o (x o) = 2 * logO c C a 0 o .plain (x o) := by
      unfold ev Fx
      rw [ite_eq_left (id_eq o), nw_id, om_o C ho, add_zero]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [e]
    linarith
  have m1 := mov p q pp gp
  have m2 := mov q p qq gq
  rw [← hEp, ← hξp] at m1
  rw [← hEq, ← hξq] at m2
  set U := ∏ o ∈ others p q, Real.exp (-‖x o - C o‖) with hU
  have U0 : 0 ≤ U := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have prodo : ∏ o ∈ others p q, Real.exp (ev c C a p q (fun _ => .plain) id o (x o))
      ≤ Real.exp (4 + 4 * As) * U := by
    refine (Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) oth).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    refine mul_le_mul_of_nonneg_right ?_ U0
    have card : (others p q).card ≤ 1 := by
      unfold others
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    refine (pow_le_pow_right₀ (Real.one_le_exp (by linarith)) card).trans_eq (pow_one _)
  have ratio := ratio_le (show 8 ≤ a by linarith) win Ep0 Eq0 ξp0 ξq0 xp1 xq1
  rw [← hH] at ratio
  have ratio0 : 0 ≤ (1 + 2 * a) / (1 + ξp) * ((1 + 2 * a) / (1 + ξq)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  have ratio2 := pow_le_pow_left₀ ratio0 ratio 2
  have s1 := sq_le_exp Ep0
  have s2 := sq_le_exp Eq0
  have half : ∀ l r : ℝ, 0 ≤ r → Real.exp (-(excl a l r / 2))
      ≤ Tr (1 / 4) (Hl a l) r * Real.exp (-(Dl a l / 2)) := by
    intro l r r0
    unfold Tr
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := chi_le_excl (a := a) (l := l) r0
    have h2 := Dl_le_excl (a := a) (l := l) (r := r)
    linarith
  -- the exponential factors in the excess
  have expo : ∀ E' : ℝ, 0 ≤ E' → (1 + E') ^ 2 * Real.exp (-(7 / 8) * E')
      ≤ Real.exp 6 * Real.exp (-(E' / 2)) := by
    intro E' h
    refine (mul_le_mul_of_nonneg_right (sq_le_exp h) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have main : Ychan c C a (fun _ => .plain) id x ^ 2 * omg C p q x
      ≤ Real.exp (4 * E + 4 + 4 * As + 12) * 54 ^ 2 * 9 ^ 4 * a ^ 2 * mm a ^ 4
        * Real.exp (-2 * a) * (((1 + H) ^ 2)⁻¹ * Real.exp (-(Ep / 2))
          * Real.exp (-(Eq' / 2))) * U := by
    have pr : pref c a (id : Fin n → Fin n) = 1 := by simp [pref, nw_id]
    rw [sq_eq c C a hpq, pr, one_pow, one_mul, sum_pq hpq, Real.exp_add, Real.exp_add,
      Real.exp_sum]
    refine (mul_le_mul (mul_le_mul m1 m2 (Real.exp_pos _).le (by positivity)) prodo
      (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) (by positivity)).trans ?_
    set X := (1 + 2 * a) / (1 + ξp) with hX
    set Y := (1 + 2 * a) / (1 + ξq) with hY
    have H1 : (1 + H) ≠ 0 := by linarith
    have step : (X * Y) ^ 2 * (Real.exp (-(7 / 8) * Ep) * Real.exp (-(7 / 8) * Eq'))
        ≤ 54 ^ 2 * a ^ 2 * ((1 + H) ^ 2)⁻¹ * (Real.exp 6 * Real.exp (-(Ep / 2)))
          * (Real.exp 6 * Real.exp (-(Eq' / 2))) := by
      refine (mul_le_mul_of_nonneg_right ratio2
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
      have e : (54 * a * (1 + Ep) * (1 + Eq') / (1 + H)) ^ 2
          * (Real.exp (-(7 / 8) * Ep) * Real.exp (-(7 / 8) * Eq'))
          = 54 ^ 2 * a ^ 2 * ((1 + H) ^ 2)⁻¹
            * ((1 + Ep) ^ 2 * Real.exp (-(7 / 8) * Ep))
            * ((1 + Eq') ^ 2 * Real.exp (-(7 / 8) * Eq')) := by
        rw [div_pow, div_eq_mul_inv]; ring
      rw [e]
      have c0 : 0 ≤ 54 ^ 2 * a ^ 2 * ((1 + H) ^ 2)⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.2 (sq_nonneg _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (expo Ep Ep0) c0) (expo Eq' Eq0)
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg c0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    set W := Real.exp (2 * E) ^ 2 * (9 * mm a) ^ 4 * Real.exp (-a) ^ 2
      * (Real.exp (4 + 4 * As) * U) with hW
    have W0 : 0 ≤ W := by
      rw [hW]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le U0)
    have := mul_le_mul_of_nonneg_left step W0
    refine le_of_eq_of_le ?_ (this.trans_eq ?_)
    · rw [hW]; ring
    · have e1 : Real.exp (4 * E + 4 + 4 * As + 12)
          = Real.exp (2 * E) ^ 2 * Real.exp (4 + 4 * As) * Real.exp 6 ^ 2 := by
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have e2 : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hW, e1, e2]; ring
  -- assembly
  have h1 := half lp P P0
  have h2 := half lq P' P'0
  rw [← Epx] at h1
  rw [← Eqx] at h2
  have gk : GI C a p q (x p) (x q) = ENNReal.ofReal (((1 + H) ^ 2)⁻¹
      * (Tr (1 / 4) H P * Real.exp (-(Dl a lp / 2)))
      * (Tr (1 / 4) (Hl a lq) P' * Real.exp (-(Dl a lq / 2)))) := by
    unfold GI kI
    simp only [← hlp, ← hlq, ← hP, ← hP', ← hH]
    exact ite_eq_left win
  have gpr : ∏ i ∈ others p q, gw C i (x i) = ENNReal.ofReal U := by
    rw [hU, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]; rfl
  have i0 : 0 ≤ ((1 + H) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have g0 : 0 ≤ ((1 + H) ^ 2)⁻¹ * (Tr (1 / 4) H P * Real.exp (-(Dl a lp / 2)))
      * (Tr (1 / 4) (Hl a lq) P' * Real.exp (-(Dl a lq / 2))) :=
    mul_nonneg (mul_nonneg i0 (mul_nonneg (Tr_pos _ _ _).le (Real.exp_pos _).le))
      (mul_nonneg (Tr_pos _ _ _).le (Real.exp_pos _).le)
  have K0 : 0 ≤ Real.exp (4 * E + 4 + 4 * As + 12) * 54 ^ 2 * 9 ^ 4 * a ^ 2 * mm a ^ 4
      * Real.exp (-2 * a) := by positivity
  rw [gk, gpr, ← ENNReal.ofReal_mul g0, ← ENNReal.ofReal_mul K0]
  refine ENNReal.ofReal_le_ofReal (main.trans ?_)
  rw [mul_assoc _ _ U]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ U0) K0
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 i0) h2 (Real.exp_pos _).le
    (mul_nonneg i0 (mul_nonneg (Tr_pos _ _ _).le (Real.exp_pos _).le))

end Slab
end Results.Exchange
