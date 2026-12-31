import Results.Exchange.SlabSize.EndId

/-! Section 9.2, item 3: the channel with one wrong electron (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The cusp function is nonnegative. -/
theorem cusp_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cusp t := by
  unfold cusp
  split_ifs with h
  · have : t ^ 3 ≤ t := by
      have := pow_le_pow_of_le_one ht h (show 1 ≤ 3 by norm_num)
      rwa [pow_one] at this
    have : 0 ≤ t ^ 4 := pow_nonneg ht 4
    linarith
  · norm_num

/-- The kernel of the channel in which `p` goes to the nucleus of `q`. -/
def GII (C : Fin n → E3) (a : ℝ) (p q : Fin n) : E3 → E3 → ℝ≥0∞ := fun y y' =>
  if |lon C a p q y' - lon C a p q y| ≤ 2 then
    ENNReal.ofReal (Real.exp (-(1 / 2 * ‖y - C q‖)))
      * ENNReal.ofReal (Tr (1 / 4) (Hl a (lon C a p q y')) (rad C a p q y'))
  else 0

attribute [local irreducible] Hl Tr lon rad

/-- The kernel of the channel with one wrong electron is measurable. -/
theorem measurable_GII (C : Fin n → E3) (a : ℝ) (p q : Fin n) :
    Measurable (Function.uncurry (GII C a p q)) := by
  have h : Measurable (Hl a) := by
    refine Continuous.measurable ?_
    unfold Hl; fun_prop
  have hT := (continuous_Tr (1 / 4)).measurable
  have m := measurable_lon_rad C a p q
  have m1 : Measurable (fun w : E3 × E3 => lon C a p q w.1) := m.fst
  have m3 : Measurable (fun w : E3 × E3 => lon C a p q w.2) := m.snd.snd.fst
  have m4 : Measurable (fun w : E3 × E3 => rad C a p q w.2) := m.snd.snd.snd
  have S : MeasurableSet {w : E3 × E3 | |lon C a p q w.2 - lon C a p q w.1| ≤ 2} := by
    refine measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp (m3.sub m1)
  have f1 : Measurable (fun w : E3 × E3 => Real.exp (-(1 / 2 * ‖w.1 - C q‖))) :=
    (by fun_prop : Continuous fun w : E3 × E3 => Real.exp (-(1 / 2 * ‖w.1 - C q‖))).measurable
  have hm : Measurable (fun w : E3 × E3 => Hl a (lon C a p q w.2)) := h.comp m3
  have f2 : Measurable (fun w : E3 × E3 =>
      Tr (1 / 4) (Hl a (lon C a p q w.2)) (rad C a p q w.2)) := hT.comp (hm.prodMk m4)
  exact Measurable.ite S (f1.ennreal_ofReal.mul f2.ennreal_ofReal) measurable_const

/-- The integral of this kernel. -/
theorem two_int {A : ℝ} (hA : TrOK A (1 / 4)) {a : ℝ} (ha : 1 ≤ a) {C : Fin n → E3}
    {p q : Fin n} (F : Frame C a p q) (hpq : p ≠ q) (g : Fin n → E3 → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Pos n, GII C a p q (x p) (x q) * ∏ i ∈ others p q, g i (x i)
      ≤ ENNReal.ofReal (8 * A * a) * Wint (1 / 2) * ∏ i ∈ others p q, ∫⁻ y, g i y := by
  obtain ⟨A0', hT⟩ := hA
  have a0 : 0 ≤ a := by linarith
  set f : E3 → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(1 / 2 * ‖y - C q‖))) with hf
  have fm : Measurable f :=
    (by fun_prop : Continuous fun y : E3 =>
      Real.exp (-(1 / 2 * ‖y - C q‖))).measurable.ennreal_ofReal
  set Q : ℝ → E2 → ℝ≥0∞ := fun l ρ => ENNReal.ofReal (2 * A * a) * f (F.φ (l, ρ)) with hQ
  have lonF : ∀ z : Cyl, lon C a p q (F.φ z) = z.1 := fun z => F.lon_eq z
  have radF : ∀ z : Cyl, rad C a p q (F.φ z) = ‖z.2‖ := fun z => F.rad_eq z
  refine (kernel_le F hpq (measurable_GII C a p q) Q ?_ ?_ g hg).trans
    (mul_le_mul_left ?_ _)
  · intro z z' h
    unfold GII
    rw [lonF, lonF]
    exact ite_eq_right (not_le.2 h)
  · intro z l' hl
    obtain ⟨l, ρ⟩ := z
    simp only at hl
    set H' := Hl a l' with hH'
    have H'0 : 0 ≤ H' := Hl_nonneg a l'
    have H'a : H' ≤ a := by
      rw [hH']
      unfold Hl
      refine max_le a0 ?_
      rcases le_total l' a with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have e : ∀ ρ' : E2, GII C a p q (F.φ (l, ρ)) (F.φ (l', ρ'))
        = f (F.φ (l, ρ)) * ENNReal.ofReal (Tr (1 / 4) H' ‖ρ'‖) := by
      intro ρ'
      unfold GII
      rw [lonF, lonF, radF, hH', hf]
      exact ite_eq_left hl
    simp only [e, hQ]
    rw [lintegral_const_mul' _ _ (by rw [hf]; exact ENNReal.ofReal_ne_top),
      mul_comm (ENNReal.ofReal (2 * A * a))]
    refine mul_le_mul_right ((hT H' H'0).1.trans (ENNReal.ofReal_le_ofReal ?_)) _
    have := mul_le_mul_of_nonneg_left (show 1 + H' ≤ 2 * a by linarith) A0'.le
    linarith
  · have i : ∫⁻ l, ∫⁻ ρ : E2, f (F.φ (l, ρ)) = Wint (1 / 2) := by
      rw [← lintegral_frame F.mp fm, hf]
      exact lintegral_expc _ _
    have e : ∀ l, ∫⁻ ρ : E2, 4 * Q l ρ
        = ENNReal.ofReal (8 * A * a) * ∫⁻ ρ : E2, f (F.φ (l, ρ)) := by
      intro l
      have e' : ∀ ρ : E2, 4 * Q l ρ = ENNReal.ofReal (8 * A * a) * f (F.φ (l, ρ)) := by
        intro ρ
        simp only [hQ]
        rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
      simp only [e']
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, i]

/-- The channel with one wrong electron: the bound near the segment, negligible elsewhere. -/
theorem two_point (hn : n = 2 ∨ n = 3) {c : Ch} (h1 : 1 ≤ c.C1) (h8 : 1 ≤ c.C8)
    {A A' As : ℝ} (hT : TauOK A) (hF : FacOK n c A') (hS : SharpOK n c As) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a in atTop,
    ∀ C : Fin n → E3, Equi a C → ∀ (p q : Fin n), p ≠ q → ∀ x : Pos n, |slab C a p q x| ≤ 2 →
      ENNReal.ofReal (Ychan c C a (fun _ => .plain) (al p q) x ^ 2 * omg C p q x)
        ≤ ENNReal.ofReal (K * a ^ 2 * mm a ^ 2 * Real.log a ^ 2 * Real.exp (-2 * a))
            * (GII C a p q (x p) (x q) * ∏ i ∈ others p q, gw C i (x i))
          + ENNReal.ofReal (Real.exp (-2 * a - 9 * Real.log a) * dec C a (al p q) x) := by
  have As0 := hS.1
  have A0' := hT.1
  set Cq := 10 + 4 * As + A / 4 with hCq
  set E := 9 + A / 4 + 2 * Cq with hE
  refine ⟨c.C8 ^ 2 * Real.exp E, mul_nonneg (sq_nonneg _) (Real.exp_pos _).le, ?_⟩
  filter_upwards [hS.2, neg_point hn h8 hT hF, eventually_bigY A,
    eventually_ge_atTop (8 * c.C1 + c.C1 * A)] with a hs hng B aC C hC p q hpq x hsl
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have m8 := B.m8
  have m0 : 0 < mm a := by linarith
  have n1 : 1 ≤ n := by omega
  have pp : Pair p q p q := Or.inl ⟨rfl, rfl⟩
  have qq : Pair p q q p := Or.inr ⟨rfl, rfl⟩
  have ap : al p q p = q := al_p p q
  have aq : al p q q = q := al_ne hpq.symm
  have ao : ∀ i ∈ others p q, al p q i = i := fun i hi => al_ne (mem_others.1 hi).1
  have slabR := (slab_table (by linarith) hC hpq x).1 hsl
  by_cases good : ‖x q - C q‖ ≤ a / 2 ∧ ∀ o ∈ others p q, ‖x o - C o‖ ≤ a / 4
  swap
  · refine le_add_left (ENNReal.ofReal_le_ofReal (hng C hC p q hpq _ _ x ?_))
    have a0' := a0.le
    have mp := tb_moving (α := al p q) a0' hC hpq pp (x p)
    have mq := tb_moving (α := al p q) a0' hC hpq qq (x q)
    have rest : ∀ i ∈ others p q,
        tb C a p q (al p q) i (x i) ≤ -‖x i - C (al p q i)‖ / 20 := by
      intro i hi
      rw [tb_other hi _ (ao i hi), ao i hi]
      have := norm_nonneg (x i - C i)
      linarith
    rcases not_and_or.1 good with h | h
    · refine tb_sum hpq x ?_ rest
      have far := lt_of_not_ge h
      have h1' := tb_partner (α := al p q) a0' hC hpq pp ap (x p)
      have h2' := tb_own (C := C) (a := a) (α := al p q) hpq qq aq (x q)
      have u := norm_sub_le_norm_sub_add_norm_sub (x q) (C p) (C q)
      rw [hC p q hpq] at u
      rw [ap, aq, h2']
      have v := norm_nonneg (x p - C q)
      linarith
    · push Not at h
      obtain ⟨o, ho, hfar⟩ := h
      have key : ∑ i ∈ others p q, tb C a p q (al p q) i (x i)
          ≤ -(a / 4) - ∑ i ∈ others p q, ‖x i - C (al p q i)‖ / 20 := by
        rw [← Finset.add_sum_erase _ _ ho,
          ← Finset.add_sum_erase _ (fun i => ‖x i - C (al p q i)‖ / 20) ho,
          tb_other ho _ (ao o ho), ao o ho]
        have h2' : ∑ i ∈ (others p q).erase o, tb C a p q (al p q) i (x i)
            ≤ ∑ i ∈ (others p q).erase o, -(‖x i - C (al p q i)‖ / 20) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := rest i (Finset.mem_of_mem_erase hi)
          linarith
        rw [Finset.sum_neg_distrib] at h2'
        linarith
      rw [sum_pq hpq, sum_pq hpq (fun i => ‖x i - C (al p q i)‖ / 20)]
      have v := norm_nonneg (x p - C (al p q p))
      have w := norm_nonneg (x q - C (al p q q))
      linarith
  obtain ⟨gq, go⟩ := good
  refine le_add_right ?_
  set R := ‖x p - C q‖ with hR
  set r := ‖x q - C q‖ with hr
  set R' := ‖x q - C p‖ with hR'
  set Eq' := r + R' - a with hEq
  have R0' : 0 ≤ R := norm_nonneg _
  have r0 : 0 ≤ r := norm_nonneg _
  have Eq0 : 0 ≤ Eq' := (two_le_excess (y := x q) (hC q p hpq.symm)).2.1
  have rE : r ≤ Eq' + R + 2 := by rw [hEq]; linarith
  have C1a : 8 * c.C1 ≤ a := by
    have := mul_nonneg (show 0 ≤ c.C1 by linarith) A0'
    linarith
  have C1A : c.C1 * A ≤ a := by linarith
  -- the factor `log P`
  have lp : ∀ s : ℝ, 0 ≤ s → Real.log (Pch n a (tau (R0 a) s)) ≤ s / 4 + A / 8 + 3 := by
    intro s s0
    obtain ⟨t0, _, t2⟩ := tau_up hT B s0
    exact (logP_lin n1 t0).trans (by linarith)
  have evp : ev c C a p q (fun _ => .plain) (al p q) p (x p) ≤ -a - R + 8 + A / 4 := by
    have e : ev c C a p q (fun _ => .plain) (al p q) p (x p)
        = 2 * logQ c C a 1 q .plain (x p) + (‖x p - C p‖ - R) := by
      unfold ev Fx
      rw [ite_eq_right (show al p q p ≠ p by rw [ap]; exact hpq.symm), nw_al hpq, ap,
        om_p, ← hR]
    have cus : 0 ≤ ∑ l ∈ Finset.univ.erase q, cusp ‖x p - C l‖ :=
      Finset.sum_nonneg fun l _ => cusp_nonneg (norm_nonneg _)
    have bw : betaW C a q .plain (x p) = 0 := rfl
    have q1 : logQ c C a 1 q .plain (x p)
        ≤ -a - R + c.C1 * tau (R0 a) R / a + Real.log (Pch n a (tau (R0 a) R)) := by
      unfold logQ
      rw [bw, ← hR, Nat.cast_one, one_mul]
      linarith
    have ct : c.C1 * tau (R0 a) R / a ≤ R / 4 + 1 := by
      obtain ⟨t0, _, t2⟩ := tau_up hT B R0'
      rw [div_le_iff₀ a0]
      have h1' := mul_le_mul_of_nonneg_left t2 (show 0 ≤ c.C1 by linarith)
      have h2' := mul_le_mul_of_nonneg_right C1a R0'
      nlinarith
    have u := norm_sub_le_norm_sub_add_norm_sub (x p) (C q) (C p)
    rw [hC q p hpq.symm, ← hR] at u
    have := lp R R0'
    rw [e]; linarith
  -- own electrons
  have own : ∀ i : Fin n, ‖x i - C i‖ ≤ a / 2 →
      (∀ j ∈ Finset.univ.erase i, Tj C a i j (x i) ≤ 1) →
      logO c C a 1 i .plain (x i) ≤ -(3 / 4) * ‖x i - C i‖ + 5 + 2 * As + A / 8 := by
    intro i hi hj
    have s0 : 0 ≤ ‖x i - C i‖ := norm_nonneg _
    have hsharp := hs C hC 1 i (x i)
    have m0' : max (‖x i - C i‖ - a) 0 = 0 := max_eq_right (by linarith)
    rw [m0', zero_div, add_zero, Real.log_one, mul_zero, add_zero, Nat.cast_one, one_mul]
      at hsharp
    have Ar : As * ‖x i - C i‖ / a ≤ As := by
      rw [div_le_iff₀ a0]
      exact mul_le_mul_of_nonneg_left (by linarith) As0
    have sumT : ∑ j ∈ Finset.univ.erase i, Tj C a i j (x i) ≤ 2 := by
      have card : (Finset.univ.erase i).card ≤ 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      refine (Finset.sum_le_card_nsmul _ _ 1 hj).trans ?_
      rw [nsmul_eq_mul, mul_one]
      exact_mod_cast card
    have := lp _ s0
    linarith
  have evq : ev c C a p q (fun _ => .plain) (al p q) q (x q)
      ≤ -a - Eq' / 2 + R / 2 + 1 + Cq := by
    have e : ev c C a p q (fun _ => .plain) (al p q) q (x q)
        = 2 * logO c C a 1 q .plain (x q) + (r - R') := by
      unfold ev Fx
      rw [ite_eq_left aq, nw_al hpq, om_q C hpq, ← hr, ← hR']
    have := own q gq fun j hj => Tj_near B hC (Finset.mem_erase.1 hj).1.symm gq
    rw [← hr] at this
    rw [e, hCq]; linarith
  have evo : ∀ o ∈ others p q, ev c C a p q (fun _ => .plain) (al p q) o (x o)
      ≤ -‖x o - C o‖ + Cq := by
    intro o ho
    have h4 := go o ho
    have h2 : ‖x o - C o‖ ≤ a / 2 := by linarith
    have s0 : 0 ≤ ‖x o - C o‖ := norm_nonneg _
    have e : ev c C a p q (fun _ => .plain) (al p q) o (x o)
        = 2 * logO c C a 1 o .plain (x o) := by
      unfold ev Fx
      rw [ite_eq_left (ao o ho), nw_al hpq, om_o C ho, add_zero]
    have := own o h2 fun j hj => Tj_near B hC (Finset.mem_erase.1 hj).1.symm h2
    rw [e, hCq]; linarith
  set U := ∏ o ∈ others p q, Real.exp (-‖x o - C o‖) with hU
  have U0 : 0 ≤ U := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have Cq0 : 0 ≤ Cq := by rw [hCq]; linarith
  have prodo : ∏ o ∈ others p q, Real.exp (ev c C a p q (fun _ => .plain) (al p q) o (x o))
      ≤ Real.exp Cq * U := by
    have each : ∀ o ∈ others p q,
        Real.exp (ev c C a p q (fun _ => .plain) (al p q) o (x o))
          ≤ Real.exp Cq * Real.exp (-‖x o - C o‖) := by
      intro o ho
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [evo o ho])
    refine (Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) each).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    refine mul_le_mul_of_nonneg_right ?_ U0
    have card : (others p q).card ≤ 1 := by
      unfold others
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact (pow_le_pow_right₀ (Real.one_le_exp Cq0) card).trans_eq (pow_one _)
  have pr : pref c a (al p q) = c.C8 * a * mm a * Real.log a := by
    unfold pref
    rw [nw_al hpq]
    simp
  have main : Ychan c C a (fun _ => .plain) (al p q) x ^ 2 * omg C p q x
      ≤ c.C8 ^ 2 * Real.exp E * a ^ 2 * mm a ^ 2 * Real.log a ^ 2 * Real.exp (-2 * a)
        * (Real.exp (-(1 / 2 * R)) * Real.exp (-(Eq' / 2))) * U := by
    rw [sq_eq c C a hpq, pr, sum_pq hpq, Real.exp_add, Real.exp_add, Real.exp_sum]
    have step : Real.exp (ev c C a p q (fun _ => .plain) (al p q) p (x p))
          * Real.exp (ev c C a p q (fun _ => .plain) (al p q) q (x q))
          * ∏ o ∈ others p q, Real.exp (ev c C a p q (fun _ => .plain) (al p q) o (x o))
        ≤ Real.exp (-a - R + 8 + A / 4) * Real.exp (-a - Eq' / 2 + R / 2 + 1 + Cq)
          * (Real.exp Cq * U) :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 evp) (Real.exp_le_exp.2 evq)
        (Real.exp_pos _).le (Real.exp_pos _).le) prodo
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left step (sq_nonneg _)).trans_eq ?_
    have e : Real.exp (-a - R + 8 + A / 4) * Real.exp (-a - Eq' / 2 + R / 2 + 1 + Cq)
          * Real.exp Cq
        = Real.exp E * Real.exp (-2 * a) * (Real.exp (-(1 / 2 * R))
          * Real.exp (-(Eq' / 2))) := by
      simp only [← Real.exp_add]
      congr 1
      rw [hE]; ring
    have r4 : ∀ x y z u : ℝ, x * y * (z * u) = x * y * z * u := fun x y z u => by ring
    rw [r4, e]
    ring
  have half : Real.exp (-(Eq' / 2))
      ≤ Tr (1 / 4) (Hl a (lon C a p q (x q))) (rad C a p q (x q)) := by
    have ex : Eq' = excl a (lon C a p q (x q)) (rad C a p q (x q)) := by
      rw [hEq, add_comm r]; exact excess_eq a0 hC hpq (x q)
    have h1' : chi (Hl a (lon C a p q (x q))) (rad C a p q (x q))
        ≤ excl a (lon C a p q (x q)) (rad C a p q (x q)) := by
      refine chi_le_excl ?_
      unfold rad
      exact norm_nonneg _
    unfold Tr
    refine Real.exp_le_exp.2 ?_
    linarith
  have win : |lon C a p q (x q) - lon C a p q (x p)| ≤ 2 := by rw [← slab_eq]; exact hsl
  have gk : GII C a p q (x p) (x q) = ENNReal.ofReal (Real.exp (-(1 / 2 * R)))
      * ENNReal.ofReal (Tr (1 / 4) (Hl a (lon C a p q (x q))) (rad C a p q (x q))) := by
    unfold GII
    exact ite_eq_left win
  have gpr : ∏ i ∈ others p q, gw C i (x i) = ENNReal.ofReal U := by
    rw [hU, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]; rfl
  have K0 : 0 ≤ c.C8 ^ 2 * Real.exp E * a ^ 2 * mm a ^ 2 * Real.log a ^ 2
      * Real.exp (-2 * a) := by positivity
  rw [gk, gpr, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Tr_pos _ _ _).le),
    ← ENNReal.ofReal_mul K0]
  refine ENNReal.ofReal_le_ofReal (main.trans ?_)
  rw [mul_assoc _ _ U]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ U0) K0
  exact mul_le_mul_of_nonneg_left half (Real.exp_pos _).le

end Slab
end Results.Exchange
