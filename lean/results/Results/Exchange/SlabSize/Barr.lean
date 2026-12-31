import Results.Exchange.SlabSize.BarrDom

/-! Section 9.2, items 4 and 5: the front and lateral barriers (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- All channels of the admissible versions, with one bound. -/
theorem barr_chan (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) :
    ∃ B : ℝ, ∃ Z : ℝ≥0∞, Z ≠ ⊤ ∧ ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
      ∀ p q : Fin n, p ≠ q → ∀ v : Fin n → Ver n, Adm p q v → ∀ α : Fin n → Fin n,
        Maj C a p q (Ychan c C a v α)
          (ENNReal.ofReal (Real.exp (B * Real.log a + 2 * c0 * (Gv p q v * a) - 2 * a)) * Z) := by
  obtain ⟨h1, h3, h8, -⟩ := hc
  obtain ⟨A, hT⟩ := exists_TauOK
  obtain ⟨A', hF⟩ := exists_FacOK hn c h1 h3
  have A0' := hT.1
  have A'0 := hF.1
  set E := A' + (A + 1) with hE
  have E0 : 0 ≤ E := by linarith
  set K0 := c.C8 ^ 6 * Real.exp (4 * c0 + 4 * E + 2) with hK0
  have K00 : 0 ≤ K0 := mul_nonneg (by positivity) (Real.exp_pos _).le
  refine ⟨33 + 6 * E, ENNReal.ofReal K0 * Wb + Wb, ?_, ?_⟩
  · exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top Wb_ne_top, Wb_ne_top⟩
  filter_upwards [hF.2, neg_point hn h8 hT hF, eventually_bigY A,
    eventually_ge_atTop (16 * (2 * E + 1))] with a hf hng B aE C hC p q hpq v hv α
  have a100 := B.a100
  have a0 : 0 < a := by linarith
  have a1 : 1 ≤ a := by linarith
  have l0 : 0 ≤ Real.log a := Real.log_nonneg a1
  set X := Real.exp ((33 + 6 * E) * Real.log a + 2 * c0 * (Gv p q v * a) - 2 * a) with hX
  -- the two dominant classes, for either order of the moving electrons
  have dom : ∀ p q : Fin n, p ≠ q → Adm p q v → ∀ α : Fin n → Fin n,
      α = id ∨ α = al p q →
      Maj C a p q (Ychan c C a v α) (ENNReal.ofReal
        (Real.exp ((33 + 6 * E) * Real.log a + 2 * c0 * (Gv p q v * a) - 2 * a))
        * (ENNReal.ofReal K0 * Wb)) := by
    intro p q hpq hv α hα
    set G := Gv p q v * a with hG
    set K := K0 * Real.exp ((24 + 6 * E) * Real.log a + 2 * c0 * G - 2 * a) with hK
    have Knn : 0 ≤ K := mul_nonneg K00 (Real.exp_pos _).le
    refine (maj_dec hn a1 Knn fun x hs => ?_).mono (le_of_eq ?_)
    swap
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 2
      have e9 : a ^ 9 = Real.exp (9 * Real.log a) := by
        rw [show (9 : ℝ) * Real.log a = ((9 : ℕ) : ℝ) * Real.log a by norm_num,
          Real.exp_natCast_mul, Real.exp_log a0]
      rw [hK, e9, mul_assoc, ← Real.exp_add, mul_comm]
      congr 2
      ring
    have dd : dec C a α x = Real.exp (-∑ i, ‖x i - C (α i)‖ / a) := by
      unfold dec
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have ds := dom_sum (k := 2 * E + 1) a100 (by linarith) aE hC hpq hv hα x hs
    rw [← hG] at ds
    have one : ∀ i : Fin n, ev c C a p q v α i (x i)
        ≤ (tb C a p q α i (x i) + 2 * c0 * stf C a v α i (x i)
          + (2 * E + 1) * (‖x i - C (α i)‖ / a)) + 2 * (E * Real.log a)
          - ‖x i - C (α i)‖ / a := by
      intro i
      have h := ev_stf (p := p) (q := q) hT B (hf C hC) v α i (x i)
      rw [← hE] at h
      have e : (2 * E + 1) * (‖x i - C (α i)‖ / a)
          = 2 * E * (‖x i - C (α i)‖ / a) + ‖x i - C (α i)‖ / a := by ring
      linarith
    have sumle := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at sumle
    have n3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have s3 := mul_le_mul_of_nonneg_right n3
      (show 0 ≤ 2 * (E * Real.log a) from mul_nonneg zero_le_two (mul_nonneg E0 l0))
    have pl := pref_le (n := n) A0' B h8 hn α
    have pl2 : pref c a α ^ 2 ≤ c.C8 ^ 6 * Real.exp (24 * Real.log a) := by
      refine (pow_le_pow_left₀ pl.1 pl.2 2).trans_eq ?_
      rw [show (24 : ℝ) * Real.log a = ((24 : ℕ) : ℝ) * Real.log a by norm_num,
        Real.exp_natCast_mul, Real.exp_log a0]
      ring
    have expo : Real.exp (∑ i, ev c C a p q v α i (x i))
        ≤ Real.exp (-2 * a + 2 * c0 * G + (4 * c0 + 4 * E + 2) + 6 * E * Real.log a)
          * dec C a α x := by
      rw [dd, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    rw [sq_eq c C a hpq]
    refine (mul_le_mul pl2 expo (Real.exp_pos _).le
      (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans_eq ?_
    have m : c.C8 ^ 6 * Real.exp (24 * Real.log a)
          * (Real.exp (-2 * a + 2 * c0 * G + (4 * c0 + 4 * E + 2) + 6 * E * Real.log a)
            * dec C a α x)
        = c.C8 ^ 6 * (Real.exp (24 * Real.log a) * Real.exp (-2 * a + 2 * c0 * G
          + (4 * c0 + 4 * E + 2) + 6 * E * Real.log a)) * dec C a α x := by ring
    have m' : K = c.C8 ^ 6 * (Real.exp (4 * c0 + 4 * E + 2)
        * Real.exp ((24 + 6 * E) * Real.log a + 2 * c0 * G - 2 * a)) := by
      rw [hK, hK0]; ring
    rw [m, m', ← Real.exp_add, ← Real.exp_add]
    congr 3
    ring
  have inZ : ENNReal.ofReal X * (ENNReal.ofReal K0 * Wb)
      ≤ ENNReal.ofReal X * (ENNReal.ofReal K0 * Wb + Wb) := mul_le_mul_right le_self_add _
  by_cases i1 : α = id
  · exact (dom p q hpq hv α (Or.inl i1)).mono inZ
  by_cases i2 : α = al p q
  · exact (dom p q hpq hv α (Or.inr i2)).mono inZ
  by_cases i3 : α = al q p
  · have := (dom q p hpq.symm hv.swap α (Or.inr i3)).swap
    rw [Gv_swap] at this
    exact this.mono inZ
  refine (maj_neg hn a1 fun x hs => ?_).mono ?_
  · rcases classify a100 hC hpq α x hs with h | h | h | h
    · exact absurd h i1
    · exact absurd h i2
    · exact absurd h i3
    · exact hng C hC p q hpq v α x h
  · have G0 : 0 ≤ Gv p q v * a := by
      classical
      unfold Gv
      split_ifs
      · linarith
      · simp
    have c00 : 0 ≤ c0 := by unfold c0; norm_num
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_add_self
    have h1' := mul_nonneg (show 0 ≤ 33 + 6 * E by linarith) l0
    have h2' := mul_nonneg (mul_nonneg zero_le_two c00) G0
    linarith

/-- The sum of the channels. -/
theorem maj_Yfun (hn : n = 2 ∨ n = 3) {a : ℝ} {c : Ch} {C : Fin n → E3} {p q : Fin n}
    {v : Fin n → Ver n} {Y : ℝ≥0∞}
    (h : ∀ α : Fin n → Fin n, Maj C a p q (Ychan c C a v α) Y) :
    Maj C a p q (Yfun c C a v) (ENNReal.ofReal 729 * Y) := by
  refine (Maj.sum Finset.univ fun α _ => h α).mono ?_
  have card : (Finset.univ : Finset (Fin n → Fin n)).card ≤ 27 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rcases hn with rfl | rfl <;> norm_num
  have cardE : ((Finset.univ : Finset (Fin n → Fin n)).card : ℝ≥0∞) ≤ ENNReal.ofReal 27 := by
    rw [show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    exact_mod_cast card
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul' cardE (mul_le_mul_left cardE _)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27)]
  norm_num

/-- The front version of both moving electrons is admissible. -/
theorem adm_vfr {p q : Fin n} : Adm p q (vfr p q) := by
  refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inl ?_), fun o ho => Or.inl ?_⟩
  · exact ite_eq_left (Or.inl rfl)
  · exact ite_eq_left (Or.inr rfl)
  · have := mem_others.1 ho
    exact ite_eq_right (not_or.2 this)

/-- The lateral versions are admissible and have no front electron. -/
theorem adm_vlat {p q : Fin n} (hpq : p ≠ q) : Adm p q (vlat p q) ∧ Gv p q (vlat p q) = 0 := by
  have h1 : vlat p q p = .lat q := ite_eq_left rfl
  have h2 : vlat p q q = .plain := ite_eq_right hpq.symm
  refine ⟨⟨Or.inr (Or.inr h1), Or.inl h2, fun o ho => Or.inl ?_⟩, ?_⟩
  · exact ite_eq_right (mem_others.1 ho).1
  · classical
    unfold Gv
    refine ite_eq_right ?_
    rw [h1, h2]
    rintro (h | h) <;> cases h

/-- The front version of another electron is admissible. -/
theorem adm_vone {p q i : Fin n} (hi : i ∈ others p q) :
    Adm p q (vone i) ∧ Gv p q (vone i) = 0 := by
  obtain ⟨ip, iq⟩ := mem_others.1 hi
  have h1 : vone i p = (.plain : Ver n) := ite_eq_right ip.symm
  have h2 : vone i q = (.plain : Ver n) := ite_eq_right iq.symm
  refine ⟨⟨Or.inl h1, Or.inl h2, fun o _ => ?_⟩, ?_⟩
  · unfold vone
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · classical
    unfold Gv
    refine ite_eq_right ?_
    rw [h1, h2]
    rintro (h | h) <;> cases h

/-- `e^(B log a - c₀ Λ/2)` tends to zero. -/
theorem tendsto_lam (B : ℝ) :
    Tendsto (fun a : ℝ => Real.exp (B * Real.log a - c0 * Lam a / 2)) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (100 * B) (c0 / 2)
    (by unfold c0; norm_num)
  have h2 : Tendsto Lam atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine (h1.comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a a0
  have L0 : 0 < Lam a := Real.rpow_pos_of_pos a0 _
  have lg : Real.log (Lam a) = 1 / 100 * Real.log a := Real.log_rpow a0 _
  rw [Function.comp_apply, Real.rpow_def_of_pos L0, ← Real.exp_add, lg]
  congr 1
  ring

end Slab

open Slab

variable {n : ℕ}

/-- Section 9.2, items 4 and 5: the front and lateral barriers. -/
theorem slab_barr (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) : ∃ T : ℝ, ∀ K, T ≤ K →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q →
      Nsl C a p q (barr c K C a p q) Set.univ ≤ ENNReal.ofReal (ε * exchangeScale a) := by
  obtain ⟨B, Z, hZ, h⟩ := barr_chan hn hc
  have c00 : 0 < c0 := by unfold c0; norm_num
  refine ⟨(B + 1) / (2 * c0), fun K hK ε hε => ?_⟩
  set Zr := Z.toReal with hZr
  have Zr0 : 0 ≤ Zr := ENNReal.toReal_nonneg
  have eZ : Z = ENNReal.ofReal Zr := (ENNReal.ofReal_toReal hZ).symm
  have lim : Tendsto (fun a : ℝ => 30000 * Zr * (a⁻¹ + Real.exp (B * Real.log a
      - c0 * Lam a / 2))) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.add (tendsto_lam B)).const_mul (30000 * Zr)
    rwa [add_zero, mul_zero] at this
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), lim.eventually_le_const hε]
    with a ha a1 small C hC p q hpq
  have a0 : 0 < a := by linarith
  have l0 : 0 ≤ Real.log a := Real.log_nonneg a1
  set w := a⁻¹ + Real.exp (B * Real.log a - c0 * Lam a / 2) with hw
  have w0 : 0 ≤ w := add_nonneg (inv_nonneg.2 a0.le) (Real.exp_pos _).le
  set U := ENNReal.ofReal (3000 * w * Real.exp (-2 * a)) * Z with hU
  -- one term of the barrier
  have term : ∀ s t m : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ m → m * (s * t) ≤ 3000 * w * Real.exp (-2 * a) →
      ENNReal.ofReal m * (ENNReal.ofReal s * (ENNReal.ofReal t * Z)) ≤ U := by
    intro s t m s0 t0 m0 hb
    rw [hU, ← mul_assoc (ENNReal.ofReal s), ← mul_assoc, ← ENNReal.ofReal_mul s0,
      ← ENNReal.ofReal_mul m0]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) Z
  have KB : (B - 2 * c0 * K) * Real.log a ≤ -Real.log a := by
    rw [div_le_iff₀ (by positivity)] at hK
    have := mul_le_mul_of_nonneg_right (show B - 2 * c0 * K ≤ -1 by linarith) l0
    linarith
  have c3 : a ^ (-c0 * K) = Real.exp (-c0 * K * Real.log a) := by
    rw [Real.rpow_def_of_pos a0, mul_comm]
  have inv : ∀ y : ℝ, y ≤ -Real.log a - 2 * a → Real.exp y ≤ w * Real.exp (-2 * a) := by
    intro y hy
    refine (Real.exp_le_exp.2 hy).trans ?_
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log a0,
      show -(2 * a) = -2 * a by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have we : 0 ≤ w * Real.exp (-2 * a) := mul_nonneg w0 (Real.exp_pos _).le
  set t0 := Real.exp (B * Real.log a - 2 * a) with ht0
  have t00 : 0 ≤ t0 := (Real.exp_pos _).le
  have lat : ∀ p' q' : Fin n, p' ≠ q' → Adm p q (vlat p' q') → Gv p q (vlat p' q') = 0 →
      Maj C a p q (Yfun c C a (vlat p' q'))
        (ENNReal.ofReal 729 * (ENNReal.ofReal t0 * Z)) := by
    intro p' q' _ had hG
    refine maj_Yfun hn fun α => ?_
    have := ha C hC p q hpq _ had α
    rwa [hG, zero_mul, mul_zero, add_zero] at this
  obtain ⟨l1, g1⟩ := adm_vlat hpq
  obtain ⟨l2, g2⟩ := adm_vlat hpq.symm
  have l2' := l2.swap
  rw [Gv_swap] at g2
  have M2 := ((lat p q hpq l1 g1).add (lat q p hpq.symm l2' g2)).const_mul
    (Real.exp (-c0 * Lam a / 4))
  have G1 : Gv p q (vfr p q) = 1 := by
    classical
    unfold Gv
    exact ite_eq_left (Or.inl (show vfr p q p = .front from ite_eq_left (Or.inl rfl)))
  set t1 := Real.exp (B * Real.log a + 2 * c0 * (1 * a) - 2 * a) with ht1
  have t10 : 0 ≤ t1 := (Real.exp_pos _).le
  have front : Maj C a p q (Yfun c C a (vfr p q))
      (ENNReal.ofReal 729 * (ENNReal.ofReal t1 * Z)) := by
    refine maj_Yfun hn fun α => ?_
    have := ha C hC p q hpq _ adm_vfr α
    rwa [G1] at this
  have M1 := front.const_mul (a ^ (-c0 * K) * Real.exp (-c0 * a))
  have M3 := Maj.sum (others p q) (C := C) (a := a) (p := p) (q := q)
    (g := fun i x => a ^ (-c0 * K) * Yfun c C a (vone i) x)
    (B := fun _ => ENNReal.ofReal ((a ^ (-c0 * K)) ^ 2)
      * (ENNReal.ofReal 729 * (ENNReal.ofReal t0 * Z))) fun i hi => by
    refine (maj_Yfun hn fun α => ?_).const_mul _
    have := ha C hC p q hpq _ (adm_vone hi).1 α
    rwa [(adm_vone hi).2, zero_mul, mul_zero, add_zero] at this
  have M := (M1.add M2).add M3
  refine (M.Nsl_le Set.univ).trans ?_
  have b1 : ENNReal.ofReal ((a ^ (-c0 * K) * Real.exp (-c0 * a)) ^ 2)
      * (ENNReal.ofReal 729 * (ENNReal.ofReal t1 * Z)) ≤ U := by
    refine term 729 t1 _ (by norm_num) t10 (sq_nonneg _) ?_
    have e : (a ^ (-c0 * K) * Real.exp (-c0 * a)) ^ 2 * (729 * t1)
        = 729 * Real.exp ((B - 2 * c0 * K) * Real.log a - 2 * a) := by
      have : Real.exp ((B - 2 * c0 * K) * Real.log a - 2 * a)
          = Real.exp (-c0 * K * Real.log a) ^ 2 * Real.exp (-c0 * a) ^ 2 * t1 := by
        rw [ht1, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [this, c3]; ring
    rw [e]
    have := inv _ (show (B - 2 * c0 * K) * Real.log a - 2 * a ≤ -Real.log a - 2 * a by linarith)
    linarith
  have b2 : ENNReal.ofReal (Real.exp (-c0 * Lam a / 4) ^ 2)
      * (2 * (ENNReal.ofReal 729 * (ENNReal.ofReal t0 * Z)
        + ENNReal.ofReal 729 * (ENNReal.ofReal t0 * Z))) ≤ U := by
    have e : 2 * (ENNReal.ofReal 729 * (ENNReal.ofReal t0 * Z)
          + ENNReal.ofReal 729 * (ENNReal.ofReal t0 * Z))
        = ENNReal.ofReal 2916 * (ENNReal.ofReal t0 * Z) := by
      rw [show (2916 : ℝ) = 4 * 729 by norm_num, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        show ENNReal.ofReal 4 = 4 by norm_num]
      ring
    rw [e]
    refine term 2916 t0 _ (by norm_num) t00 (sq_nonneg _) ?_
    have e2 : Real.exp (-c0 * Lam a / 4) ^ 2 * t0
        = Real.exp (B * Real.log a - c0 * Lam a / 2) * Real.exp (-2 * a) := by
      rw [ht0, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h1 : Real.exp (B * Real.log a - c0 * Lam a / 2) * Real.exp (-2 * a)
        ≤ w * Real.exp (-2 * a) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (inv_nonneg.2 a0.le)) (Real.exp_pos _).le
    have e3 : Real.exp (-c0 * Lam a / 4) ^ 2 * (2916 * t0)
        = 2916 * (Real.exp (-c0 * Lam a / 4) ^ 2 * t0) := by ring
    rw [e3, e2]
    linarith
  have b3 : ((others p q).card : ℝ≥0∞) * ∑ _i ∈ others p q,
      ENNReal.ofReal ((a ^ (-c0 * K)) ^ 2)
        * (ENNReal.ofReal 729 * (ENNReal.ofReal t0 * Z)) ≤ U := by
    have card : (others p q).card ≤ 1 := by
      unfold others
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have cardE : ((others p q).card : ℝ≥0∞) ≤ 1 := by exact_mod_cast card
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul' cardE (mul_le_mul_left cardE _)).trans ?_
    rw [one_mul, one_mul]
    refine term 729 t0 _ (by norm_num) t00 (sq_nonneg _) ?_
    have e : (a ^ (-c0 * K)) ^ 2 * (729 * t0)
        = 729 * Real.exp ((B - 2 * c0 * K) * Real.log a - 2 * a) := by
      have : Real.exp ((B - 2 * c0 * K) * Real.log a - 2 * a)
          = Real.exp (-c0 * K * Real.log a) ^ 2 * t0 := by
        rw [ht0, sq, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [this, c3]; ring
    rw [e]
    have := inv _ (show (B - 2 * c0 * K) * Real.log a - 2 * a ≤ -Real.log a - 2 * a by linarith)
    linarith
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right (add_le_add b1 b2) _) b3) _).trans ?_
  have ten : 2 * (2 * (U + U) + U) = ENNReal.ofReal 10 * U := by
    rw [show ENNReal.ofReal 10 = 10 by norm_num]; ring
  rw [ten, hU, eZ, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) w0)
    (Real.exp_pos _).le), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10)]
  refine ENNReal.ofReal_le_ofReal ?_
  have one : (1 : ℝ) ≤ a ^ (5 / 2 : ℝ) := Real.one_le_rpow a1 (by norm_num)
  have s1 := mul_le_mul_of_nonneg_right small (Real.exp_pos (-2 * a)).le
  have s2 := mul_le_mul_of_nonneg_left one (mul_nonneg hε.le (Real.exp_pos (-2 * a)).le)
  unfold exchangeScale
  linarith

end Results.Exchange
