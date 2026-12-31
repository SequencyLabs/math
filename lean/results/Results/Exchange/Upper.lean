import Results.Exchange.Upper.Layers
import Results.Exchange.Upper.OnKs
import Results.Exchange.GroundState
import Results.Exchange.Localise

/-! Package B16: the crude bound and Proposition 11, the upper bound for the ground state. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- The crude bound (C) of section 3. -/
theorem crude_bound (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) :
    ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ G : Ground C a, ∀ᵐ x, G.φ x
      ≤ Real.exp (A * Real.log a + ∑ i, (-‖x i - C i‖ + A * ‖x i - C i‖ / a)) := by
  obtain ⟨h1, h3, h8, hch⟩ := hc
  obtain ⟨b, hb, hid⟩ := chan_id_ge hn c h1 h3 h8
  obtain ⟨Af, hfac⟩ := factor_le hn c h1 h3
  obtain ⟨Ag, hsup⟩ := ground_sup hn
  obtain ⟨Ad, hgap⟩ := form_gap hn
  set B := max Af 0 with hB
  have B0 : 0 ≤ B := le_max_right _ _
  set A := |Real.log (2 / b)| + 16 + 3 * B with hA
  refine ⟨A, ?_⟩
  filter_upwards [chan_nice hn c h1 h3 h8, hfac, hid, hsup, form_pos hn, hch, hgap,
    Up.ev_big 0 1 0, Up.ev_rpow (s := 1 / 6) (by norm_num) (1000 * Ad),
    eventually_ge_atTop (max (max 27 c.C8) B)]
    with a hnice hfac hid hsup hpos hch hgap Bg hAd hbig
  intro C hC G
  have Nm := Bg.num
  have ha1 := Bg.one_le
  have ha0 := Bg.pos
  have a27 : 27 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
  have a8 : c.C8 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
  have aB : B ≤ a := le_trans (le_max_right _ _) hbig
  have hδ : |E1 C a + n / 2| ≤ A0 a / 1000 := by
    refine (hgap C hC).1.trans ?_
    have e : A0 a = a ^ (1 / 6 : ℝ) * a ^ (-(4 / 3) : ℝ) := by
      unfold A0
      rw [← Real.rpow_add ha0]; norm_num
    have p : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
    have := mul_le_mul_of_nonneg_right hAd p
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    linarith
  obtain ⟨Ypos, Ynice, Y2, Yd⟩ := hnice C hC _ Up.vok_const
  set Y := Yfun c C a (fun _ : Fin n => Ver.plain) with hY
  have gY : Up.Good C Y := Up.good_of_nice Ynice Y2 Yd
  have gS := gY.const_mul (2 / b)
  have hb2 : 0 < 2 / b := div_pos two_pos hb
  obtain ⟨p, q, hpq⟩ : ∃ p q : Fin n, p ≠ q := by
    rcases hn with rfl | rfl <;> exact ⟨0, 1, by decide⟩
  have main : ∀ᵐ x, G.φ x ≤ 2 / b * Y x := by
    refine le_of_super G (g := 1 / 10) (by norm_num) (hpos C hC) (Up.nice_of_good gS) gS.l2
      gS.dl2 (fun x hx hK => ?_) (fun x => mul_nonneg hb2.le (Ypos x).le) ?_
    · have cY := gY.smooth x hx
      have hch' := (hch C hC (E1 C a + n / 2) hδ _ Up.vok_const x hx hK).1
      rw [← hY] at hch'
      have q0 : 0 ≤ Up.Qo (pot1 C a) (E1 C a) Y x := by
        have : 0 ≤ A0 a / 4 * Y x :=
          mul_nonneg (div_nonneg (Real.rpow_nonneg ha0.le _) (by norm_num)) (Ypos x).le
        unfold Hcl at hch'
        unfold Up.Qo
        linarith
      have q1 : 0 ≤ Up.Qo (pot1 C a) (E1 C a) (fun y => 2 / b * Y y) x := by
        rw [Up.Qo_smul cY]; exact mul_nonneg hb2.le q0
      unfold Up.Qo at q1
      unfold Hcl
      linarith
    · filter_upwards [(hsup C hC G).2] with x hx hK
      have h := abs_le.1 (hx hK)
      have U0 := Up.Uprod_pos C x
      have s1 : (√a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith))
      have s2 := mul_le_of_le_one_left U0.le s1
      have h2 := hid C hC (fun _ => Ver.plain) p q hpq x
      rw [← hY] at h2
      have e : ∑ i : Fin n, betaO C a i Ver.plain (x i) = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      have l1 := Up.Lx_nonpos (C := C) ha0.le (hC p q hpq) x
      have l2 := Up.Lx_nonpos (C := C) ha0.le (hC q p (Ne.symm hpq)) x
      unfold Up.Lx at l1 l2
      have h3 : b * Uprod C x ≤ Y x := by
        refine le_trans (le_mul_of_one_le_right (mul_nonneg hb.le U0.le) ?_) (h2.1.trans h2.2)
        refine Real.one_le_exp ?_
        rw [e]; linarith
      have h4 : 2 * Uprod C x ≤ 2 / b * Y x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        linarith
      linarith [h.2]
  filter_upwards [main] with x hx
  refine hx.trans ?_
  have hlog : 1 ≤ Real.log a := by linarith [Nm.lg]
  have hl0 : 0 ≤ Real.log a := by linarith
  have pre : ∀ α : Fin n → Fin n, Ychan c C a (fun _ => Ver.plain) α x
      ≤ a ^ 15 * Real.exp (∑ i, (-‖x i - C i‖ + B * ‖x i - C i‖ / a) + 3 * B * Real.log a) := by
    intro α
    have hn3 : n ≤ 3 := by omega
    have hnw : nw α ≤ 3 := by
      unfold nw
      exact (Finset.card_filter_le _ _).trans (by simpa using hn3)
    have hm0 : 0 ≤ mm a := Real.rpow_nonneg ha0.le _
    have hma : mm a ≤ a := by linarith [Nm.ma]
    have hla : Real.log a ≤ a := Real.log_le_self ha0.le
    have base0 : 0 ≤ c.C8 * a * mm a * Real.log a :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ha0.le) hm0) hl0
    have base : c.C8 * a * mm a * Real.log a ≤ a ^ 4 := by
      have : c.C8 * a * mm a * Real.log a ≤ a * a * a * a :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right a8 ha0.le) hma hm0
          (mul_nonneg ha0.le ha0.le)) hla hl0 (mul_nonneg (mul_nonneg ha0.le ha0.le) ha0.le)
      exact this.trans (le_of_eq (by ring))
    have f1 : (c.C8 * a * mm a * Real.log a) ^ nw α ≤ a ^ 12 := by
      refine (pow_le_pow_left₀ base0 base _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ ha1 (by omega)
    have f2 : a ^ (nw α * (nw α - 1) / 2) ≤ a ^ 3 := by
      refine pow_le_pow_right₀ ha1 ?_
      have : nw α * (nw α - 1) ≤ 3 * 2 := Nat.mul_le_mul hnw (by omega)
      omega
    have f3 : ∏ i, Real.exp (if α i = i then logO c C a (nw α) i .plain (x i)
          else logQ c C a (nw α) (α i) .plain (x i))
        ≤ Real.exp (∑ i, (-‖x i - C i‖ + B * ‖x i - C i‖ / a) + 3 * B * Real.log a) := by
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      have each : ∀ i, (if α i = i then logO c C a (nw α) i .plain (x i)
          else logQ c C a (nw α) (α i) .plain (x i))
          ≤ (-‖x i - C i‖ + B * ‖x i - C i‖ / a) + B * Real.log a := by
        intro i
        have hk : nw α ≤ n := by
          unfold nw
          exact (Finset.card_filter_le _ _).trans (by simp)
        have AB : Af ≤ B := le_max_left _ _
        have up : ∀ r : ℝ, 0 ≤ r → Af * Real.log a + Af * r / a ≤ B * Real.log a + B * r / a := by
          intro r hr
          exact add_le_add (mul_le_mul_of_nonneg_right AB hl0)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right AB hr) ha0.le)
        split_ifs with h
        · have h1 := (hfac C hC (nw α) hk i .plain (x i)).1
          have e : betaO C a i Ver.plain (x i) = 0 := rfl
          have := up _ (norm_nonneg (x i - C i))
          linarith
        · have h1 := (hfac C hC (nw α) hk (α i) .plain (x i)).2
          have e : betaW C a (α i) Ver.plain (x i) = 0 := rfl
          have h2 := up _ (norm_nonneg (x i - C (α i)))
          have t1 := norm_sub_le_norm_sub_add_norm_sub (x i) (C (α i)) (C i)
          have t2 := norm_sub_le_norm_sub_add_norm_sub (x i) (C i) (C (α i))
          rw [hC (α i) i h] at t1
          rw [hC i (α i) (Ne.symm h)] at t2
          have s0 : 0 ≤ 1 - B / a := by rw [sub_nonneg, div_le_one ha0]; exact aB
          have key : -a - ‖x i - C (α i)‖ + B * ‖x i - C (α i)‖ / a
              ≤ -‖x i - C i‖ + B * ‖x i - C i‖ / a := by
            have m := mul_le_mul_of_nonneg_right
              (show ‖x i - C i‖ - a ≤ ‖x i - C (α i)‖ by linarith) s0
            have e1 : ∀ r : ℝ, r * (1 - B / a) = r - B * r / a := fun r => by ring
            have e2 : (‖x i - C i‖ - a) * (1 - B / a)
                = ‖x i - C i‖ - B * ‖x i - C i‖ / a - a + B := by
              field_simp
              ring
            rw [e2, e1] at m
            linarith
          linarith
      refine (Finset.sum_le_sum fun i _ => each i).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn3) (mul_nonneg B0 hl0)
    have e15 : a ^ 15 = a ^ 12 * a ^ 3 := by ring
    unfold Ychan
    rw [e15]
    exact mul_le_mul (mul_le_mul f1 f2 (pow_nonneg ha0.le _) (pow_nonneg ha0.le _)) f3
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg ha0.le _))
  have Ysum : Y x ≤ a ^ 16
      * Real.exp (∑ i, (-‖x i - C i‖ + B * ‖x i - C i‖ / a) + 3 * B * Real.log a) := by
    rw [hY]
    unfold Yfun
    refine (Finset.sum_le_sum fun α _ => pre α).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, show a ^ 16 = a * a ^ 15 by ring, mul_assoc a]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (pow_nonneg ha0.le _) (Real.exp_pos _).le)
    have : (Finset.univ : Finset (Fin n → Fin n)).card ≤ 27 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rcases hn with rfl | rfl <;> norm_num
    exact le_trans (by exact_mod_cast this) a27
  refine (mul_le_mul_of_nonneg_left Ysum hb2.le).trans ?_
  have e1 : 2 / b = Real.exp (Real.log (2 / b)) := (Real.exp_log hb2).symm
  have e2 : a ^ 16 = Real.exp (16 * Real.log a) := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log ha0]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have s : ∑ i, (-‖x i - C i‖ + B * ‖x i - C i‖ / a)
      ≤ ∑ i, (-‖x i - C i‖ + A * ‖x i - C i‖ / a) := by
    refine Finset.sum_le_sum fun i _ => add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) ha0.le)
    have := abs_nonneg (Real.log (2 / b))
    linarith
  have l : Real.log (2 / b) ≤ |Real.log (2 / b)| * Real.log a :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog)
  have e3 : A * Real.log a = |Real.log (2 / b)| * Real.log a + 16 * Real.log a
      + 3 * B * Real.log a := by rw [hA]; ring
  linarith

/-- Proposition 11. -/
theorem upper_bound (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) {C5 : ℝ}
    (h5 : MainOK n C5) : ∃ C4 T : ℝ, 0 ≤ C4 ∧ ∀ K, T ≤ K → ∀ᶠ a in atTop, ∀ C : Fin n → E3,
    Equi a C → ∀ G : Ground C a, ∀ p q, p ≠ q →
      ∀ᵐ x, G.φ x ≤ (1 + 2 / √a) * supF c C4 C5 K C a p q x := by
  obtain ⟨h1, h3, h8, hch⟩ := hc
  obtain ⟨h51, hmain⟩ := h5
  obtain ⟨b, hb, hid⟩ := chan_id_ge hn c h1 h3 h8
  obtain ⟨Af, hAf, hf⟩ := frep_size
  obtain ⟨Ag, hsup⟩ := ground_sup hn
  obtain ⟨Ad, hgap⟩ := form_gap hn
  obtain ⟨As, hsize⟩ := main_size hn C5 h51
  obtain ⟨At, hT⟩ := tau_size
  set MF : ℝ := 1000000 * (2 * Af ^ 2 * Real.exp 1) with hMF
  have MF0 : 0 ≤ MF := by positivity
  have C30 : 0 < c.C3 := by linarith
  set C4 := MF * 160 / (3 * c.C3 * b) with hC4
  have C40 : 0 ≤ C4 := div_nonneg (by linarith) (by positivity)
  refine ⟨C4, 30000, C40, fun K hK => ?_⟩
  have K1 : 1 ≤ K := by linarith
  filter_upwards [chan_nice hn c h1 h3 h8, hid, hsup, form_pos hn, hch, hgap,
    Up.ev_big At K C5, Up.ev_rpow (s := 1 / 6) (by norm_num) (1000 * Ad),
    main_smooth hn K1 C5, hmain K K1, hsize K K1 1 one_pos,
    Up.ev_rpow (s := 5 / 6) (by norm_num) (4 * MF / b),
    eventually_ge_atTop (3 * max As 0), Up.ev_log (s := 1 / 100) (by norm_num) 320000]
    with a hnice hid hsup hpos hch hgap Bg hAd hsm hmain hsize hbig haS hbigLam
  intro C hC G p q hpq
  have hK30 : (30000 : ℝ) ≤ K := hK
  have Nm := Bg.num
  have ha1 := Bg.one_le
  have ha0 := Bg.pos
  have hlog : 300 ≤ Real.log a := Nm.lg
  have hl0 : 0 ≤ Real.log a := by linarith
  have F : Up.Fix At K C5 a C p q := ⟨Bg, hT, hK30, hC, hpq, by linarith, hn⟩
  have hδ : |E1 C a + n / 2| ≤ A0 a / 1000 := by
    refine (hgap C hC).1.trans ?_
    have e : A0 a = a ^ (1 / 6 : ℝ) * a ^ (-(4 / 3) : ℝ) := by
      unfold A0
      rw [← Real.rpow_add ha0]; norm_num
    have w : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
    have := mul_le_mul_of_nonneg_right hAd w
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    linarith
  have A00 : 0 ≤ A0 a := Real.rpow_nonneg ha0.le _
  -- the channel functions
  have chan : ∀ v : Fin n → Ver n, Vok v → Up.Good C (Yfun c C a v) ∧ (∀ x, 0 < Yfun c C a v x) :=
      by
    intro v hv
    obtain ⟨Ypos, Ynice, Y2, Yd⟩ := hnice C hC v hv
    exact ⟨Up.good_of_nice Ynice Y2 Yd, Ypos⟩
  have Qch : ∀ v : Fin n → Ver n, Vok v → ∀ x, x ∉ sing C → x ∉ Ks C a →
      A0 a / 4 * Yfun c C a v x ≤ Up.Qo (pot1 C a) (E1 C a) (Yfun c C a v) x ∧
      ((∀ i, goodO C a i (x i)) →
        (∃ i j, j ≠ i ∧ a - mm a ≤ ‖x i - C i‖ ∧ ‖x i - C j‖ ≤ mm a) →
        3 * c.C3 / (80 * mm a) * Ychan c C a v id x ≤ Up.Qo (pot1 C a) (E1 C a) (Yfun c C a v) x)
            := by
    intro v hv x hx hK
    have h := hch C hC ((E1 C a) + n / 2) hδ v hv x hx hK
    have e : Hcl (pot1 C a) (Yfun c C a v) x - ((E1 C a) + n / 2 - n / 2) * Yfun c C a v x
        = Up.Qo (pot1 C a) (E1 C a) (Yfun c C a v) x := by
      unfold Hcl Up.Qo; ring
    rw [e] at h
    exact h
  have Ylow : ∀ v : Fin n → Ver n, ∀ x, b * Up.G0 C a p q x
      * Real.exp (∑ i, betaO C a i (v i) (x i)) ≤ Ychan c C a v id x
      ∧ Ychan c C a v id x ≤ Yfun c C a v x := by
    intro v x
    have h := hid C hC v p q hpq x
    refine ⟨le_trans (le_of_eq ?_) h.1, h.2⟩
    have ex : ∀ t u v : ℝ, Real.exp (t - u - v) = Real.exp (-u - v) * Real.exp t := by
      intro t u v
      rw [← Real.exp_add]; congr 1; ring
    unfold Up.G0 Up.Lx
    rw [ex]
    ring
  -- the main term
  have hsm' := hsm C hC p q hpq
  have gM : Up.Good C (Up.Mt C5 C a K p q) := Up.good_Mt F hsm'
  -- the barriers
  have k00 : 0 ≤ (C4 * √(mm a / a)) := mul_nonneg C40 (Real.sqrt_nonneg _)
  have k30 : 0 ≤ (a ^ (-c0 * K)) := Real.rpow_nonneg ha0.le _
  have k10 : 0 ≤ (a ^ (-c0 * K) * Real.exp (-c0 * a)) := mul_nonneg k30 (Real.exp_pos _).le
  have k20 : 0 ≤ (Real.exp (-c0 * Lam a / 4)) := (Real.exp_pos _).le
  have v0 : Vok (fun _ : Fin n => Ver.plain) := Up.vok_const
  have v1 : Vok (vfr p q) := Up.vok_vfr p q
  have v2 : Vok (vlat p q) := Up.vok_vlat hpq
  have v3 : Vok (vlat q p) := Up.vok_vlat (Ne.symm hpq)
  have g0 := (chan _ v0).1.const_mul (C4 * √(mm a / a))
  have g1 := (chan _ v1).1.const_mul (a ^ (-c0 * K) * Real.exp (-c0 * a))
  have g2 := ((chan _ v2).1.add (chan _ v3).1).const_mul (Real.exp (-c0 * Lam a / 4))
  have g3 := Up.good_sum ((Finset.univ.erase p).erase q) (f := fun i x => (a ^ (-c0 * K)) * Yfun c
      C a (vone i) x)
    fun i _ => (chan _ (Up.vok_vone i)).1.const_mul (a ^ (-c0 * K))
  have eS : (fun x => supF c C4 C5 K C a p q x) = fun x => (Up.Mt C5 C a K p q) x + (C4 * √(mm a /
      a)) * (Yfun c C a (fun _ : Fin n => Ver.plain)) x
      + ((a ^ (-c0 * K) * Real.exp (-c0 * a)) * (Yfun c C a (vfr p q)) x + (Real.exp (-c0 * Lam a
          / 4)) * ((Yfun c C a (vlat p q)) x + (Yfun c C a (vlat q p)) x) + ∑ i ∈
          ((Finset.univ.erase p).erase q), (a ^ (-c0 * K)) * Yfun c C a (vone i) x) := rfl
  have gS : Up.Good C (fun x => supF c C4 C5 K C a p q x) := by
    rw [eS]; exact (gM.add g0).add ((g1.add g2).add g3)
  have ht0 : 0 ≤ 2 / √a := div_nonneg zero_le_two (Real.sqrt_nonneg _)
  have gS' := gS.const_mul (1 + 2 / √a)
  have Φ0 : ∀ x, 0 ≤ (Up.Phm C5 C a p q) x := fun x => Up.Phm_nonneg x
  have S0 : ∀ x, (Up.Mt C5 C a K p q) x ≤ supF c C4 C5 K C a p q x := by
    intro x
    have e := congrFun eS x
    have a0 := mul_nonneg k00 ((chan _ v0).2 x).le
    have a1 := mul_nonneg k10 ((chan _ v1).2 x).le
    have a2 := mul_nonneg k20 (add_pos ((chan _ v2).2 x) ((chan _ v3).2 x)).le
    have a3 : 0 ≤ ∑ i ∈ ((Finset.univ.erase p).erase q), (a ^ (-c0 * K)) * Yfun c C a (vone i) x :=
      Finset.sum_nonneg fun i _ => mul_nonneg k30 ((chan _ (Up.vok_vone i)).2 x).le
    rw [e]; linarith
  have Spos : ∀ x, 0 ≤ supF c C4 C5 K C a p q x := fun x =>
    le_trans (mul_nonneg (Φ0 x) (Up.eta_unit C a K p q x).1) (S0 x)
  refine le_of_super G (g := 1 / 10) (by norm_num) (hpos C hC) (Up.nice_of_good gS') gS'.l2
    gS'.dl2 (fun x hs hKs => ?_) (fun x => mul_nonneg (by linarith) (Spos x)) ?_
  swap
  · -- on `K_s`
    filter_upwards [(hsup C hC G).2] with x hx hK
    have eta1 : eta C a K p q x = 1 := Up.eta_Ks F hK
    obtain ⟨_, ks, _⟩ := hsize C hC p q hpq x
    obtain ⟨Kc0, hh⟩ := ks hK
    have U0 := Up.Uprod_pos C x
    set u := max As 0 * a ^ (-3 : ℝ) with hu
    have w0 : 0 ≤ a ^ (-3 : ℝ) := Real.rpow_nonneg ha0.le _
    have u0 : 0 ≤ u := mul_nonneg (le_max_right _ _) w0
    have low : Uprod C x * (1 - u) ≤ (Up.Phm C5 C a p q) x := by
      refine mul_le_mul_of_nonneg_left ?_ U0.le
      have h1 : -u ≤ hfun C a p q x := by
        have := (abs_le.1 hh).1
        have := mul_le_mul_of_nonneg_right (le_max_left As 0) w0
        linarith
      have h2 := Real.add_one_le_exp (hfun C a p q x + Kcor C5 C a p q x)
      linarith
    set t := (√a)⁻¹ with ht
    have sa : 0 < √a := Real.sqrt_pos.2 ha0
    have t0 : 0 ≤ t := inv_nonneg.2 sa.le
    have t1 : t ≤ 1 := inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith))
    have key : 3 * u ≤ t := by
      have e3 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
        rw [Real.rpow_neg ha0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : √a ≤ a := by
        rw [Real.sqrt_le_left ha0.le]
        nlinarith
      rw [ht, inv_eq_one_div, le_div_iff₀ sa, hu, e3, ← mul_assoc, ← div_eq_mul_inv,
        div_mul_eq_mul_div, div_le_one (pow_pos ha0 3)]
      calc 3 * max As 0 * √a ≤ a * a := mul_le_mul haS hsq sa.le ha0.le
        _ ≤ a ^ 3 := by
          rw [show a ^ 3 = a * a * a by ring]
          exact le_mul_of_one_le_right (mul_nonneg ha0.le ha0.le) ha1
    have h := abs_le.1 (hx hK)
    have S1 : (Up.Phm C5 C a p q) x ≤ supF c C4 C5 K C a p q x := by
      have := S0 x
      simp only [Up.Mt, eta1, mul_one] at this
      exact this
    have e2 : 2 / √a = 2 * t := by rw [ht, div_eq_mul_inv]
    have fin : 1 + t ≤ (1 + 2 * t) * (1 - u) := by
      have := mul_le_mul_of_nonneg_left t1 u0
      nlinarith
    have := mul_le_mul_of_nonneg_left fin U0.le
    have := mul_le_mul_of_nonneg_left (low.trans S1) (by linarith : 0 ≤ 1 + 2 * t)
    rw [e2]
    nlinarith [h.2]
  · -- the supersolution off `K_s`
    have q0 : ∀ v, Vok v → 0 ≤ Up.Qo (pot1 C a) (E1 C a) (Yfun c C a v) x := fun v hv =>
      le_trans (mul_nonneg (by linarith) ((chan v hv).2 x).le) (Qch v hv x hs hKs).1
    have cY : ∀ v, Vok v → ContDiffAt ℝ 2 (Yfun c C a v) x := fun v hv =>
      (chan v hv).1.smooth x hs
    have cM := gM.smooth x hs
    have c1 := g1.smooth x hs
    have c2 := g2.smooth x hs
    have c3 : ∀ i ∈ ((Finset.univ.erase p).erase q), ContDiffAt ℝ 2 (fun x => (a ^ (-c0 * K)) *
        Yfun c C a (vone i) x) x := fun i _ =>
      contDiffAt_const.mul (cY _ (Up.vok_vone i))
    have eQ : Up.Qo (pot1 C a) (E1 C a) (fun x => supF c C4 C5 K C a p q x) x
        = Up.Qo (pot1 C a) (E1 C a) (Up.Mt C5 C a K p q) x + (C4 * √(mm a / a)) * Up.Qo (pot1 C a)
            (E1 C a) (Yfun c C a (fun _ : Fin n => Ver.plain)) x + ((a ^ (-c0 * K) * Real.exp (-c0
            * a)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (vfr p q)) x
          + (Real.exp (-c0 * Lam a / 4)) * (Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (vlat p q)) x +
              Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (vlat q p)) x)
          + ∑ i ∈ ((Finset.univ.erase p).erase q), (a ^ (-c0 * K)) * Up.Qo (pot1 C a) (E1 C a)
              (Yfun c C a (vone i)) x) := by
      have c0' := cY _ v0
      have cf := cY _ v1
      have cp := cY _ v2
      have cq := cY _ v3
      rw [eS, Up.Qo_add (cM.add (g0.smooth x hs)) ((c1.add c2).add (ContDiffAt.sum c3)),
        Up.Qo_add cM (g0.smooth x hs), Up.Qo_add (c1.add c2) (ContDiffAt.sum c3),
        Up.Qo_add c1 c2, Up.Qo_sum ((Finset.univ.erase p).erase q) c3, Up.Qo_smul c0', Up.Qo_smul
            cf,
        Up.Qo_smul (cp.add cq), Up.Qo_add cp cq]
      congr 2
      exact Finset.sum_congr rfl fun i _ => Up.Qo_smul (cY _ (Up.vok_vone i)) _
    have B00 : 0 ≤ ((C4 * √(mm a / a)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (fun _ : Fin n =>
        Ver.plain)) x) := mul_nonneg k00 (q0 _ v0)
    have B10 : 0 ≤ ((a ^ (-c0 * K) * Real.exp (-c0 * a)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a
        (vfr p q)) x) := mul_nonneg k10 (q0 _ v1)
    have B20 : 0 ≤ ((Real.exp (-c0 * Lam a / 4)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (vlat p
        q)) x) := mul_nonneg k20 (q0 _ v2)
    have B30 : 0 ≤ ((Real.exp (-c0 * Lam a / 4)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (vlat q
        p)) x) := mul_nonneg k20 (q0 _ v3)
    have B40 : ∀ i, 0 ≤ (a ^ (-c0 * K)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (vone i)) x := fun
        i =>
      mul_nonneg k30 (q0 _ (Up.vok_vone i))
    have cost : -(((C4 * √(mm a / a)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a (fun _ : Fin n =>
        Ver.plain)) x) + ((a ^ (-c0 * K) * Real.exp (-c0 * a)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c
        C a (vfr p q)) x) + ((Real.exp (-c0 * Lam a / 4)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a
        (vlat p q)) x) + ((Real.exp (-c0 * Lam a / 4)) * Up.Qo (pot1 C a) (E1 C a) (Yfun c C a
        (vlat q p)) x) + ∑ i ∈ ((Finset.univ.erase p).erase q), (a ^ (-c0 * K)) * Up.Qo (pot1 C a)
        (E1 C a) (Yfun c C a (vone i)) x)
        ≤ Up.Qo (pot1 C a) (E1 C a) (Up.Mt C5 C a K p q) x := by
      by_cases hx : x ∈ Up.Zs C a K p q
      swap
      · rw [Up.Qo_zero_of_eventually (Up.Mt_zero F x hx)]
        have := Finset.sum_nonneg fun i (_ : i ∈ ((Finset.univ.erase p).erase q)) => B40 i
        linarith
      have hK1 : ∀ y ∈ Df C a K p q, |Kcor C5 C a p q y| ≤ 1 := fun y hy =>
        (hsize C hC p q hpq y).1 hy
      obtain ⟨Φgen, Φnear⟩ := Up.Phm_le F hAf (fun ξ h => ⟨(hf ξ h).1, (hf ξ h).2.1⟩) hK1 hx
      have h1' := Up.Qo_Mt F (E := E1 C a) hδ hsm' (fun δ hd y hy h1 h2 =>
        (hmain C hC δ hd p q hpq y hy h1 h2).1) hx hs hKs
      have h2' := Up.pay F (c := c) (E := E1 C a) h3 hb MF0 hMF hC4 hbig hbigLam hx
        (fun v hv => Qch v hv x hs hKs) (fun v hv => (chan v hv).2 x) (fun v => Ylow v x)
        Φgen Φnear
      exact le_trans (neg_le_neg h2') h1'
    have fin : 0 ≤ Up.Qo (pot1 C a) (E1 C a) (fun x => supF c C4 C5 K C a p q x) x := by
      rw [eQ, mul_add]
      linarith
    have fin' : 0 ≤ Up.Qo (pot1 C a) (E1 C a) (fun y => (1 + 2 / √a) * supF c C4 C5 K C a p q y) x
        := by
      rw [Up.Qo_smul (gS.smooth x hs)]
      exact mul_nonneg (by linarith) fin
    unfold Up.Qo at fin'
    unfold Hcl
    linarith

end Results.Exchange
