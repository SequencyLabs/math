import Results.Exchange.OneElectron.Regimes

/-! Package B13, helpers: Lemma 11 for a good electron with `r > 2 R_0`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

variable {n : ℕ}

/-- Lemma 11(a), (b), (e) for `r > 2 R_0`. -/
theorem good_far (c : Ch) (h1 : 1000 ≤ c.C1) (h3 : 1000 ≤ c.C3) {a : ℝ} (hL : Large c a)
    (hn : n = 2 ∨ n = 3) {C : Fin n → E3} (hC : Equi a C) {k : ℕ} (hk : k ≤ n) {i : Fin n}
    {v : Ver n} (hv : v ≠ .lat i) {y : E3} (hy : ∀ l, y ≠ C l) (hfar : 2 * R0 a < ‖y - C i‖)
    (hgood : goodO C a i y) :
    1 / 2 * slO c a k v (tau (R0 a) ‖y - C i‖) ≤ rho C (logO c C a k i v) y := by
  have hB := hL.big
  have ha : (10 : ℝ) ^ 12 ≤ a := hB.a12
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR : (10 : ℝ) ^ 5 ≤ R0 a := hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hR
  have hRa := hB.r0a
  have hm : (10 : ℝ) ^ 12 ≤ mm a := hB.m12
  have hm0 : 0 < mm a := lt_of_lt_of_le (by positivity) hm
  have hma := hB.ma
  have hyi := hy i
  have hr' : R0 a ≤ ‖y - C i‖ := by linarith
  obtain ⟨F, lK, hK, F0, F1, FL, hke, hex, s0, s1⟩ :=
    radial_part c (le_trans (by norm_num) h1) (le_trans (by norm_num) h3) hL hn hk v hyi hr'
  obtain ⟨hτ, hs, hu⟩ := hL.shift _ hr'
  have hA := A0_le (a := a) (le_trans (by norm_num) ha)
  have hC1a : 1000 / a ≤ c.C1 / a := div_le_div_of_nonneg_right h1 ha0.le
  have hklow := ke1_lower c (le_trans (by norm_num) h1) (le_trans (by norm_num) h3) hm0 hs
  have hkl := (kl1_lower hB hr' hτ hs hu).1
  set κ := slO c a k v (tau (R0 a) ‖y - C i‖) with hκ
  set τ := tau (R0 a) ‖y - C i‖ with hτd
  set J := Finset.univ.erase i with hJ
  set r := ‖y - C i‖ with hrd
  set n1 := nv (C i) y with hn1d
  set m := mm a with hmd
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hn1 : ‖n1‖ = 1 := norm_nv hyi
  obtain ⟨s, hsd⟩ : ∃ s, s = (r - a + 2 * m) / m := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sig s := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = sig1 s / m := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = sig2 s / m ^ 2 := ⟨_, rfl⟩
  have b10 : 0 ≤ b1 := by rw [hb1]; exact div_nonneg (sig1_mem s).1 hm0.le
  have b11 : b1 ≤ 2 / m := by rw [hb1]; exact div_le_div_of_nonneg_right (sig1_mem s).2 hm0.le
  have b00 : 0 ≤ b := by rw [hb]; exact (sig_mem s).1
  have b01 : b ≤ 1 := by rw [hb]; exact (sig_mem s).2
  let X : Fin n → ℝ := fun j => 1 / (1 + xij (C i) (C j) a y)
  let Y : Fin n → ℝ := fun j => 1 / (1 + xij (C i) (C j) a y + 8 * m)
  let lg : Fin n → ℝ := fun j => ell a (xij (C i) (C j) a y)
  let ν : Fin n → E3 := fun j => nv (C j) y
  let d : Fin n → ℝ := fun j => 1 - ⟪n1, ν j⟫
  let Q : Fin n → ℝ := fun j => X j + b * (X j - Y j)
  let g : Fin n → E3 := fun j => gpsi (Q j) b1 (lg j) n1 (ν j)
  let l : Fin n → ℝ := fun j => lpsi (X j) (Y j) b b1 b2 (lg j) (d j) ‖y - C j‖ r
  let G : Fin n → ℝ := fun j => if ‖y - C j‖ ≤ m then 1 / (2 * ‖y - C j‖) else 0
  have facts : ∀ j ∈ J, ‖ν j‖ = 1 ∧ 0 ≤ d j ∧ d j ≤ 2 ∧ 0 < ‖y - C j‖ ∧ 1 < ‖y - C j‖ ∧
      a ≤ r + ‖y - C j‖ ∧ r ≤ ‖y - C j‖ + a ∧ ‖y - C j‖ ≤ r + a ∧
      0 ≤ X j ∧ X j ≤ 1 ∧ X j * (1 + xij (C i) (C j) a y) = 1 ∧ 0 ≤ Y j ∧ Y j ≤ X j ∧
      X j * d j ≤ 1 / ‖y - C j‖ ∧ X j * d j ≤ 1 / 500 ∧ 0 ≤ lg j ∧
      b1 * lg j ≤ 1 / 1000 ∧ (‖y - C j‖ ≤ m → 1000 < xij (C i) (C j) a y) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    obtain ⟨d0, d2, de, t1, t2, t3⟩ := geo (hC i j hji.symm) hyi (hy j)
    rw [← hrd] at de t1 t2 t3
    have R0' : 0 < ‖y - C j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy j))
    have hxe : xij (C i) (C j) a y = ‖y - C j‖ - r + a := rfl
    have x0 : 0 ≤ xij (C i) (C j) a y := by rw [hxe]; linarith
    have x1 : 0 < 1 + xij (C i) (C j) a y := by linarith
    have hg : ‖y - C j‖ ≤ m → 1000 < xij (C i) (C j) a y := fun h => hgood j hji h
    have R1 : 1 < ‖y - C j‖ := by
      rcases le_or_gt ‖y - C j‖ m with h | h
      · have := hg h
        rw [hxe] at this
        linarith
      · linarith
    have X0 : 0 ≤ X j := one_div_nonneg.2 x1.le
    have X1 : X j ≤ 1 := by
      show 1 / (1 + xij (C i) (C j) a y) ≤ 1
      rw [div_le_one x1]; linarith
    have XX : X j * (1 + xij (C i) (C j) a y) = 1 := one_div_mul_cancel x1.ne'
    have Y0 : 0 ≤ Y j := one_div_nonneg.2 (by linarith)
    have YX : Y j ≤ X j := one_div_le_one_div_of_le x1 (by linarith)
    have Xd : X j * d j ≤ 1 / ‖y - C j‖ := by
      have hξX : X j * xij (C i) (C j) a y = 1 - X j := by linear_combination XX
      have e : X j * d j = (1 - X j) * (1 - (‖y - C j‖ + r - a) / (2 * r)) / ‖y - C j‖ := by
        show X j * (1 - ⟪nv (C i) y, nv (C j) y⟫) = _
        rw [de, ← hξX, hxe]; ring
      have t1' : (‖y - C j‖ + r - a) / (2 * r) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have t0' : 0 ≤ (‖y - C j‖ + r - a) / (2 * r) := div_nonneg (by linarith) (by positivity)
      rw [e]
      refine div_le_div_of_nonneg_right ?_ R0'.le
      exact (mul_le_mul (by linarith : 1 - X j ≤ 1) (by linarith : _ ≤ (1 : ℝ))
        (by linarith) zero_le_one).trans (mul_one 1).le
    have Xd' : X j * d j ≤ 1 / 500 := by
      rcases le_or_gt m ‖y - C j‖ with h | h
      · exact Xd.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
      · have h1000 := hg h.le
        have X3 : X j ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        exact (mul_le_mul X3 d2 d0 (by norm_num)).trans (by norm_num)
    have l0 : 0 ≤ lg j := by
      show 0 ≤ Real.log (1 + 8 * mm a / (1 + xij (C i) (C j) a y))
      exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (by positivity) x1.le))
    have lb : lg j ≤ m / 10 ^ 4 := by
      refine le_trans ?_ hB.lg
      show Real.log (1 + 8 * mm a / (1 + xij (C i) (C j) a y)) ≤ Real.log (1 + 8 * mm a)
      have h1 : 8 * mm a / (1 + xij (C i) (C j) a y) ≤ 8 * mm a :=
        div_le_self (by positivity) (by linarith)
      have h2 : 0 ≤ 8 * mm a / (1 + xij (C i) (C j) a y) := div_nonneg (by positivity) x1.le
      exact Real.log_le_log (by linarith) (by linarith)
    have bl : b1 * lg j ≤ 1 / 1000 := by
      have := mul_le_mul b11 lb l0 (by positivity)
      refine this.trans ?_
      rw [show 2 / m * (m / 10 ^ 4) = 2 / 10 ^ 4 by field_simp]
      norm_num
    exact ⟨norm_nv (hy j), d0, d2, R0', R1, t1, t2, t3, X0, X1, XX, Y0, YX, Xd, Xd', l0, bl, hg⟩
  have hjet : ∀ j ∈ J, Jet (fj (C i) (C j) a) y (g j) (l j) := by
    intro j hj
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨-, -, -, -, R1, -⟩ := facts j hj
    have := jet_fj_far (a := a) (X := X j) (Y := Y j) (b := b) (b1 := b1) (b2 := b2) (lg := lg j)
      ha0 hm0 hR0 (hC i j hji) hyi (hy j) hfar rfl rfl (by rw [hb, hsd])
      (by rw [hb1, hsd]) (by rw [hb2, hsd]) rfl
    have c1 : cusp1 ‖y - C j‖ = 0 := by simp [cusp1, not_le.2 R1]
    have c2 : cusp2 ‖y - C j‖ = 0 := by simp [cusp2, not_le.2 R1]
    refine this.of_eq ?_ ?_
    · rw [c1, zero_smul, sub_zero]
    · rw [c2, c1, mul_zero, zero_div, add_zero, sub_zero]
  obtain ⟨P, hP⟩ : ∃ P, P = 1 / (m ^ 2 + (r - a) ^ 2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (if a - 2 * m ≤ r then 1 / (m + max (r - a) 0) else 0) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have W0 : 0 ≤ W := by
    rw [hW]; split_ifs
    · exact one_div_nonneg.2 (by linarith [le_max_right (r - a) 0])
    · exact le_rfl
  have G0 : ∀ j, 0 ≤ G j := fun j => by
    show 0 ≤ (if ‖y - C j‖ ≤ m then 1 / (2 * ‖y - C j‖) else 0)
    split_ifs
    · exact one_div_nonneg.2 (mul_nonneg zero_le_two (norm_nonneg _))
    · exact le_rfl
  have hF4 : F ≤ 1 / 4 := by
    have := hB.a0
    linarith
  have hc : c0 = 1 / 40000 := rfl
  have hden : 0 < m + |r - a| := by linarith [abs_nonneg (r - a)]
  -- the lateral term
  obtain ⟨gV, lV, hV, Lv, hLv, LV⟩ : ∃ gV : E3, ∃ lV : ℝ, Jet (Vt C a i v) y gV lV ∧
      ∃ Lv : ℝ, Lv ≤ ex1 a v τ / 5 ∧ -(∑ j ∈ J, G j) - Lv
        ≤ Lq n1 gV lV - ∑ j ∈ J, ⟪g j, gV⟫ - ⟪F • n1, gV⟫ := by
    have hsum : 0 ≤ ∑ j ∈ J, G j := Finset.sum_nonneg fun j _ => G0 j
    have zero : Jet (fun _ : E3 => (0 : ℝ)) y 0 0 ∧
        Lq n1 0 0 - ∑ j ∈ J, ⟪g j, (0 : E3)⟫ - ⟪F • n1, (0 : E3)⟫ = 0 :=
      ⟨jet_const 0 y, by simp [Lq]⟩
    cases v with
    | plain =>
      refine ⟨0, 0, zero.1, 0, div_nonneg hex (by norm_num), ?_⟩
      rw [zero.2]; linarith
    | front =>
      refine ⟨0, 0, zero.1, 0, div_nonneg hex (by norm_num), ?_⟩
      rw [zero.2]; linarith
    | lat j0 =>
      have hji : j0 ≠ i := fun h => hv (by rw [h])
      have hjJ : j0 ∈ J := Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩
      obtain ⟨hν, d0, d2, R0', -, t1, t2, -, X0, X1, XX, -, -, -, -, l0, bl, hg⟩ :=
        facts j0 hjJ
      refine ⟨c0 • (n1 + ν j0), c0 * (2 / r + 2 / ‖y - C j0‖),
        jet_V_far hR0 hyi (hy j0) hfar, c0 / r + 34 * c0 / (m + |r - a|), ?_, ?_⟩
      · change _ ≤ kl1 a τ / 5
        have e : 500 * c0 * (1 / (2 * r) + 10 / (11 * (m + |r - a|))) / 5
            = 50 * (c0 / r) + 1000 / 11 * (c0 / (m + |r - a|)) := by
          field_simp; ring
        have e' : 34 * c0 / (m + |r - a|) = 34 * (c0 / (m + |r - a|)) := by ring
        have p1 : 0 ≤ c0 / r := div_nonneg (by rw [hc]; norm_num) hr0.le
        have p2 : 0 ≤ c0 / (m + |r - a|) := div_nonneg (by rw [hc]; norm_num) hden.le
        linarith
      obtain ⟨p, hp⟩ : ∃ p, p = 2 - d j0 := ⟨_, rfl⟩
      have p0 : 0 ≤ p := by linarith
      obtain ⟨u1, u2, u3, u4, u5⟩ := unit_facts hn1 hν
      have u3' : ⟪n1, n1 + ν j0⟫ = p := by rw [u3, hp]
      have u4' : ‖n1 + ν j0‖ ^ 2 = 2 * p := by rw [u4, hp]
      have hcross : ∀ j ∈ J, ⟪g j, c0 • (n1 + ν j0)⟫
          = c0 * (-(Q j * ⟪ν j - n1, n1 + ν j0⟫) + b1 * lg j * p) := by
        intro j _
        show ⟪gpsi (Q j) b1 (lg j) n1 (ν j), c0 • (n1 + ν j0)⟫ = _
        unfold gpsi
        rw [real_inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          u3']
        ring
      have h0 : ⟪g j0, c0 • (n1 + ν j0)⟫ = c0 * (b1 * lg j0 * p) := by
        rw [hcross j0 hjJ, u5, mul_zero, neg_zero, zero_add]
      have hk : ∀ j ∈ J.erase j0, ⟪g j, c0 • (n1 + ν j0)⟫
          ≤ c0 * (p / 4 + p / 1000) + G j + 32 * c0 / (m + |r - a|) := by
        intro j hj
        have hjJ' := Finset.mem_of_mem_erase hj
        obtain ⟨hν', d0', d2', R0'', -, t1', t2', -, X0', X1', XX', Y0', YX', Xd', -, l0', bl',
          hg'⟩ := facts j hjJ'
        have Q0 : 0 ≤ Q j := add_nonneg X0' (mul_nonneg b00 (by linarith))
        have Q2 : Q j ≤ 2 * X j := by
          have := mul_le_mul b01 (by linarith : X j - Y j ≤ X j) (by linarith) zero_le_one
          show X j + b * (X j - Y j) ≤ _
          linarith
        have hy' := young_bound (e := n1 + ν j0) (w := ν j - n1) Q0 Q2 d0'
          (unit_facts hn1 hν').1 u4' Xd' X0'
        have hpole := (pole_le (a := a) (r := r) hm0 R0'' t1' t2' X0' X1' XX' hg').2
        have h6 : b1 * lg j * p ≤ p / 1000 := by
          have := mul_le_mul_of_nonneg_right bl' p0
          linarith
        rw [hcross j hjJ']
        have h7 := mul_le_mul_of_nonneg_left (add_le_add hy' h6)
          (by rw [hc]; norm_num : (0 : ℝ) ≤ c0)
        have e : c0 * (p / 4 + 16 * (X j / ‖y - C j‖) + p / 1000)
            = c0 * (p / 4 + p / 1000) + 16 * c0 * (X j / ‖y - C j‖) := by ring
        refine h7.trans (e.le.trans ?_)
        rw [add_assoc]
        exact add_le_add le_rfl hpole
      have hsumV : ∑ j ∈ J, ⟪g j, c0 • (n1 + ν j0)⟫
          ≤ c0 * (b1 * lg j0 * p) + c0 * (p / 4 + p / 1000)
            + ∑ j ∈ J.erase j0, G j + 32 * c0 / (m + |r - a|) := by
        rw [← Finset.add_sum_erase J _ hjJ, h0]
        have hcard : (J.erase j0).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hjJ, hJ, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hB0 : 0 ≤ c0 * (p / 4 + p / 1000) + 32 * c0 / (m + |r - a|) :=
          add_nonneg (mul_nonneg (by rw [hc]; norm_num) (by linarith))
            (div_nonneg (by rw [hc]; norm_num) hden.le)
        have h8 : ∑ j ∈ J.erase j0, ⟪g j, c0 • (n1 + ν j0)⟫
            ≤ ∑ j ∈ J.erase j0, G j
              + (c0 * (p / 4 + p / 1000) + 32 * c0 / (m + |r - a|)) := by
          have h9 : ∑ j ∈ J.erase j0, ⟪g j, c0 • (n1 + ν j0)⟫
              ≤ ∑ j ∈ J.erase j0,
                (G j + (c0 * (p / 4 + p / 1000) + 32 * c0 / (m + |r - a|))) :=
            Finset.sum_le_sum fun j hj => (hk j hj).trans (le_of_eq (by ring))
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h9
          have h10 := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hcard : ((J.erase j0).card : ℝ) ≤ 1) hB0
          linarith
        linarith
      have hGs : ∑ j ∈ J, G j = G j0 + ∑ j ∈ J.erase j0, G j :=
        (Finset.add_sum_erase J _ hjJ).symm
      have hpole := (pole_le (a := a) (r := r) hm0 R0' t1 t2 X0 X1 XX hg).1
      have hK' : ⟪F • n1, c0 • (n1 + ν j0)⟫ = c0 * (F * p) := by
        rw [real_inner_smul_left, real_inner_smul_right, u3']; ring
      rw [lq_lateral hn1 hν, hK', hGs]
      have hp' : 2 - (1 - ⟪n1, ν j0⟫) = p := by rw [hp]
      rw [hp']
      have hcoef : 0 ≤ c0 * p * (1 - c0 - b1 * lg j0 - 1 / 4 - 1 / 1000 - F) :=
        mul_nonneg (mul_nonneg (by rw [hc]; norm_num) p0) (by rw [hc]; linarith)
      have e2 : 2 * c0 / (m + |r - a|) + 32 * c0 / (m + |r - a|)
          = 34 * c0 / (m + |r - a|) := by ring
      change c0 / ‖y - C j0‖ ≤ G j0 + 2 * c0 / (m + |r - a|) at hpole
      linarith
  have hmain := rho_lower c (k := k) (v := v) hy hn g l (F • n1) gV lK lV hjet hK hV
    (fun j => 6 / a + 26 * P + 14 * W - G j) (fun j => b1 * lg j) (fun _ => F / 250)
    (128 / a) (by positivity)
    (fun j hj => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, -⟩ := facts j hj
      exact mul_nonneg b10 l0)
    (fun j hj => by
      obtain ⟨hν, d0, d2, R0', R1, t1, t2, t3, -, -, -, -, -, -, -, -, -, hg⟩ := facts j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      obtain ⟨-, -, de, -⟩ := geo (hC i j hji.symm) hyi (hy j)
      have h := good_Lj (a := a) (r := r) (R := ‖y - C j‖) (d := d j) hB hr' t1 t2 t3 R0' hg
        d0 d2 de
      rw [← hmd, ← hsd, ← hb, ← hb1, ← hb2, ← hP, ← hW] at h
      have hpsi := Lq_psi hn1 hν (X j) (Y j) b b1 b2 (lg j) ‖y - C j‖ r
      rw [show nv (C i) y = n1 from rfl]
      show _ ≤ Lq n1 (gpsi (Q j) b1 (lg j) n1 (ν j))
        (lpsi (X j) (Y j) b b1 b2 (lg j) (d j) ‖y - C j‖ r) - 1 / ‖y - C j‖
      exact h.trans (le_of_eq hpsi.symm))
    (fun j hj j' hj' hne => by
      obtain ⟨hν, d0, d2, R0', -, t1, t2, -, X0, X1, XX, Y0, YX, -, -, l0, bl, -⟩ := facts j hj
      obtain ⟨hν', d0', d2', R0'', -, t1', t2', -, X0', X1', XX', Y0', YX', -, -, l0', bl', -⟩ :=
        facts j' hj'
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hji' : j' ≠ i := Finset.ne_of_mem_erase hj'
      have h2 := (attr_two (y := y) ha0 (hC i j hji.symm) (hC i j' hji'.symm) (hC j j' hne) hyi
        (hy j) (hy j')).2
      rw [(jet_xij a hyi (hy j)).gradient_eq, (jet_xij a hyi (hy j')).gradient_eq] at h2
      have h2' : |⟪ν j - n1, ν j' - n1⟫| * (X j * X j') ≤ 32 / a := by
        refine le_trans (le_of_eq ?_) h2
        show |⟪ν j - n1, ν j' - n1⟫| * (1 / _ * (1 / _)) = _
        rw [div_mul_div_comm, one_mul, mul_one_div]
      have Qb : ∀ j : Fin n, 0 ≤ Y j → Y j ≤ X j → 0 ≤ Q j ∧ Q j ≤ 2 * X j := by
        intro j y0 yx
        refine ⟨add_nonneg (y0.trans yx) (mul_nonneg b00 (by linarith)), ?_⟩
        have := mul_le_mul b01 (by linarith : X j - Y j ≤ X j) (by linarith) zero_le_one
        show X j + b * (X j - Y j) ≤ _
        linarith
      refine pair_bound hn1 ha0 (unit_facts hn1 hν).2.1 (unit_facts hn1 hν').2.1 (Qb j Y0 YX).1
        (Qb j' Y0' YX').1 (Qb j Y0 YX).2 (Qb j' Y0' YX').2 h2' b10 l0 l0' fun hz => ?_
      have hsz : sig1 s ≠ 0 := fun h => hz (by rw [hb1, h, zero_div])
      have hs1 : s < 1 := by
        by_contra h
        exact hsz (by simp [sig1, clamp_of_ge (not_lt.1 h)])
      have hra : r < a - m := by
        rw [hsd, div_lt_one hm0] at hs1; linarith
      have Qd : ∀ j : Fin n, a ≤ r + ‖y - C j‖ → 0 ≤ Y j → Y j ≤ X j → 0 ≤ d j → d j ≤ 2 →
          Q j * d j ≤ 1 / 100 := by
        intro j t y0 yx d0 d2
        have X3 : X j ≤ 1 / 1000 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : xij (C i) (C j) a y = ‖y - C j‖ - r + a := rfl
          linarith
        exact (mul_le_mul ((Qb j y0 yx).2.trans (by linarith : 2 * X j ≤ 2 / 1000)) d2 d0
          (by norm_num)).trans (by norm_num)
      exact ⟨Qd j t1 Y0 YX d0 d2, Qd j' t1' Y0' YX' d0' d2', bl.trans (by norm_num)⟩)
    (fun j hj => by
      obtain ⟨hν, d0, d2, -, -, -, -, -, X0, -, -, Y0, YX, -, Xd, l0, -⟩ := facts j hj
      have Q2 : Q j ≤ 2 * X j := by
        have := mul_le_mul b01 (by linarith : X j - Y j ≤ X j) (by linarith) zero_le_one
        show X j + b * (X j - Y j) ≤ _
        linarith
      have Qd : Q j * d j ≤ 1 / 250 := by
        have := mul_le_mul_of_nonneg_right Q2 d0
        linarith
      have e : ⟪g j, F • n1⟫ = F * (Q j * d j + b1 * lg j) := by
        have h1' : ⟪n1, n1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
        have u2 : ⟪ν j - n1, n1⟫ = -d j := by
          rw [real_inner_comm]; exact (unit_facts hn1 hν).2.1
        show ⟪gpsi (Q j) b1 (lg j) n1 (ν j), F • n1⟫ = _
        unfold gpsi
        rw [real_inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          h1', u2]
        ring
      rw [e]
      have h4 := mul_le_mul_of_nonneg_left Qd F0
      have h5 := mul_le_mul_of_nonneg_right hF4 (mul_nonneg b10 l0)
      linarith)
  rw [← hJ, ← hn1d] at hmain
  obtain ⟨M, hM⟩ : ∃ M, M = 6 / a + 26 * P + 14 * W + F / 250 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    have : 0 ≤ 6 / a := div_nonneg (by norm_num) ha0.le
    rw [hM]; linarith
  have q1 : ∑ j ∈ J, (6 / a + 26 * P + 14 * W - G j + F / 250)
      = ∑ j ∈ J, M - ∑ j ∈ J, G j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hM]; ring
  have q2 : ∑ j ∈ J, M ≤ 2 * M := sum_le_two hn i M0 fun _ _ => le_rfl
  have e1 : (6 : ℝ) / a = 6 * (1 / a) := by ring
  have e2 : (128 : ℝ) / a = 128 * (1 / a) := by ring
  have e3 : (1000 : ℝ) / a = 1000 * (1 / a) := by ring
  have h9 : 0 ≤ 1 / a := one_div_nonneg.2 ha0.le
  have klow : c.C1 / a + 500 * P + 250 * W ≤ ke1 c a τ := by
    rw [← hW] at hklow
    have h4 : 500 * P ≤ c.C3 / 2 / (m ^ 2 + (r - a) ^ 2) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (500 : ℝ) ≤ c.C3 / 2) P0
      refine this.trans (le_of_eq ?_)
      rw [hP]; ring
    have h5 : 250 * W ≤ c.C3 / 4 * W := mul_le_mul_of_nonneg_right (by linarith) W0
    linarith
  linarith

end Results.Exchange.OneE
