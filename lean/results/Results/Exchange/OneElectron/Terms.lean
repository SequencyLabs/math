import Results.Exchange.OneElectron.Geometry

/-! Package B13, helpers: the bounds for one other nucleus and for the products of gradients. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

/-- Lemma 11(a): the bound for one other nucleus of a good electron. -/
theorem good_Lj {a r R d : ℝ} (hB : Big a) (hr : R0 a ≤ r) (t1 : a ≤ r + R) (t2 : r ≤ R + a)
    (t3 : R ≤ r + a) (hR0 : 0 < R) (hgood : R ≤ mm a → 1000 < R - r + a) (hd0 : 0 ≤ d)
    (hd2 : d ≤ 2) (hd : d = (R - r + a) / R * (1 - (R + r - a) / (2 * r))) :
    -(6 / a + 26 * (1 / (mm a ^ 2 + (r - a) ^ 2))
        + 14 * (if a - 2 * mm a ≤ r then 1 / (mm a + max (r - a) 0) else 0)
        - (if R ≤ mm a then 1 / (2 * R) else 0))
      + sig1 ((r - a + 2 * mm a) / mm a) / mm a * ell a (R - r + a) / 2
      ≤ Lj (1 / (1 + (R - r + a))) (1 / (1 + (R - r + a) + 8 * mm a))
          (sig ((r - a + 2 * mm a) / mm a)) (sig1 ((r - a + 2 * mm a) / mm a) / mm a)
          (sig2 ((r - a + 2 * mm a) / mm a) / mm a ^ 2) (ell a (R - r + a)) d R r := by
  have ha : (10 : ℝ) ^ 12 ≤ a := hB.a12
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hm : (10 : ℝ) ^ 12 ≤ mm a := hB.m12
  have hm0 : 0 < mm a := lt_of_lt_of_le (by positivity) hm
  have hma := hB.ma
  have hr1 : (10 : ℝ) ^ 5 ≤ r := hB.r0.trans hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  set m := mm a with hmdef
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = R - r + a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (R + r - a) / (2 * r) := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = 1 / (1 + ξ) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = 1 / (1 + ξ + 8 * m) := ⟨_, rfl⟩
  rw [← hξ, ← hXd, ← hYd]
  rw [← hξ, ← ht] at hd
  have hξ0 : 0 ≤ ξ := by linarith
  have h1ξ : 0 < 1 + ξ := by linarith
  have hX : X * (1 + ξ) = 1 := by rw [hXd]; exact one_div_mul_cancel h1ξ.ne'
  have hY : Y * (1 + ξ + 8 * m) = 1 := by
    rw [hYd]; exact one_div_mul_cancel (by positivity)
  have hX0 : 0 ≤ X := by rw [hXd]; exact one_div_nonneg.2 h1ξ.le
  have hX1 : X ≤ 1 := by rw [hXd, div_le_one h1ξ]; linarith
  have hY0 : 0 ≤ Y := by rw [hYd]; exact one_div_nonneg.2 (by positivity)
  have hYX : Y ≤ X := by rw [hXd, hYd]; exact one_div_le_one_div_of_le h1ξ (by linarith)
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have htR' : t ≤ R / r := by
    rw [ht, div_le_div_iff₀ (by positivity) hr0]
    have := mul_le_mul_of_nonneg_right (by linarith : R + r - a ≤ 2 * R) hr0.le
    linarith
  have hQ0 : 0 ≤ (if a - 2 * m ≤ r then 1 / (m + max (r - a) 0) else 0) := by
    split_ifs
    · exact one_div_nonneg.2 (by linarith [le_max_right (r - a) 0])
    · exact le_rfl
  have hP0 : 0 ≤ 1 / (m ^ 2 + (r - a) ^ 2) := by positivity
  have e4 : 4 / (m ^ 2 + (a - r) ^ 2) = 4 * (1 / (m ^ 2 + (r - a) ^ 2)) := by
    rw [mul_one_div, show (a - r) ^ 2 = (r - a) ^ 2 by ring]
  have e26 : 26 / (m ^ 2 + (a - r) ^ 2) = 26 * (1 / (m ^ 2 + (r - a) ^ 2)) := by
    rw [mul_one_div, show (a - r) ^ 2 = (r - a) ^ 2 by ring]
  have ea : 6 / a = 4 / a + 2 / a := by ring
  have h2a : 0 ≤ 2 / a := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (r - a + 2 * m) / m := ⟨_, rfl⟩
  rw [← hs]
  rcases le_or_gt s 0 with hs0 | hs0
  · -- far from the partner
    have hra : r ≤ a - 2 * m := by
      rw [hs, div_le_iff₀ hm0] at hs0; linarith
    have hc : clamp s = 0 := clamp_of_le hs0
    have z0 : sig s = 0 := sig_of_le hs0
    have z1 : sig1 s = 0 := by simp [sig1, hc]
    have z2 : sig2 s = 0 := by simp [sig2, hc]
    have hRm : ¬ R ≤ m := by intro h; linarith
    rw [z0, z1, z2, ite_eq_right hRm, zero_div, zero_div, zero_mul, zero_div]
    have hξR : R ≤ ξ := by linarith
    have htR : t / R ≤ 2 / a := by
      rcases le_total (a / 2) R with h | h
      · refine (div_le_div_of_nonneg_right ht1 hR0.le).trans ?_
        rw [div_le_div_iff₀ hR0 ha0]; linarith
      · have h1 : t / R ≤ 1 / r := by
          rw [div_le_iff₀ hR0]
          exact htR'.trans (le_of_eq (by ring))
        refine h1.trans ?_
        rw [div_le_div_iff₀ hr0 ha0]; linarith
    have hXr : X / r ≤ 2 / a := by
      rcases le_total (a / 2) r with h | h
      · refine (div_le_div_of_nonneg_right hX1 hr0.le).trans ?_
        rw [div_le_div_iff₀ hr0 ha0]; linarith
      · have h1 : X ≤ 2 / a := by
          rw [hXd, div_le_div_iff₀ h1ξ ha0]; linarith
        exact (div_le_self hX0 (le_trans (by norm_num) hr1)).trans h1
    have := Lj_A (Y := Y) (m := m) (ell a ξ) hX hξ0 hξR hd ht0 ht1 htR hm0 (by linarith : 2 * m ≤ R)
      (by linarith : a - r ≤ R) (by linarith : r ≤ a) ha0 hr0 hXr
    linarith
  rcases lt_or_ge s 1 with hs1 | hs1
  · -- transition zone
    have hra : r < a - m := by
      rw [hs, div_lt_one hm0] at hs1; linarith
    have hra' : a - 2 * m < r := by
      rw [hs] at hs0
      have := (div_pos_iff_of_pos_right hm0).1 hs0
      linarith
    have hRm : ¬ R ≤ m := by intro h; linarith
    have hmax : max (r - a) 0 = 0 := max_eq_right (by linarith)
    rw [ite_eq_right hRm, ite_eq_left hra'.le, hmax, add_zero]
    have hξR : R ≤ ξ := by linarith
    have htR : t / R ≤ 2 / a := by
      have h1 : t / R ≤ 1 / r := by
        rw [div_le_iff₀ hR0]
        exact htR'.trans (le_of_eq (by ring))
      refine h1.trans ?_
      rw [div_le_div_iff₀ hr0 ha0]; linarith
    have hl0 : 0 ≤ ell a ξ := by
      unfold ell
      exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (by linarith) h1ξ.le))
    have hl : ell a ξ ≤ Real.log (1 + 8 * m) := by
      unfold ell
      have h1 : 8 * mm a / (1 + ξ) ≤ 8 * m := div_le_self (by positivity) (by linarith)
      have h2 : 0 ≤ 8 * mm a / (1 + ξ) := div_nonneg (by positivity) h1ξ.le
      exact Real.log_le_log (by linarith) (by linarith)
    have b10 : 0 ≤ sig1 s / m := div_nonneg (sig1_mem s).1 hm0.le
    have b11 : sig1 s / m ≤ 2 / m := div_le_div_of_nonneg_right (sig1_mem s).2 hm0.le
    have b2 : |sig2 s / m ^ 2| ≤ 6 / m ^ 2 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg m)]
      exact div_le_div_of_nonneg_right (abs_sig2_le s) (sq_nonneg _)
    have := Lj_B (r := r) (R := R) (a := a) (m := m) hX hξ0 hξR hd hd0 hd2 ht0 ht1 htR hm
      (by linarith : m ≤ R) (by linarith : a - r ≤ R) (by linarith : r ≤ a) ha
      (by linarith : a / 2 ≤ r) hY0 hYX (sig_mem s).1 (sig_mem s).2 b10 b11 b2 hl0 hl hB.lg
    have h13 : (4 + 3 * Real.log (1 + 8 * m)) / m ^ 2 ≤ 14 * (1 / m) := by
      have h1 : 4 + 3 * Real.log (1 + 8 * m) ≤ 14 * m := by
        have := hB.lg
        rw [← hmdef] at this
        linarith
      rw [div_le_iff₀ (by positivity)]
      exact h1.trans (le_of_eq (by field_simp))
    linarith
  · -- beyond the partner
    have hra : a - m ≤ r := by
      rw [hs, le_div_iff₀ hm0] at hs1; linarith
    have hc : clamp s = 1 := clamp_of_ge hs1
    have z0 : sig s = 1 := sig_of_ge hs1
    have z1 : sig1 s = 0 := by simp [sig1, hc]
    have z2 : sig2 s = 0 := by simp [sig2, hc]
    rw [z0, z1, z2, zero_div, zero_div, zero_mul, zero_div,
      ite_eq_left (by linarith : a - 2 * m ≤ r), add_zero]
    have hr2 : a / 2 ≤ r := by linarith
    split_ifs with hRm
    · have h1000 : 1000 < ξ := by have := hgood hRm; linarith
      have ht100 : t ≤ 1 / 100 := by
        refine htR'.trans ?_
        rw [div_le_div_iff₀ hr0 (by norm_num)]; linarith
      have := Lj_D (R := R) (r := r) (a := a) (m := m) (ell a ξ) hX hY h1000.le
        (by linarith : ξ ≤ 2 * R) hd ht0 ht100 hm hRm hr2 ha
      rw [ite_eq_left (by linarith : a - 2 * m ≤ r)] at hQ0
      linarith
    · have hdξ : d ≤ ξ / R := by
        rw [hd]
        exact mul_le_of_le_one_right (div_nonneg hξ0 hR0.le) (by linarith)
      have := Lj_C (R := R) (r := r) (a := a) (m := m) (ell a ξ) hX hξ0 hd0 hdξ hm
        (le_of_not_ge hRm) (by linarith : r - a ≤ R) hr2 ha hY0 hYX
      have e14 : 14 / (m + max (r - a) 0) = 14 * (1 / (m + max (r - a) 0)) := by ring
      linarith

/-- Lemma 11(b): the product of the gradients of two other nuclei, for a good electron. -/
theorem pair_bound {a b1 lj lk Qj Qk Xj Xk dj dk : ℝ} {n wj wk : E3}
    (hn : ‖n‖ = 1) (ha : 0 < a) (hdj : ⟪n, wj - n⟫ = -dj) (hdk : ⟪n, wk - n⟫ = -dk)
    (hQj0 : 0 ≤ Qj) (hQk0 : 0 ≤ Qk) (hQj : Qj ≤ 2 * Xj) (hQk : Qk ≤ 2 * Xk)
    (h2 : |⟪wj - n, wk - n⟫| * (Xj * Xk) ≤ 32 / a) (hb : 0 ≤ b1) (hlj : 0 ≤ lj) (hlk : 0 ≤ lk)
    (hz : b1 ≠ 0 → Qj * dj ≤ 1 / 100 ∧ Qk * dk ≤ 1 / 100 ∧ b1 * lj ≤ 1 / 100) :
    ⟪gpsi Qj b1 lj n wj, gpsi Qk b1 lk n wk⟫ ≤ 128 / a + (b1 * lj + b1 * lk) / 8 := by
  have h1 : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hdj' : ⟪wj - n, n⟫ = -dj := by rw [real_inner_comm]; exact hdj
  have e : ⟪gpsi Qj b1 lj n wj, gpsi Qk b1 lk n wk⟫
      = Qj * Qk * ⟪wj - n, wk - n⟫ + Qj * dj * (b1 * lk) + Qk * dk * (b1 * lj)
        + (b1 * lj) * (b1 * lk) := by
    unfold gpsi
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1,
      hdj', hdk]
    ring
  have h3 : Qj * Qk * ⟪wj - n, wk - n⟫ ≤ 128 / a := by
    have h4 : Qj * Qk ≤ 4 * (Xj * Xk) := by
      have := mul_le_mul hQj hQk hQk0 (le_trans hQj0 hQj)
      linarith
    have h5 := mul_le_mul_of_nonneg_left (le_abs_self ⟪wj - n, wk - n⟫) (mul_nonneg hQj0 hQk0)
    have h6 := mul_le_mul_of_nonneg_right h4 (abs_nonneg ⟪wj - n, wk - n⟫)
    have e' : (128 : ℝ) / a = 4 * (32 / a) := by ring
    linarith
  have h7 : Qj * dj * (b1 * lk) + Qk * dk * (b1 * lj) + (b1 * lj) * (b1 * lk)
      ≤ (b1 * lj + b1 * lk) / 8 := by
    have p : 0 ≤ b1 * lj := mul_nonneg hb hlj
    have q : 0 ≤ b1 * lk := mul_nonneg hb hlk
    by_cases h : b1 = 0
    · simp [h]
    obtain ⟨z1, z2, z3⟩ := hz h
    have := mul_le_mul_of_nonneg_right z1 q
    have := mul_le_mul_of_nonneg_right z2 p
    have := mul_le_mul_of_nonneg_right z3 q
    linarith
  rw [e]; linarith

/-- The pole of the partner nucleus is paid by the gain of that nucleus or by `κ_l'`. -/
theorem pole_le {a r R X ξ : ℝ} (hm : 0 < mm a) (hR0 : 0 < R) (t1 : a ≤ r + R)
    (t2 : r ≤ R + a) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hX : X * (1 + ξ) = 1)
    (hgood : R ≤ mm a → 1000 < ξ) :
    c0 / R ≤ (if R ≤ mm a then 1 / (2 * R) else 0) + 2 * c0 / (mm a + |r - a|) ∧
      16 * c0 * (X / R)
        ≤ (if R ≤ mm a then 1 / (2 * R) else 0) + 32 * c0 / (mm a + |r - a|) := by
  have hc : c0 = 1 / 40000 := rfl
  have hc0 : (0 : ℝ) ≤ c0 := by norm_num [c0]
  have hden : 0 < mm a + |r - a| := by linarith [abs_nonneg (r - a)]
  split_ifs with h
  · have h1 : c0 / R ≤ 1 / (2 * R) := by
      rw [div_le_div_iff₀ hR0 (by positivity), hc]; linarith
    have h2 : 16 * c0 * (X / R) ≤ 1 / (2 * R) := by
      have h3 : X ≤ 1 / 1000 := by
        have := hgood h
        have h4 := mul_le_mul_of_nonneg_left (by linarith : (1000 : ℝ) ≤ 1 + ξ) hX0
        linarith
      rw [show 16 * c0 * (X / R) = 16 * c0 * X / R by ring,
        div_le_div_iff₀ hR0 (by positivity), hc]
      have := mul_le_mul_of_nonneg_right h3 hR0.le
      linarith
    have h5 : 0 ≤ 2 * c0 / (mm a + |r - a|) := div_nonneg (by linarith) hden.le
    have h6 : 0 ≤ 32 * c0 / (mm a + |r - a|) := div_nonneg (by linarith) hden.le
    exact ⟨by linarith, by linarith⟩
  · have h1 : |r - a| ≤ R := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : mm a + |r - a| ≤ 2 * R := by linarith
    have h3 : c0 / R ≤ 2 * c0 / (mm a + |r - a|) := by
      rw [div_le_div_iff₀ hR0 hden]
      exact (mul_le_mul_of_nonneg_left h2 hc0).trans (le_of_eq (by ring))
    have h4 : 16 * c0 * (X / R) ≤ 32 * c0 / (mm a + |r - a|) := by
      have h5 : X / R ≤ 1 / R := div_le_div_of_nonneg_right hX1 hR0.le
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 16 * c0)
      have e : 16 * c0 * (1 / R) = 16 * (c0 / R) := by ring
      have e' : 32 * c0 / (mm a + |r - a|) = 16 * (2 * c0 / (mm a + |r - a|)) := by ring
      linarith
    exact ⟨by linarith, by linarith⟩

/-- Young's inequality (6.9). -/
theorem young_bound {Q X d R : ℝ} {w e : E3} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 * X) (hd : 0 ≤ d)
    (hw : ‖w‖ ^ 2 = 2 * d) {p : ℝ} (he : ‖e‖ ^ 2 = 2 * p) (hXd : X * d ≤ 1 / R)
    (hX : 0 ≤ X) : -(Q * ⟪w, e⟫) ≤ p / 4 + 16 * (X / R) := by
  have h1 := sq_nonneg ‖e + (4 * Q) • w‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    he, hw, real_inner_comm w e] at h1
  have h2 : Q ^ 2 * d ≤ 4 * (X / R) := by
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ0 hQ 2) hd
    have h4 := mul_le_mul_of_nonneg_left hXd hX
    have e' : X * (1 / R) = X / R := by ring
    linarith
  linarith

/-- The bound for the factor of a nucleus next to a bad electron. -/
theorem bad_scalar {X Y d R r ξ : ℝ} (lg : ℝ) (hX : X * (1 + ξ) = 1) (hξ : 0 ≤ ξ)
    (hξR : ξ ≤ 2 * R) (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / 1000) (hYX : Y ≤ X) (hd0 : 0 ≤ d)
    (hd2 : d ≤ 2) (hR : 0 < R) (hr : 2 ≤ r) :
    -17 ≤ Lj X Y 1 0 0 lg d R r - c0 / R := by
  have hc : c0 = 1 / 40000 := rfl
  have hX0 : 0 ≤ X := hY0.trans hYX
  have hX1 : X ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + ξ) hX0
    linarith
  have hQ0 : 0 ≤ 2 * X - Y := by linarith
  have hQ2 : 2 * X - Y ≤ 2 := by linarith
  have h1 : -4 ≤ (2 * X - Y - 1 - c0) / R := by
    rw [le_div_iff₀ hR, hc]
    rcases le_or_gt 1 R with h | h
    · linarith
    · have h2 : 1 - ξ ≤ X := by
        have h3 := mul_le_mul_of_nonneg_right hX1 hξ
        linarith
      linarith
  have h4 : (2 * X - Y) * (1 / r) ≤ 1 := by
    have h5 : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hr
    have := mul_le_mul hQ2 h5 (one_div_nonneg.2 (by linarith)) zero_le_two
    linarith
  have h6 : (2 * X ^ 2 - Y ^ 2) * d ≤ 4 := by
    have h7 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
    have := mul_le_mul (by nlinarith : 2 * X ^ 2 - Y ^ 2 ≤ 2) hd2 hd0 zero_le_two
    linarith
  have h8 : (2 * X - Y) ^ 2 * d ≤ 8 := by
    have := mul_le_mul (pow_le_pow_left₀ hQ0 hQ2 2) hd2 hd0 (by positivity)
    linarith
  have h9 : 0 ≤ (2 * X - Y) * d := mul_nonneg hQ0 hd0
  have e : Lj X Y 1 0 0 lg d R r - c0 / R
      = (2 * X - Y) * d + (2 * X - Y - 1 - c0) / R - (2 * X - Y) * (1 / r)
        - (2 * X ^ 2 - Y ^ 2) * d - (2 * X - Y) ^ 2 * d := by
    unfold Lj; ring
  rw [e]; linarith

end Results.Exchange.OneE
