import Results.Exchange.OneElectron.Slope

/-! Package B13, helpers: the inequalities between numbers for one other nucleus (Lemma 11(a)). -/

set_option autoImplicit false

noncomputable section

namespace Results.Exchange.OneE

/-- The residual of the factor of one other nucleus, with `X = 1/(1+ξ)`, `Y = 1/(1+ξ+8m)`,
`b = b_e`, `b1 = b_e'`, `b2 = b_e''`, `lg = ell`, `d = 1 - cos γ`. -/
def Lj (X Y b b1 b2 lg d R r : ℝ) : ℝ :=
  (X + b * (X - Y)) * d + b1 * lg + (X + b * (X - Y)) * (1 / R - 1 / r) - 1 / R
    - (X ^ 2 + b * (X ^ 2 - Y ^ 2)) * d - lg * b2 / 2 - lg * b1 / r - b1 * (X - Y) * d
    - (X + b * (X - Y)) ^ 2 * d - (X + b * (X - Y)) * b1 * lg * d - b1 ^ 2 * lg ^ 2 / 2

/-- Far from the other nucleus `b_e = 0`: the exact formula (4.4). -/
theorem Lj_A {X Y d R r a m ξ t : ℝ} (lg : ℝ) (hX : X * (1 + ξ) = 1) (hξ : 0 ≤ ξ) (hξR : R ≤ ξ)
    (hd : d = ξ / R * (1 - t)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htR : t / R ≤ 2 / a)
    (hm : 0 < m) (hR : 2 * m ≤ R) (hRa : a - r ≤ R) (hra : r ≤ a) (ha : 0 < a) (hr : 0 < r)
    (hXr : X / r ≤ 2 / a) :
    -(4 / a) - 4 / (m ^ 2 + (a - r) ^ 2) ≤ Lj X Y 0 0 0 lg d R r := by
  have hR0 : 0 < R := by linarith
  have hX0 : 0 < X := pos_of_mul_pos_left (by rw [hX]; exact one_pos) (by linarith)
  have hX1 : X ≤ 1 := by nlinarith
  have hXR : X ≤ 1 / R := by
    rw [le_div_iff₀ hR0]; nlinarith
  have e : Lj X Y 0 0 0 lg d R r
      = -((1 - X) * (2 * X * (1 - t) + t) / R) - X / r := by
    have hξX : X * ξ = 1 - X := by linear_combination hX
    have hXd : X * d = (1 - X) * (1 - t) / R := by
      rw [hd, ← hξX]; ring
    have e1 : Lj X Y 0 0 0 lg d R r
        = X * d * (1 - 2 * X) - (1 - X) / R - X / r := by unfold Lj; ring
    rw [e1, hXd]; ring
  have h1 : (1 - X) * (2 * X * (1 - t) + t) / R ≤ 2 * (X / R) + t / R := by
    have : (1 - X) * (2 * X * (1 - t) + t) ≤ 2 * X + t := by
      have h2 : (1 - X) * (2 * X * (1 - t) + t) ≤ 1 * (2 * X * (1 - t) + t) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (add_nonneg (mul_nonneg (by linarith) (by linarith)) ht0)
      nlinarith [mul_nonneg hX0.le ht0]
    calc _ ≤ (2 * X + t) / R := by gcongr
      _ = _ := by ring
  have h3 : X / R ≤ 1 / R ^ 2 := by
    calc X / R ≤ 1 / R / R := by gcongr
      _ = _ := by ring
  have h4 : 2 * (1 / R ^ 2) ≤ 4 / (m ^ 2 + (a - r) ^ 2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (a - r) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hRa 2
    have h6 : m ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hm.le (by linarith) 2
    linarith
  have h7 : 4 / a = 2 / a + 2 / a := by ring
  rw [e]; linarith

/-- The transition zone `a - 2m ≤ r ≤ a - m`. -/
theorem Lj_B {X Y b b1 b2 lg d R r a m ξ t Lm : ℝ} (hX : X * (1 + ξ) = 1) (hξ : 0 ≤ ξ)
    (hξR : R ≤ ξ) (hd : d = ξ / R * (1 - t)) (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (htR : t / R ≤ 2 / a) (hm : (10 : ℝ) ^ 12 ≤ m) (hR : m ≤ R)
    (hRa : a - r ≤ R) (hra : r ≤ a) (ha : (10 : ℝ) ^ 12 ≤ a) (hr : a / 2 ≤ r)
    (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h10 : 0 ≤ b1) (h11 : b1 ≤ 2 / m)
    (h2 : |b2| ≤ 6 / m ^ 2) (hl0 : 0 ≤ lg) (hl : lg ≤ Lm) (hLm : Lm ≤ m / 10 ^ 4) :
    -(6 / a) - 26 / (m ^ 2 + (a - r) ^ 2) - (4 + 3 * Lm) / m ^ 2 + b1 * lg / 2
      ≤ Lj X Y b b1 b2 lg d R r := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR0 : 0 < R := lt_of_lt_of_le hm0 hR
  have hr0 : 0 < r := by linarith
  have hX0 : 0 < X := pos_of_mul_pos_left (by rw [hX]; exact one_pos) (by linarith)
  have hX1 : X ≤ 1 := by nlinarith
  have hXR : X ≤ 1 / R := by
    rw [le_div_iff₀ hR0]; nlinarith
  have hXm : X ≤ 1 / m := hXR.trans (one_div_le_one_div_of_le hm0 hR)
  have hm' : 1 / m ≤ 1 / 10 ^ 12 := one_div_le_one_div_of_le (by positivity) hm
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = X + b * (X - Y) := ⟨_, rfl⟩
  have hQX : X ≤ Q := by
    rw [hQ]; exact le_add_of_nonneg_right (mul_nonneg hb0 (by linarith))
  have hQ2 : Q ≤ 2 * X := by
    have : b * (X - Y) ≤ 1 * X := mul_le_mul hb1 (by linarith) (by linarith) zero_le_one
    rw [hQ]; linarith
  have hQ0 : 0 ≤ Q := hX0.le.trans hQX
  have h1 : -(X / R) - t / R ≤ Q * d - 1 / R := by
    have hξX : X * ξ = 1 - X := by linear_combination hX
    have hXd : X * d = (1 - X) * (1 - t) / R := by
      rw [hd, ← hξX]; ring
    have h3 : X * d ≤ Q * d := mul_le_mul_of_nonneg_right hQX hd0
    have h4 : -(X / R) - t / R ≤ X * d - 1 / R := by
      rw [hXd, show -(X / R) - t / R = (-X - t) / R by ring,
        show (1 - X) * (1 - t) / R - 1 / R = ((1 - X) * (1 - t) - 1) / R by ring]
      refine div_le_div_of_nonneg_right ?_ hR0.le
      nlinarith [mul_nonneg hX0.le ht0]
    linarith
  have h3 : X / R ≤ 1 / R ^ 2 := by
    calc X / R ≤ 1 / R / R := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ Q * (1 / R) := mul_nonneg hQ0 (one_div_nonneg.2 hR0.le)
  have h5 : Q * (1 / r) ≤ 4 / a := by
    have h6 : 1 / r ≤ 2 / a := by
      rw [div_le_div_iff₀ hr0 ha0]; linarith
    have := mul_le_mul (hQ2.trans (by linarith : 2 * X ≤ 2)) h6 (one_div_nonneg.2 hr0.le)
      zero_le_two
    exact this.trans (le_of_eq (by ring))
  have h6 : (X ^ 2 + b * (X ^ 2 - Y ^ 2)) * d ≤ 4 * X ^ 2 := by
    have h7 : 0 ≤ X ^ 2 - Y ^ 2 := by nlinarith
    have h8 : b * (X ^ 2 - Y ^ 2) ≤ 1 * X ^ 2 :=
      mul_le_mul hb1 (by nlinarith) h7 zero_le_one
    have := mul_le_mul (by linarith : X ^ 2 + b * (X ^ 2 - Y ^ 2) ≤ 2 * X ^ 2) hd2 hd0
      (by positivity)
    linarith
  have h7 : Q ^ 2 * d ≤ 8 * X ^ 2 := by
    have := mul_le_mul (pow_le_pow_left₀ hQ0 hQ2 2) hd2 hd0 (sq_nonneg _)
    nlinarith
  have h8 : b1 * (X - Y) * d ≤ 4 / m ^ 2 := by
    have h9 : b1 * (X - Y) ≤ 2 / m * (1 / m) :=
      mul_le_mul h11 (by linarith) (by linarith) (by positivity)
    have := mul_le_mul h9 hd2 hd0 (by positivity)
    exact this.trans (le_of_eq (by ring))
  have h9 : lg * b2 / 2 ≤ 3 * Lm / m ^ 2 := by
    have h12 : lg * b2 ≤ Lm * (6 / m ^ 2) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hl0).trans
        (mul_le_mul hl h2 (abs_nonneg _) (hl0.trans hl))
    have e : Lm * (6 / m ^ 2) = 2 * (3 * Lm / m ^ 2) := by ring
    linarith
  have h13 : Q * d + 1 / r + b1 * lg / 2 ≤ 1 / 2 := by
    have h14 : Q * d ≤ 4 / 10 ^ 12 := by
      have := mul_le_mul (hQ2.trans (by linarith : 2 * X ≤ 2 / 10 ^ 12)) hd2 hd0 (by positivity)
      exact this.trans (le_of_eq (by ring))
    have h15 : 1 / r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by
      have : (10 : ℝ) ^ 12 / 2 ≤ r := by linarith
      linarith)
    have h16 : b1 * lg ≤ 2 / 10 ^ 4 := by
      have := mul_le_mul h11 (hl.trans hLm) hl0 (by positivity)
      exact this.trans (le_of_eq (by field_simp))
    have e : (4 : ℝ) / 10 ^ 12 + 1 / 4 + 2 / 10 ^ 4 / 2 ≤ 1 / 2 := by norm_num
    linarith
  have h17 : b1 * lg / 2 ≤ b1 * lg * (1 - Q * d - 1 / r - b1 * lg / 2) := by
    have h18 : 0 ≤ b1 * lg := mul_nonneg h10 hl0
    have := mul_le_mul_of_nonneg_left
      (by linarith : 1 / 2 ≤ 1 - Q * d - 1 / r - b1 * lg / 2) h18
    linarith
  have h19 : X ^ 2 ≤ 1 / R ^ 2 := by
    rw [show 1 / R ^ 2 = (1 / R) ^ 2 by ring]
    exact pow_le_pow_left₀ hX0.le hXR 2
  have h20 : 1 / R ^ 2 ≤ 2 / (m ^ 2 + (a - r) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5' : (a - r) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hRa 2
    have h6' : m ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hm0.le hR 2
    linarith
  have e : Lj X Y b b1 b2 lg d R r
      = (Q * d - 1 / R) + Q * (1 / R) - Q * (1 / r) - (X ^ 2 + b * (X ^ 2 - Y ^ 2)) * d
        - Q ^ 2 * d - b1 * (X - Y) * d - lg * b2 / 2
        + b1 * lg * (1 - Q * d - 1 / r - b1 * lg / 2) := by
    unfold Lj; rw [hQ]; ring
  have e1 : 26 / (m ^ 2 + (a - r) ^ 2) = 13 * (2 / (m ^ 2 + (a - r) ^ 2)) := by ring
  have e2 : (4 + 3 * Lm) / m ^ 2 = 4 / m ^ 2 + 3 * Lm / m ^ 2 := by ring
  have e3 : 6 / a = 2 / a + 4 / a := by ring
  rw [e]; linarith

/-- `b_e = 1` and the other nucleus is at distance at least `m`. -/
theorem Lj_C {X Y d R r a m ξ : ℝ} (lg : ℝ) (hX : X * (1 + ξ) = 1) (hξ : 0 ≤ ξ)
    (hd0 : 0 ≤ d) (hdξ : d ≤ ξ / R) (hm : (10 : ℝ) ^ 12 ≤ m) (hR : m ≤ R) (hRa : r - a ≤ R)
    (hr : a / 2 ≤ r) (ha : (10 : ℝ) ^ 12 ≤ a) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
    -(4 / a) - 14 / (m + max (r - a) 0) ≤ Lj X Y 1 0 0 lg d R r := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR0 : 0 < R := lt_of_lt_of_le hm0 hR
  have hr0 : 0 < r := by linarith
  have hX0 : 0 < X := pos_of_mul_pos_left (by rw [hX]; exact one_pos) (by linarith)
  have hX1 : X ≤ 1 := by nlinarith
  have hQ0 : 0 ≤ 2 * X - Y := by linarith
  have h1 : X ^ 2 * d ≤ 1 / R := by
    have h2 : X ^ 2 * ξ ≤ 1 := by
      have : X ^ 2 * ξ = X * (1 - X) := by linear_combination X * hX
      rw [this]
      have := mul_le_mul hX1 (by linarith : 1 - X ≤ 1) (by linarith) zero_le_one
      linarith
    calc X ^ 2 * d ≤ X ^ 2 * (ξ / R) := mul_le_mul_of_nonneg_left hdξ (sq_nonneg _)
      _ = X ^ 2 * ξ / R := by ring
      _ ≤ 1 / R := by gcongr
  have h3 : ((2 * X ^ 2 - Y ^ 2) + (2 * X - Y) ^ 2) * d ≤ 6 * (X ^ 2 * d) := by
    have h4 : (2 * X ^ 2 - Y ^ 2) + (2 * X - Y) ^ 2 ≤ 6 * X ^ 2 := by
      nlinarith [mul_nonneg hX0.le hY0]
    exact (mul_le_mul_of_nonneg_right h4 hd0).trans (le_of_eq (by ring))
  have h5 : 0 ≤ (2 * X - Y) * d := mul_nonneg hQ0 hd0
  have h6 : 0 ≤ (2 * X - Y) * (1 / R) := mul_nonneg hQ0 (one_div_nonneg.2 hR0.le)
  have h7 : (2 * X - Y) * (1 / r) ≤ 4 / a := by
    have h8 : 1 / r ≤ 2 / a := by
      rw [div_le_div_iff₀ hr0 ha0]; linarith
    have := mul_le_mul (by linarith : 2 * X - Y ≤ 2) h8 (one_div_nonneg.2 hr0.le) zero_le_two
    exact this.trans (le_of_eq (by ring))
  have h9 : 7 * (1 / R) ≤ 14 / (m + max (r - a) 0) := by
    have h10 : max (r - a) 0 ≤ R := max_le hRa hR0.le
    have h11 : 0 ≤ max (r - a) 0 := le_max_right _ _
    rw [mul_one_div, div_le_div_iff₀ hR0 (by linarith)]
    linarith
  have e : Lj X Y 1 0 0 lg d R r
      = (2 * X - Y) * d + (2 * X - Y) * (1 / R) - (2 * X - Y) * (1 / r) - 1 / R
        - ((2 * X ^ 2 - Y ^ 2) + (2 * X - Y) ^ 2) * d := by
    unfold Lj; ring
  rw [e]; linarith

/-- `b_e = 1`, the other nucleus is within `m` and the electron is good: the gain `1/(2R)`. -/
theorem Lj_D {X Y d R r a m ξ t : ℝ} (lg : ℝ) (hX : X * (1 + ξ) = 1)
    (hY : Y * (1 + ξ + 8 * m) = 1) (hξ : 1000 ≤ ξ) (hξR : ξ ≤ 2 * R)
    (hd : d = ξ / R * (1 - t)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) (hm : (10 : ℝ) ^ 12 ≤ m)
    (hR : R ≤ m) (hr : a / 2 ≤ r) (ha : (10 : ℝ) ^ 12 ≤ a) :
    -(4 / a) + 1 / (2 * R) ≤ Lj X Y 1 0 0 lg d R r := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := by linarith
  have hX0 : 0 < X := pos_of_mul_pos_left (by rw [hX]; exact one_pos) (by linarith)
  have hX1 : X ≤ 1 / 1000 := by nlinarith
  have hY0 : 0 < Y := pos_of_mul_pos_left (by rw [hY]; exact one_pos) (by linarith)
  have hYX : Y ≤ 3 / 11 * X := by
    have h2 : Y * (1 + ξ + 8 * m) = X * (1 + ξ) := by rw [hY, hX]
    have h3 : 11 * (1 + ξ) ≤ 3 * (1 + ξ + 8 * m) := by linarith
    have h4 : 11 * (Y * (1 + ξ + 8 * m)) * (1 + ξ) ≤ 3 * (X * (1 + ξ)) * (1 + ξ + 8 * m) := by
      rw [h2]
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hX0.le (by linarith : 0 ≤ 1 + ξ))
      linarith
    have h5 : 11 * Y * ((1 + ξ) * (1 + ξ + 8 * m)) ≤ 3 * X * ((1 + ξ) * (1 + ξ + 8 * m)) := by
      linarith
    have h6 := le_of_mul_le_mul_right h5 (mul_pos (by linarith) (by linarith))
    linarith
  have hξX : X * ξ = 1 - X := by linear_combination hX
  have hXd : X * d = (1 - X) * (1 - t) / R := by
    rw [hd, ← hξX]; ring
  have hXd' : 9 / 10 / R ≤ X * d := by
    rw [hXd]
    gcongr
    have := mul_le_mul (by linarith : (999 : ℝ) / 1000 ≤ 1 - X)
      (by linarith : (99 : ℝ) / 100 ≤ 1 - t) (by norm_num) (by linarith)
    linarith
  have hXd0 : 0 ≤ X * d := le_trans (by positivity) hXd'
  have hd0 : 0 ≤ d := nonneg_of_mul_nonneg_right hXd0 hX0
  have h1 : 17 / 10 * X ≤ 2 * X - Y - 6 * X ^ 2 := by
    have := mul_le_mul_of_nonneg_left hX1 hX0.le
    linarith
  have h2 : 3 / (2 * R) ≤ (2 * X - Y - 6 * X ^ 2) * d := by
    have h3 := mul_le_mul_of_nonneg_right h1 hd0
    have e : 3 / (2 * R) = 3 / 2 * (1 / R) := by ring
    have e' : (9 : ℝ) / 10 / R = 9 / 10 * (1 / R) := by ring
    have : 0 ≤ 1 / R := one_div_nonneg.2 hR0.le
    linarith
  have h4 : ((2 * X ^ 2 - Y ^ 2) + (2 * X - Y) ^ 2) * d ≤ 6 * X ^ 2 * d := by
    refine mul_le_mul_of_nonneg_right ?_ hd0
    nlinarith [mul_nonneg hX0.le hY0.le]
  have hQ0 : 0 ≤ 2 * X - Y := by linarith
  have h6 : 0 ≤ (2 * X - Y) * (1 / R) := mul_nonneg hQ0 (one_div_nonneg.2 hR0.le)
  have h7 : (2 * X - Y) * (1 / r) ≤ 4 / a := by
    have h8 : 1 / r ≤ 2 / a := by
      rw [div_le_div_iff₀ hr0 ha0]; linarith
    have := mul_le_mul (by linarith : 2 * X - Y ≤ 2) h8 (one_div_nonneg.2 hr0.le) zero_le_two
    exact this.trans (le_of_eq (by ring))
  have e : Lj X Y 1 0 0 lg d R r
      = (2 * X - Y) * d + (2 * X - Y) * (1 / R) - (2 * X - Y) * (1 / r) - 1 / R
        - ((2 * X ^ 2 - Y ^ 2) + (2 * X - Y) ^ 2) * d := by
    unfold Lj; ring
  have e1 : 1 / (2 * R) = 3 / (2 * R) - 1 / R := by field_simp; ring
  rw [e]; linarith

end Results.Exchange.OneE
