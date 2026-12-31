import Results.Exchange.OneElectron.Jet

/-! Package B13, helpers: large `a`, the slopes `κ'` of an own electron and their derivatives. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- The slope `κ'` of an own electron, `t = τ_{R_0}(r)`. -/
def slO (c : Ch) (a : ℝ) (k : ℕ) (v : Ver n) (t : ℝ) : ℝ :=
  ke1 c a t + k * deriv (fun t => Real.log (Pch n a t)) t
    + match v with | .plain => 0 | .front => c0 | .lat _ => kl1 a t

/-- The slope `κ'` of a wrong electron, `t = τ_{R_0}(R_j)`. -/
def slW (c : Ch) (a : ℝ) (k : ℕ) (v : Ver n) (t : ℝ) : ℝ :=
  c.C1 / a + k * deriv (fun t => Real.log (Pch n a t)) t
    + match v with | .plain => 0 | .front => c0 | .lat _ => 2 * c0

namespace OneE

/-- What "`a` large" is used for. -/
structure Big (a : ℝ) : Prop where
  a12 : (10 : ℝ) ^ 12 ≤ a
  m12 : (10 : ℝ) ^ 12 ≤ mm a
  ma : 1000 * mm a ≤ a
  r0 : (10 : ℝ) ^ 5 ≤ R0 a
  r0a : 1000 * R0 a ≤ a
  rs : 100 ≤ Rs a
  rsr : Rs a ≤ R0 a
  lg : Real.log (1 + 8 * mm a) ≤ mm a / 10 ^ 4
  a0 : A0 a ≤ 1 / 10 ^ 9
  a0p : 0 < A0 a

/-- `log x ≤ ε x` for large `x`. -/
theorem eventually_log_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x := by
  have h := Real.isLittleO_log_id_atTop.def hε
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx h0
  have := le_trans (le_abs_self _) hx
  simpa [abs_of_nonneg h0] using this

/-- `m → ∞`. -/
theorem tendsto_mm : Tendsto mm atTop atTop := tendsto_rpow_atTop (by norm_num)

/-- All these hold for large `a`. -/
theorem eventually_big : ∀ᶠ a : ℝ in atTop, Big a := by
  have h1 : ∀ᶠ a : ℝ in atTop, (10 : ℝ) ^ 12 ≤ mm a := tendsto_mm.eventually_ge_atTop _
  have h2 : ∀ᶠ a : ℝ in atTop, (1000 : ℝ) ≤ a ^ (24 / 25 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 24 / 25)).eventually_ge_atTop _
  have h3 : ∀ᶠ a : ℝ in atTop, (10 : ℝ) ^ 5 ≤ Real.log a :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h4 := eventually_log_le (ε := 1 / 3000) (by norm_num)
  have h5 : ∀ᶠ a : ℝ in atTop, Real.log (1 + 8 * mm a) ≤ mm a / 10 ^ 4 := by
    have : ∀ᶠ x : ℝ in atTop, Real.log (1 + 8 * x) ≤ x / 10 ^ 4 := by
      have hl := eventually_log_le (ε := 1 / 10 ^ 5) (by norm_num)
      filter_upwards [hl, eventually_ge_atTop (10 ^ 6 : ℝ)] with x hx h6
      have h9 : Real.log (1 + 8 * x) ≤ Real.log (9 * x) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h9
      have h10 : Real.log 9 ≤ 8 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
        linarith
      linarith
    exact tendsto_mm.eventually this
  have h6 : ∀ᶠ a : ℝ in atTop, A0 a ≤ 1 / 10 ^ 9 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 6)).eventually_le_const (by norm_num)
  filter_upwards [h1, h2, h3, h4, h5, h6, eventually_ge_atTop ((10 : ℝ) ^ 12)]
    with a h1 h2 h3 h4 h5 h6 h7
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h7
  refine ⟨h7, h1, ?_, ?_, ?_, ?_, ?_, h5, h6, Real.rpow_pos_of_pos ha _⟩
  · have e : mm a * a ^ (24 / 25 : ℝ) = a := by
      rw [mm, ← Real.rpow_add ha]; norm_num
    have hm : 0 ≤ mm a := Real.rpow_nonneg ha.le _
    have := mul_le_mul_of_nonneg_left h2 hm
    rw [e] at this; linarith
  · unfold R0; linarith
  · unfold R0; linarith
  · unfold Rs; linarith
  · unfold Rs R0; linarith

/-! ### `log P` -/

/-- The derivative of `log P`. -/
def lP1 (n : ℕ) (a t : ℝ) : ℝ := 1 / (1 + t / a ^ 2) ^ 2 / (20000 * n) / Pch n a t
/-- The second derivative of `P`. -/
def pP2 (n : ℕ) (a t : ℝ) : ℝ := -(2 / a ^ 2) / (1 + t / a ^ 2) ^ 3 / (20000 * n)
/-- The second derivative of `log P`. -/
def lP2 (n : ℕ) (a t : ℝ) : ℝ := pP2 n a t / Pch n a t - lP1 n a t ^ 2

/-- Positivity of the denominators in `P`. -/
theorem Pch_pos {a t : ℝ} (hn : 1 ≤ n) (ha : (10 : ℝ) ^ 12 ≤ a) (ht : -1 < t) :
    0 < 1 + t / a ^ 2 ∧ 1 / 2 ≤ Pch n a t := by
  have ha1 : (100 : ℝ) ≤ a := le_trans (by norm_num) ha
  have ha2 : (10000 : ℝ) ≤ a ^ 2 := by nlinarith
  have h1 : -(1 / 10000) ≤ t / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : 0 < 1 + t / a ^ 2 := by linarith
  refine ⟨h2, ?_⟩
  have h3 : -2 ≤ t / (1 + t / a ^ 2) := by
    rw [le_div_iff₀ h2]; linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : -(1 / 2) ≤ t / (1 + t / a ^ 2) / (20000 * n) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  unfold Pch; linarith

/-- The derivative of `log P`. -/
theorem hasDerivAt_logP {a t : ℝ} (hn : 1 ≤ n) (ha : (10 : ℝ) ^ 12 ≤ a) (ht : -1 < t) :
    HasDerivAt (fun t => Real.log (Pch n a t)) (lP1 n a t) t ∧
      HasDerivAt (lP1 n a) (lP2 n a t) t := by
  obtain ⟨h1, h2⟩ := Pch_pos hn ha ht
  have hq : HasDerivAt (fun t : ℝ => 1 + t / a ^ 2) (1 / a ^ 2) t :=
    ((hasDerivAt_id t).div_const (a ^ 2)).const_add 1
  have hP : HasDerivAt (Pch n a) (1 / (1 + t / a ^ 2) ^ 2 / (20000 * n)) t := by
    have := (((hasDerivAt_id t).div hq h1.ne').div_const (20000 * n : ℝ)).const_add 1
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hPne : Pch n a t ≠ 0 := (lt_of_lt_of_le (by norm_num) h2).ne'
  refine ⟨(hP.log hPne), ?_⟩
  have hP' : HasDerivAt (fun t => 1 / (1 + t / a ^ 2) ^ 2 / (20000 * n)) (pP2 n a t) t := by
    have := ((hasDerivAt_const t (1 : ℝ)).div (hq.pow 2) (pow_ne_zero 2 h1.ne')).div_const
      (20000 * n : ℝ)
    refine this.congr_deriv ?_
    have h5 := h1.ne'
    simp only [Pi.pow_apply, pP2]
    generalize 1 + t / a ^ 2 = q at h5 ⊢
    push_cast; field_simp; ring
  refine (hP'.div hP hPne).congr_deriv ?_
  unfold lP2 lP1
  generalize 1 / (1 + t / a ^ 2) ^ 2 / (20000 * (n : ℝ)) = p
  field_simp

/-- Bounds for the derivatives of `log P`. -/
theorem lP_bounds {a t : ℝ} (hn : 1 ≤ n) (ha : (10 : ℝ) ^ 12 ≤ a) (ht : 0 ≤ t) :
    0 ≤ lP1 n a t ∧ lP1 n a t ≤ 1 / (20000 * n) ∧ |lP2 n a t| ≤ lP1 n a t / 10000 := by
  obtain ⟨h1, h2⟩ := Pch_pos hn ha (lt_of_lt_of_le neg_one_lt_zero ht)
  have ha1 : (100000 : ℝ) ≤ a := le_trans (by norm_num) ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 1 ≤ 1 + t / a ^ 2 := le_add_of_nonneg_right (by positivity)
  have hP1 : 1 ≤ Pch n a t := by
    unfold Pch
    exact le_add_of_nonneg_right (by positivity)
  have hPpos : 0 < Pch n a t := lt_of_lt_of_le one_pos hP1
  have h0 : 0 ≤ lP1 n a t := by unfold lP1; positivity
  have hle : lP1 n a t ≤ 1 / (20000 * n) := by
    unfold lP1
    rw [div_le_iff₀ hPpos]
    have h3 : 1 / (1 + t / a ^ 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hq
    calc 1 / (1 + t / a ^ 2) ^ 2 / (20000 * (n : ℝ)) ≤ 1 / (20000 * n) := by gcongr
      _ = 1 / (20000 * n) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  refine ⟨h0, hle, ?_⟩
  have e : pP2 n a t / Pch n a t = -(2 / a ^ 2 / (1 + t / a ^ 2) * lP1 n a t) := by
    have h5 := h1.ne'
    unfold pP2 lP1
    generalize 1 + t / a ^ 2 = q at h5 ⊢
    field_simp
  have h6 : 0 ≤ 2 / a ^ 2 / (1 + t / a ^ 2) := by positivity
  have h7 : 2 / a ^ 2 / (1 + t / a ^ 2) ≤ 1 / 100000 := by
    refine le_trans (div_le_self (by positivity) hq) ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h8 : lP1 n a t ≤ 1 / 20000 := by
    refine le_trans hle ?_
    gcongr; linarith
  unfold lP2
  rw [e]
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [mul_nonneg h6 h0, mul_le_mul_of_nonneg_right h7 h0,
    mul_le_mul_of_nonneg_right h8 h0]

/-! ### `k_e` -/

/-- The derivative of `k_e'`. -/
def ke2 (c : Ch) (a τ : ℝ) : ℝ :=
  c.C3 * (2 * (a - (τ + R0 a))) / (mm a ^ 2 + (a - (τ + R0 a)) ^ 2) ^ 2
  + c.C3 * (sig1 ((τ + R0 a - a + 3 * mm a) / mm a) / mm a
        * √(mm a ^ 2 + max (τ + R0 a - a) 0 ^ 2)
      - sig ((τ + R0 a - a + 3 * mm a) / mm a)
        * (max (τ + R0 a - a) 0 / √(mm a ^ 2 + max (τ + R0 a - a) 0 ^ 2)))
    / √(mm a ^ 2 + max (τ + R0 a - a) 0 ^ 2) ^ 2

/-- The derivative of `k_e'`. -/
theorem hasDerivAt_ke1 (c : Ch) {a : ℝ} (hm : 0 < mm a) (t : ℝ) :
    HasDerivAt (ke1 c a) (ke2 c a t) t := by
  have hx : HasDerivAt (fun t => t + R0 a - a) 1 t :=
    ((hasDerivAt_id t).add_const (R0 a)).sub_const a
  have hu : HasDerivAt (fun t => a - (t + R0 a)) (-1) t :=
    ((hasDerivAt_id t).add_const (R0 a)).const_sub a
  have hq : 0 < mm a ^ 2 + (a - (t + R0 a)) ^ 2 := by positivity
  have h2 : HasDerivAt (fun t => c.C3 / (mm a ^ 2 + (a - (t + R0 a)) ^ 2))
      (c.C3 * (2 * (a - (t + R0 a))) / (mm a ^ 2 + (a - (t + R0 a)) ^ 2) ^ 2) t := by
    refine ((hasDerivAt_const t c.C3).div ((hu.pow 2).const_add (mm a ^ 2)) hq.ne').congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; ring
  have hs : HasDerivAt (fun t => sig ((t + R0 a - a + 3 * mm a) / mm a))
      (sig1 ((t + R0 a - a + 3 * mm a) / mm a) * (1 / mm a)) t :=
    (hasDerivAt_sig _).comp t ((hx.add_const (3 * mm a)).div_const (mm a))
  have hq2 : 0 < mm a ^ 2 + max (t + R0 a - a) 0 ^ 2 := by positivity
  have hp : HasDerivAt (fun t => mm a ^ 2 + max (t + R0 a - a) 0 ^ 2)
      (2 * max (t + R0 a - a) 0 * 1) t :=
    ((hasDerivAt_psq _).comp t hx).const_add (mm a ^ 2)
  have hS := hp.sqrt hq2.ne'
  have h3 := (hs.const_mul c.C3).div hS (Real.sqrt_pos.2 hq2).ne'
  refine ((h2.const_add (c.C1 / a)).add h3).congr_deriv ?_
  unfold ke2
  have : √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq2).ne'
  generalize √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) = S at this ⊢
  field_simp

/-- `k_e'` is continuous. -/
theorem continuous_ke1 (c : Ch) {a : ℝ} (hm : 0 < mm a) : Continuous (ke1 c a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_ke1 c hm t).continuousAt

/-- `k_e''` is continuous. -/
theorem continuous_ke2 (c : Ch) {a : ℝ} (hm : 0 < mm a) : Continuous (ke2 c a) := by
  have h1 : ∀ t : ℝ, (mm a ^ 2 + (a - (t + R0 a)) ^ 2) ^ 2 ≠ 0 := fun t => by positivity
  have h2 : ∀ t : ℝ, √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) ≠ 0 := fun t =>
    (Real.sqrt_pos.2 (by positivity)).ne'
  have h3 : ∀ t : ℝ, √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) ^ 2 ≠ 0 := fun t =>
    pow_ne_zero 2 (h2 t)
  have hs : Continuous fun t : ℝ => √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) := by fun_prop
  have hp : Continuous fun t : ℝ => max (t + R0 a - a) 0 := by fun_prop
  have hz : Continuous fun t : ℝ => (t + R0 a - a + 3 * mm a) / mm a := by fun_prop
  unfold ke2
  refine (Continuous.div (by fun_prop) (by fun_prop) h1).add (Continuous.div ?_ (hs.pow 2) h3)
  exact continuous_const.mul ((((continuous_sig1.comp hz).div_const _).mul hs).sub
    ((continuous_sig.comp hz).mul (hp.div hs h2)))

/-- The derivative of `k_e`. -/
theorem hasDerivAt_ke (c : Ch) {a : ℝ} (hm : 0 < mm a) (t : ℝ) :
    HasDerivAt (ke c a) (ke1 c a t) t :=
  ((continuous_ke1 c hm).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `|k_e''| ≤ (1/m + 1/12800) k_e'`, with `x = τ + R_0 - a`. -/
theorem ke_deriv_le {C1a C3 m x : ℝ} (h1 : 0 ≤ C1a) (h3 : 0 ≤ C3) (hm : (10 : ℝ) ^ 12 ≤ m) :
    |C3 * (2 * -x) / (m ^ 2 + (-x) ^ 2) ^ 2
      + C3 * (sig1 ((x + 3 * m) / m) / m * √(m ^ 2 + max x 0 ^ 2)
          - sig ((x + 3 * m) / m) * (max x 0 / √(m ^ 2 + max x 0 ^ 2)))
        / √(m ^ 2 + max x 0 ^ 2) ^ 2|
    ≤ (1 / m + 1 / 12800)
      * (C1a + C3 / (m ^ 2 + (-x) ^ 2)
          + C3 * sig ((x + 3 * m) / m) / √(m ^ 2 + max x 0 ^ 2)) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨s, hs⟩ : ∃ s, s = (x + 3 * m) / m := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = √(m ^ 2 + max x 0 ^ 2) := ⟨_, rfl⟩
  rw [← hs, ← hS, neg_sq]
  have hS0 : 0 < S := by rw [hS]; exact Real.sqrt_pos.2 (by positivity)
  have hSsq : S ^ 2 = m ^ 2 + max x 0 ^ 2 := by rw [hS]; exact Real.sq_sqrt (by positivity)
  have hsg := sig_mem s
  obtain ⟨A, hA⟩ : ∃ A, A = C3 / (m ^ 2 + x ^ 2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C3 * sig s / S := ⟨_, rfl⟩
  rw [← hA, ← hT]
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hT0 : 0 ≤ T := by rw [hT]; exact div_nonneg (mul_nonneg h3 hsg.1) hS0.le
  have e : C3 * (sig1 s / m * S - sig s * (max x 0 / S)) / S ^ 2
      = C3 * (sig1 s / m) / S - T * (max x 0 / S ^ 2) := by
    have hSne := hS0.ne'
    rw [hT]
    field_simp
  have b1 : |C3 * (2 * -x) / (m ^ 2 + x ^ 2) ^ 2| ≤ A * (1 / m) := by
    have h4 : |2 * x| / (m ^ 2 + x ^ 2) ≤ 1 / m := by
      rw [div_le_div_iff₀ (by positivity) hm0, abs_mul, abs_two, one_mul]
      nlinarith [sq_nonneg (|x| - m), sq_abs x]
    have h5 : |C3 * (2 * -x) / (m ^ 2 + x ^ 2) ^ 2| = A * (|2 * x| / (m ^ 2 + x ^ 2)) := by
      rw [abs_div, abs_mul, abs_of_nonneg h3, abs_of_nonneg (sq_nonneg (m ^ 2 + x ^ 2)), hA,
        mul_neg, abs_neg]
      have : m ^ 2 + x ^ 2 ≠ 0 := by positivity
      field_simp
    rw [h5]; exact mul_le_mul_of_nonneg_left h4 hA0
  have b2 : |T * (max x 0 / S ^ 2)| ≤ T * (1 / m) := by
    have h4 : max x 0 / S ^ 2 ≤ 1 / m := by
      rw [div_le_div_iff₀ (by positivity) hm0, one_mul, hSsq]
      nlinarith [sq_nonneg (max x 0 - m), le_max_right x 0]
    rw [abs_of_nonneg (mul_nonneg hT0 (div_nonneg (le_max_right _ _) (sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_left h4 hT0
  have b3 : |C3 * (sig1 s / m) / S| ≤ 1 / 12800 * (A + T) := by
    have hs1 := (sig1_mem s).1
    rw [abs_of_nonneg (div_nonneg (mul_nonneg h3 (div_nonneg hs1 hm0.le)) hS0.le)]
    by_cases hz : sig1 s = 0
    · rw [hz, zero_div, mul_zero, zero_div]
      exact mul_nonneg (by norm_num) (add_nonneg hA0 hT0)
    have hs01 : 0 < s ∧ s < 1 := by
      constructor
      · by_contra h
        exact hz (by simp [sig1, clamp_of_le (not_lt.1 h)])
      · by_contra h
        exact hz (by simp [sig1, clamp_of_ge (not_lt.1 h)])
    have hxm : x = m * s - 3 * m := by
      rw [hs]; field_simp; ring
    have hx0 : x ≤ 0 := by rw [hxm]; nlinarith [hs01.2]
    have hSe : S = m := by
      rw [hS, max_eq_right hx0]
      simp [Real.sqrt_sq hm0.le]
    have hu9 : m ^ 2 + x ^ 2 ≤ 10 * m ^ 2 := by
      have h6 : 0 ≤ -x := by linarith
      have h7 : -x ≤ 3 * m := by rw [hxm]; nlinarith [hs01.1]
      nlinarith
    have hA2 : C3 / (10 * m ^ 2) ≤ A := by
      rw [hA]; exact div_le_div_of_nonneg_left h3 (by positivity) hu9
    have h8 := mul_le_mul_of_nonneg_left (sig1_le hm s) (div_nonneg h3 (sq_nonneg m))
    have h9 : C3 * (sig1 s / m) / S = C3 / m ^ 2 * sig1 s := by
      rw [hSe]; ring
    have h10 : C3 / m ^ 2 * (1 / 12800 * (m * sig s + 1 / 10))
        = 1 / 12800 * (T + C3 / (10 * m ^ 2)) := by
      rw [hT, hSe]; field_simp
    rw [h9]
    rw [h10] at h8
    linarith
  rw [e]
  have h11 : 0 ≤ 1 / m := by positivity
  calc _ ≤ |C3 * (2 * -x) / (m ^ 2 + x ^ 2) ^ 2|
        + (|C3 * (sig1 s / m) / S| + |T * (max x 0 / S ^ 2)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ A * (1 / m) + (1 / 12800 * (A + T) + T * (1 / m)) :=
        add_le_add b1 (add_le_add b3 b2)
    _ ≤ (1 / m + 1 / 12800) * (C1a + A + T) := by
        nlinarith [mul_nonneg h11 h1]

/-- Bounds for `k_e'` and `k_e''`. -/
theorem ke_bounds (c : Ch) {a : ℝ} (hB : Big a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) (t : ℝ) :
    c.C1 / a ≤ ke1 c a t ∧ ke1 c a t ≤ c.C1 / a + 2 * c.C3 / mm a ∧
      |ke2 c a t| ≤ (1 / mm a + 1 / 12800) * ke1 c a t := by
  have hm : 0 < mm a := lt_of_lt_of_le (by positivity) hB.m12
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have hC1 : 0 ≤ c.C1 / a := div_nonneg h1 ha.le
  have eu : a - (t + R0 a) = -(t + R0 a - a) := by ring
  have hk : ke1 c a t = c.C1 / a + c.C3 / (mm a ^ 2 + (-(t + R0 a - a)) ^ 2)
      + c.C3 * sig ((t + R0 a - a + 3 * mm a) / mm a)
        / √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) := by
    rw [← eu]; rfl
  have hD := ke_deriv_le (x := t + R0 a - a) hC1 h3 hB.m12
  rw [← hk, ← eu] at hD
  refine ⟨?_, ?_, hD⟩
  · rw [hk]
    have : 0 ≤ c.C3 / (mm a ^ 2 + (-(t + R0 a - a)) ^ 2) := div_nonneg h3 (by positivity)
    have : 0 ≤ c.C3 * sig ((t + R0 a - a + 3 * mm a) / mm a)
        / √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) :=
      div_nonneg (mul_nonneg h3 (sig_mem _).1) (Real.sqrt_nonneg _)
    linarith
  · have hm1 : 1 ≤ mm a := le_trans (by norm_num) hB.m12
    have hA1 : c.C3 / (mm a ^ 2 + (-(t + R0 a - a)) ^ 2) ≤ c.C3 / mm a := by
      refine div_le_div_of_nonneg_left h3 hm ?_
      nlinarith [sq_nonneg (-(t + R0 a - a))]
    have hT1 : c.C3 * sig ((t + R0 a - a + 3 * mm a) / mm a)
        / √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) ≤ c.C3 / mm a := by
      refine div_le_div₀ h3 (mul_le_of_le_one_right h3 (sig_mem _).2) hm ?_
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have e2 : 2 * c.C3 / mm a = c.C3 / mm a + c.C3 / mm a := by ring
    rw [hk, e2]; linarith

/-! ### `κ_l` -/

/-- The derivative of `κ_l'`. -/
def kl2 (a τ : ℝ) : ℝ :=
  500 * c0 * (-(1 / (τ + R0 a) ^ 2)
    - (τ + R0 a - a) / √(mm a ^ 2 + (τ + R0 a - a) ^ 2) ^ 3)

/-- The derivative of `κ_l'`. -/
theorem hasDerivAt_kl1 {a t : ℝ} (hm : 0 < mm a) (ht : t + R0 a ≠ 0) :
    HasDerivAt (kl1 a) (kl2 a t) t := by
  have hx : HasDerivAt (fun t => t + R0 a) 1 t := (hasDerivAt_id t).add_const (R0 a)
  have hq : 0 < mm a ^ 2 + (t + R0 a - a) ^ 2 := by positivity
  have hS := (((hx.sub_const a).pow 2).const_add (mm a ^ 2)).sqrt hq.ne'
  have h1 := (hasDerivAt_const t (1 : ℝ)).div hx ht
  have h2 := (hasDerivAt_const t (1 : ℝ)).div hS (Real.sqrt_pos.2 hq).ne'
  refine ((h1.add h2).const_mul (500 * c0)).congr_deriv ?_
  have : √(mm a ^ 2 + (t + R0 a - a) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  simp only [kl2, Pi.pow_apply]
  generalize √(mm a ^ 2 + (t + R0 a - a) ^ 2) = S at this ⊢
  push_cast; field_simp; ring

/-- Bounds for `κ_l'` and `κ_l''`. -/
theorem kl_bounds {a t : ℝ} (hm : 0 < mm a) (hR : 0 < R0 a) (ht : 0 ≤ t) :
    0 ≤ kl1 a t ∧ kl1 a t ≤ 500 * c0 * (1 / R0 a + 1 / mm a) ∧
      |kl2 a t| ≤ (1 / R0 a + 1 / mm a) * kl1 a t := by
  set m := mm a with hmdef
  set x := t + R0 a - a with hx
  set S := √(m ^ 2 + x ^ 2) with hSdef
  set w := t + R0 a with hw
  have hw0 : 0 < w := by linarith
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hSm : m ≤ S := by
    rw [hSdef]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hSsq : S ^ 2 = m ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hk : kl1 a t = 500 * c0 * (1 / w + 1 / S) := rfl
  have hc : (0 : ℝ) ≤ 500 * c0 := by norm_num [c0]
  have h1 : 1 / w ≤ 1 / R0 a := one_div_le_one_div_of_le hR (by linarith)
  have h2 : 1 / S ≤ 1 / m := one_div_le_one_div_of_le hm hSm
  refine ⟨by rw [hk]; positivity, by rw [hk]; gcongr, ?_⟩
  have h3 : |x| / S ^ 2 ≤ 1 / m := by
    rw [div_le_div_iff₀ (by positivity) hm, one_mul, hSsq]
    nlinarith [sq_nonneg (|x| - m), sq_abs x]
  have e : kl2 a t = -(500 * c0 * (1 / w * (1 / w) + 1 / S * (x / S ^ 2))) := by
    have e1 : kl2 a t = 500 * c0 * (-(1 / w ^ 2) - x / S ^ 3) := rfl
    rw [e1]; ring
  have h4 : |1 / S * (x / S ^ 2)| ≤ 1 / S * (1 / m) := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hS0), abs_div, abs_of_nonneg (sq_nonneg S)]
    exact mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hS0).le
  have h5 : |1 / w * (1 / w)| ≤ 1 / w * (1 / R0 a) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : 0 ≤ 1 / R0 a := by positivity
  have h7 : 0 ≤ 1 / m := by positivity
  have h8 : 0 ≤ 1 / w := by positivity
  have h9 : 0 ≤ 1 / S := by positivity
  rw [e, abs_neg, abs_mul, abs_of_nonneg hc, hk]
  have h10 : |1 / w * (1 / w) + 1 / S * (x / S ^ 2)| ≤ (1 / R0 a + 1 / m) * (1 / w + 1 / S) := by
    refine (abs_add_le _ _).trans ((add_le_add h5 h4).trans ?_)
    nlinarith [mul_nonneg h6 h9, mul_nonneg h7 h8]
  calc 500 * c0 * |1 / w * (1 / w) + 1 / S * (x / S ^ 2)|
      ≤ 500 * c0 * ((1 / R0 a + 1 / m) * (1 / w + 1 / S)) := mul_le_mul_of_nonneg_left h10 hc
    _ = _ := by ring

/-! ### The function `κ` of an own electron -/

/-- The version part of `κ`. -/
def ex (a : ℝ) : Ver n → ℝ → ℝ
  | .plain, _ => 0
  | .front, t => c0 * t
  | .lat _, t => ∫ s in (0 : ℝ)..t, kl1 a s
/-- The version part of `κ'`. -/
def ex1 (a : ℝ) : Ver n → ℝ → ℝ
  | .plain, _ => 0
  | .front, _ => c0
  | .lat _, t => kl1 a t
/-- The version part of `κ''`. -/
def ex2 (a : ℝ) : Ver n → ℝ → ℝ
  | .plain, _ => 0
  | .front, _ => 0
  | .lat _, t => kl2 a t

/-- `κ`. -/
def kap (c : Ch) (a : ℝ) (k : ℕ) (v : Ver n) (t : ℝ) : ℝ :=
  ke c a t + k * Real.log (Pch n a t) + ex a v t
/-- `κ'`. -/
def kap1 (c : Ch) (a : ℝ) (k : ℕ) (v : Ver n) (t : ℝ) : ℝ :=
  ke1 c a t + k * lP1 n a t + ex1 a v t
/-- `κ''`. -/
def kap2 (c : Ch) (a : ℝ) (k : ℕ) (v : Ver n) (t : ℝ) : ℝ :=
  ke2 c a t + k * lP2 n a t + ex2 a v t

/-- The derivatives of the version part. -/
theorem hasDerivAt_ex {a t : ℝ} (hm : 0 < mm a) (hR : 1 < R0 a) (ht : -1 < t) (v : Ver n) :
    HasDerivAt (ex a v) (ex1 a v t) t ∧ HasDerivAt (ex1 a v) (ex2 a v t) t := by
  have hne : ∀ s : ℝ, -1 < s → s + R0 a ≠ 0 := fun s hs => by
    have : 0 < s + R0 a := by linarith
    exact this.ne'
  have hco : ContinuousOn (kl1 a) (Ioi (-1)) := fun s hs =>
    (hasDerivAt_kl1 hm (hne s hs)).continuousAt.continuousWithinAt
  cases v with
  | plain => exact ⟨hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ)⟩
  | front =>
    exact ⟨((hasDerivAt_id t).const_mul c0).congr_deriv (mul_one _), hasDerivAt_const t c0⟩
  | lat j =>
    refine ⟨?_, hasDerivAt_kl1 hm (hne t ht)⟩
    have hsub : uIcc 0 t ⊆ Ioi (-1) := by
      intro s hs
      rcases mem_uIcc.1 hs with h | h
      · exact lt_of_lt_of_le neg_one_lt_zero h.1
      · exact lt_of_lt_of_le ht h.1
    exact intervalIntegral.integral_hasDerivAt_right
      ((hco.mono hsub).intervalIntegrable)
      (hco.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hco.continuousAt (Ioi_mem_nhds ht))

/-- `κ` is `C²` on `(-1, ∞)`, with derivatives `κ'`, `κ''`. -/
theorem d2_kap (c : Ch) {a t : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n) (ht : -1 < t) :
    D2 (kap c a k v) t (kap1 c a k v t) (kap2 c a k v t) := by
  have hm : 0 < mm a := lt_of_lt_of_le (by positivity) hB.m12
  have hR : 1 < R0 a := lt_of_lt_of_le (by norm_num) hB.r0
  have hne : ∀ s : ℝ, -1 < s → s + R0 a ≠ 0 := fun s hs => by
    have : 0 < s + R0 a := by linarith
    exact this.ne'
  refine D2.of_open (k := kap c a k v) (k1 := kap1 c a k v) (k2 := kap2 c a k v) (s := Ioi (-1))
    isOpen_Ioi (fun s hs => ?_) (fun s hs => ?_) ?_ ht
  · exact ((hasDerivAt_ke c hm s).add ((hasDerivAt_logP hn hB.a12 hs).1.const_mul (k : ℝ))).add
      (hasDerivAt_ex hm hR hs v).1
  · exact ((hasDerivAt_ke1 c hm s).add ((hasDerivAt_logP hn hB.a12 hs).2.const_mul (k : ℝ))).add
      (hasDerivAt_ex hm hR hs v).2
  · have h1 : ContinuousOn (lP2 n a) (Ioi (-1)) := by
      have hP : ContinuousOn (Pch n a) (Ioi (-1)) := by
        have hq : Continuous fun s : ℝ => 1 + s / a ^ 2 :=
          continuous_const.add (continuous_id.div_const _)
        have : ContinuousOn (fun s : ℝ => 1 + s / (1 + s / a ^ 2) / (20000 * n)) (Ioi (-1)) :=
          continuousOn_const.add ((continuousOn_id.div hq.continuousOn fun s hs =>
            (Pch_pos hn hB.a12 hs).1.ne').div_const _)
        exact this
      have hP0 : ∀ s ∈ Ioi (-1 : ℝ), Pch n a s ≠ 0 := fun s hs =>
        (lt_of_lt_of_le (by norm_num) (Pch_pos hn hB.a12 hs).2).ne'
      have hl : ContinuousOn (lP1 n a) (Ioi (-1)) := fun s hs =>
        (hasDerivAt_logP hn hB.a12 hs).2.continuousAt.continuousWithinAt
      have hp : ContinuousOn (pP2 n a) (Ioi (-1)) := by
        have hq : Continuous fun s : ℝ => (1 + s / a ^ 2) ^ 3 :=
          (continuous_const.add (continuous_id.div_const _)).pow 3
        have : ContinuousOn (fun s : ℝ => -(2 / a ^ 2) / (1 + s / a ^ 2) ^ 3) (Ioi (-1)) :=
          ContinuousOn.div continuousOn_const hq.continuousOn fun s hs =>
            pow_ne_zero 3 (Pch_pos hn hB.a12 hs).1.ne'
        exact this.div_const _
      exact (hp.div hP hP0).sub (hl.pow 2)
    have h2 : ContinuousOn (ex2 a v) (Ioi (-1)) := by
      cases v with
      | plain => exact continuousOn_const
      | front => exact continuousOn_const
      | lat j =>
        have hS : ∀ s : ℝ, √(mm a ^ 2 + (s + R0 a - a) ^ 2) ^ 3 ≠ 0 := fun s =>
          pow_ne_zero 3 (Real.sqrt_pos.2 (by positivity)).ne'
        have h3 : Continuous fun s : ℝ => (s + R0 a) ^ 2 :=
          (continuous_id.add continuous_const).pow 2
        have h4 : Continuous fun s : ℝ => s + R0 a - a :=
          (continuous_id.add continuous_const).sub continuous_const
        have h5 : Continuous fun s : ℝ => √(mm a ^ 2 + (s + R0 a - a) ^ 2) ^ 3 :=
          ((continuous_const.add (h4.pow 2)).sqrt).pow 3
        have : ContinuousOn (fun s : ℝ => 500 * c0 * (-(1 / (s + R0 a) ^ 2)
            - (s + R0 a - a) / √(mm a ^ 2 + (s + R0 a - a) ^ 2) ^ 3)) (Ioi (-1)) := by
          refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
          · exact (ContinuousOn.div continuousOn_const h3.continuousOn
              fun s hs => pow_ne_zero 2 (hne s hs)).neg
          · exact ContinuousOn.div h4.continuousOn h5.continuousOn fun s _ => hS s
        exact this
    exact ((continuous_ke2 c hm).continuousOn.add (h1.const_smul (k : ℝ))).add h2

/-- `slO` is `κ'`. -/
theorem slO_eq (c : Ch) {a t : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n) (ht : -1 < t) :
    slO c a k v t = kap1 c a k v t := by
  unfold slO kap1
  rw [(hasDerivAt_logP hn hB.a12 ht).1.deriv]
  cases v <;> rfl

/-- The derivative of `slO` is `κ''`. -/
theorem deriv_slO (c : Ch) {a t : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n)
    (ht : -1 < t) : deriv (slO c a k v) t = kap2 c a k v t := by
  have e : slO c a k v =ᶠ[𝓝 t] kap1 c a k v := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using slO_eq c hB hn k v hs
  have h := d2_kap c hB hn k v ht
  have e' : deriv (kap c a k v) =ᶠ[𝓝 t] kap1 c a k v := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using (d2_kap c hB hn k v hs).d1
  rw [e.deriv_eq, ← e'.deriv_eq]
  exact h.d2

/-- (6.4) for an own electron. -/
theorem kap_bounds (c : Ch) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) {a : ℝ} (hB : Big a)
    (hC1 : c.C1 / a ≤ 1 / 10 ^ 6) (hC3 : c.C3 / mm a ≤ 1 / 10 ^ 6) (hn : 1 ≤ n) {k : ℕ}
    (hk : k ≤ n) (v : Ver n) {t : ℝ} (ht : 0 ≤ t) :
    ke1 c a t + ex1 a v t ≤ kap1 c a k v t ∧ 0 ≤ ex1 a v t ∧ 0 ≤ kap1 c a k v t ∧
      kap1 c a k v t ≤ 1 / 6400 ∧ |kap2 c a k v t| ≤ kap1 c a k v t / 6400 := by
  have hm : 0 < mm a := lt_of_lt_of_le (by positivity) hB.m12
  have hR : 0 < R0 a := lt_of_lt_of_le (by positivity) hB.r0
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have hm' : 1 / mm a ≤ 1 / 10 ^ 12 := one_div_le_one_div_of_le (by positivity) hB.m12
  have hR' : 1 / R0 a ≤ 1 / 10 ^ 5 := one_div_le_one_div_of_le (by positivity) hB.r0
  obtain ⟨e1, e2, e3⟩ := ke_bounds c hB h1 h3 t
  obtain ⟨p1, p2, p3⟩ := lP_bounds (n := n) hn hB.a12 ht
  obtain ⟨l1, l2, l3⟩ := kl_bounds (a := a) hm hR ht
  have e0 : 0 ≤ ke1 c a t := le_trans (div_nonneg h1 ha.le) e1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hkp : (k : ℝ) * lP1 n a t ≤ 1 / 20000 := by
    refine (mul_le_mul hkn p2 p1 hn0.le).trans (le_of_eq ?_)
    field_simp
  have hkp0 : 0 ≤ (k : ℝ) * lP1 n a t := mul_nonneg hk0 p1
  have hx : 0 ≤ ex1 a v t ∧ ex1 a v t ≤ 1 / 40000 ∧ |ex2 a v t| ≤ ex1 a v t / 6400 := by
    cases v with
    | plain => simp [ex1, ex2]
    | front => norm_num [ex1, ex2, c0]
    | lat j =>
      have h4 : 1 / R0 a + 1 / mm a ≤ 1 / 10 ^ 4 := by
        refine (add_le_add hR' hm').trans (by norm_num)
      refine ⟨l1, l2.trans ?_, l3.trans ?_⟩
      · have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 500 * c0 by norm_num [c0])
        exact this.trans (by norm_num [c0])
      · have := mul_le_mul_of_nonneg_right h4 l1
        show _ ≤ kl1 a t / 6400
        linarith
  obtain ⟨x0, x1, x2⟩ := hx
  have hC3' : 2 * c.C3 / mm a ≤ 2 / 10 ^ 6 := by
    rw [mul_div_assoc]; linarith
  have hke : |ke2 c a t| ≤ ke1 c a t / 6400 := by
    refine e3.trans ?_
    have h5 : 1 / mm a + 1 / 12800 ≤ 1 / 6400 := by
      have : (1 : ℝ) / 10 ^ 12 ≤ 1 / 12800 := one_div_le_one_div_of_le (by norm_num) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h5 e0
    linarith
  have hlp : |(k : ℝ) * lP2 n a t| ≤ (k : ℝ) * lP1 n a t / 6400 := by
    rw [abs_mul, abs_of_nonneg hk0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (p3.trans (by linarith)) hk0
  unfold kap1 kap2
  refine ⟨by linarith, x0, by linarith, by linarith, ?_⟩
  refine (abs_add_three _ _ _).trans ?_
  linarith

end OneE

end Results.Exchange
