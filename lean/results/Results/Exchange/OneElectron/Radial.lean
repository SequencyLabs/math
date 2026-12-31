import Results.Exchange.OneElectron.Slope
import Results.Exchange.Residence

/-! Package B13, helpers: the radial part `κ(τ) + A_0 τ_s`, and `τ + R_0` against `r`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

variable {n : ℕ}

/-- `τ_R` is `C²` on `(0, ∞)`. -/
theorem d2_tau {R r : ℝ} (hR : 5 ≤ R) (hr : 0 < r) :
    D2 (tau R) r (tau1 R r)
      (2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R)) := by
  refine D2.of_open (k := tau R) (k1 := tau1 R)
    (k2 := fun r => 2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R)) (s := Ioi 0)
    isOpen_Ioi (fun s hs => (tau_deriv hR hs).1) (fun s hs => (tau_deriv hR hs).2) ?_ hr
  have h1 : ContinuousOn (tau1 R) (Ioi 0) := fun s hs =>
    (tau_deriv hR hs).2.continuousAt.continuousWithinAt
  have h2 : Continuous (wR R) := by unfold wR; fun_prop
  refine ((h1.const_smul (2 : ℝ)).sub ?_).sub
    ((h2.continuousOn.sub continuousOn_const).const_smul (2 : ℝ))
  exact ContinuousOn.div (h1.const_smul (2 : ℝ)) continuousOn_id fun s hs => (mem_Ioi.1 hs).ne'

/-- `0 ≤ τ_R' ≤ 2` beyond `R`. -/
theorem tau1_le_two {R r : ℝ} (hR : 5 ≤ R) (hr : R ≤ r) : 0 ≤ tau1 R r ∧ tau1 R r ≤ 2 := by
  have h0 : 0 < r := by linarith
  refine ⟨(tau1_bounds hR h0).1, ?_⟩
  rw [tau1_eq hR hr]
  have hc := (cR_bounds hR).1
  have h1 : 1 / r ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 1 / (2 * r ^ 2) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h3 : 0 ≤ 1 / r := one_div_nonneg.2 h0.le
  have h4 : 0 ≤ 1 / (2 * r ^ 2) := by positivity
  have := mul_le_mul_of_nonneg_right (by linarith : 1 - cR R ≤ 1)
    (by linarith : 0 ≤ 1 + 1 / r + 1 / (2 * r ^ 2))
  linarith

/-- `c_R` is small for both radii used. -/
theorem cR_small {a : ℝ} (hB : Big a) : (0 ≤ cR (R0 a) ∧ cR (R0 a) ≤ 1 / 1000) ∧
    0 ≤ cR (Rs a) ∧ cR (Rs a) ≤ 1 / 2 := by
  have h0 : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hs : (5 : ℝ) ≤ Rs a := le_trans (by norm_num) hB.rs
  have key : ∀ R : ℝ, 5 ≤ R → 0 ≤ cR R ∧ cR R ≤ 8 / (R + 1) := by
    intro R hR
    obtain ⟨c0', c1⟩ := cR_bounds hR
    refine ⟨c0'.le, c1.trans ?_⟩
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (Real.add_one_le_exp R)
  obtain ⟨a1, a2⟩ := key _ h0
  obtain ⟨b1, b2⟩ := key _ hs
  refine ⟨⟨a1, a2.trans ?_⟩, b1, b2.trans ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith [hB.r0]
  · rw [div_le_iff₀ (by linarith)]; linarith [hB.rs]

/-- The radial part for `r ≥ R_0`: its gradient and the gain. -/
theorem jet_K (c : Ch) {a : ℝ} (hB : Big a) (hn : 1 ≤ n) (k : ℕ) (v : Ver n) {ci y : E3}
    (hy : y ≠ ci) (hr : R0 a ≤ ‖y - ci‖) (hτ : 0 ≤ tau (R0 a) ‖y - ci‖)
    (k0 : 0 ≤ kap1 c a k v (tau (R0 a) ‖y - ci‖))
    (k1 : kap1 c a k v (tau (R0 a) ‖y - ci‖) ≤ 1 / 6400)
    (k2 : |kap2 c a k v (tau (R0 a) ‖y - ci‖)|
      ≤ kap1 c a k v (tau (R0 a) ‖y - ci‖) / 6400) :
    ∃ F l, Jet (fun z => kap c a k v (tau (R0 a) ‖z - ci‖) + A0 a * tau (Rs a) ‖z - ci‖) y
        (F • nv ci y) l ∧
      0 ≤ F ∧ F ≤ 2 * kap1 c a k v (tau (R0 a) ‖y - ci‖) + 2 * A0 a ∧
      (3 / 4 - cR (R0 a)) * kap1 c a k v (tau (R0 a) ‖y - ci‖) ≤ Lq (nv ci y) (F • nv ci y) l := by
  have h0 : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hs : (5 : ℝ) ≤ Rs a := le_trans (by norm_num) hB.rs
  have hr0 : 0 < ‖y - ci‖ := by linarith
  have hrs : Rs a ≤ ‖y - ci‖ := hB.rsr.trans hr
  have H := ((jet_radial hy (d2_tau h0 hr0)).comp (d2_kap c hB hn k v
    (lt_of_lt_of_le neg_one_lt_zero hτ))).add ((jet_radial hy (d2_tau hs hr0)).const_mul (A0 a))
  obtain ⟨t0, t2⟩ := tau1_le_two h0 hr
  obtain ⟨s0, s2⟩ := tau1_le_two hs hrs
  have w1 : wR (R0 a) ‖y - ci‖ = 1 := min_eq_left (Real.one_le_exp (by linarith))
  have w2 : wR (Rs a) ‖y - ci‖ = 1 := min_eq_left (Real.one_le_exp (by linarith))
  obtain ⟨⟨c00, c01⟩, cs0, cs1⟩ := cR_small hB
  have hgain := (gain h0 hr0 k0 k1 k2).1
  rw [w1] at hgain
  set r := ‖y - ci‖ with hrdef
  set τ := tau (R0 a) r
  set K1 := kap1 c a k v τ
  set K2 := kap2 c a k v τ
  set T := tau1 (R0 a) r
  set S := tau1 (Rs a) r
  have hA := hB.a0p
  have hA1 := hB.a0
  refine ⟨K1 * T + A0 a * S, _, H.of_eq (g' := (K1 * T + A0 a * S) • nv ci y)
    (l' := K1 * (2 * T - 2 * (1 - cR (R0 a))) + K2 * T ^ 2
      + A0 a * (2 * S - 2 * (1 - cR (Rs a)))) (by module) ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_nv hy, mul_one, Real.norm_eq_abs, sq_abs, w1, w2]
    ring
  · exact add_nonneg (mul_nonneg k0 t0) (mul_nonneg hA.le s0)
  · have h3 := mul_le_mul_of_nonneg_left t2 k0
    have h4 := mul_le_mul_of_nonneg_left s2 hA.le
    linarith
  · have e : Lq (nv ci y) ((K1 * T + A0 a * S) • nv ci y)
        (K1 * (2 * T - 2 * (1 - cR (R0 a))) + K2 * T ^ 2
          + A0 a * (2 * S - 2 * (1 - cR (Rs a))))
        = (K1 * (1 - cR (R0 a)) - 1 / 2 * (K2 + K1 ^ 2) * T ^ 2)
          + A0 a * (1 - cR (Rs a) - K1 * T * S - A0 a * S ^ 2 / 2) := by
      unfold Lq
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_nv hy, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have h5 : K1 * T * S ≤ 1 / 1600 := by
      have := mul_le_mul (mul_le_mul k1 t2 t0 (by norm_num)) s2 s0 (by norm_num)
      exact this.trans (by norm_num)
    have h6 : A0 a * S ^ 2 ≤ 1 / 100 := by
      have := mul_le_mul hA1 (pow_le_pow_left₀ s0 s2 2) (sq_nonneg _) (by norm_num)
      exact this.trans (by norm_num)
    have h7 : 0 ≤ A0 a * (1 - cR (Rs a) - K1 * T * S - A0 a * S ^ 2 / 2) :=
      mul_nonneg hA.le (by linarith)
    rw [e]; linarith

/-- `τ + R_0` is close to `r`. -/
theorem eventually_shift : ∀ᶠ a : ℝ in atTop, ∀ r : ℝ, R0 a ≤ r →
    0 ≤ tau (R0 a) r ∧ |tau (R0 a) r + R0 a - r| ≤ (mm a + |r - a|) / 10 ∧
      tau (R0 a) r + R0 a - r ≤ r / R0 a + R0 a / 100 := by
  obtain ⟨A, hA⟩ := tau_size
  have h1 : ∀ᶠ a : ℝ in atTop, 100 * A ≤ mm a := tendsto_mm.eventually_ge_atTop _
  have h2 : ∀ᶠ a : ℝ in atTop, 100 * A ≤ R0 a :=
    (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).eventually_ge_atTop _
  have h3 : ∀ᶠ a : ℝ in atTop, Real.log a ≤ mm a / 200 := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 25)).def
      (by norm_num : (0 : ℝ) < 1 / 200)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with a ha h0
    have := le_trans (le_abs_self _) ha
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)] at this
    unfold mm; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_log_le (ε := 1 / 100) (by norm_num))
  filter_upwards [eventually_big, h1, h2, h3, eventually_ge_atTop N] with a hB h1 h2 h3 h4 r hr
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have h0 : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hR1 : (1 : ℝ) ≤ R0 a := le_trans (by norm_num) h0
  have hr0 : 0 < r := by linarith
  have hm : (10 : ℝ) ^ 12 ≤ mm a := hB.m12
  obtain ⟨t0, tl, tu, -⟩ := hA (R0 a) r h0 hr0.le
  have hmax : max (r - R0 a) 0 = r - R0 a := max_eq_left (by linarith)
  have hmax' : max 1 (r / R0 a) = r / R0 a :=
    max_eq_right (by rw [le_div_iff₀ (by linarith)]; linarith)
  rw [hmax] at tl tu
  rw [hmax'] at tu
  have hlogr : Real.log (r / R0 a) ≤ r / R0 a := Real.log_le_self (by positivity)
  have hcR : cR (R0 a) ≤ 8 / a ^ 3 := by
    have e : Real.exp (R0 a) = a ^ 3 := by
      rw [R0, show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num,
        Real.exp_natCast_mul, Real.exp_log ha]
    have := (cR_bounds h0).2
    rwa [Real.exp_neg, e, ← div_eq_mul_inv] at this
  have hc0 := (cR_bounds h0).1
  refine ⟨t0, abs_le.2 ⟨?_, ?_⟩, by linarith⟩
  · have h5 : cR (R0 a) * (r - R0 a) ≤ (mm a + |r - a|) / 100 + 8 / a ^ 2 := by
      have h6 : r - R0 a ≤ mm a + |r - a| + a := by
        have := le_abs_self (r - a)
        linarith
      have h7 : cR (R0 a) * (r - R0 a) ≤ 8 / a ^ 3 * (mm a + |r - a| + a) :=
        mul_le_mul hcR h6 (by linarith) (by positivity)
      have h8 : 8 / a ^ 3 ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (10 : ℝ) ^ 12 ≤ a ^ 3 := hB.a12.trans (le_self_pow₀ (le_trans (by norm_num) hB.a12)
          (by norm_num))
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8
        (add_nonneg (by linarith : 0 ≤ mm a) (abs_nonneg (r - a)))
      have e : 8 / a ^ 3 * (mm a + |r - a| + a) = 8 / a ^ 3 * (mm a + |r - a|) + 8 / a ^ 2 := by
        field_simp
      linarith
    have h10 : 8 / a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (10 : ℝ) ^ 12 ≤ a ^ 2 := hB.a12.trans (le_self_pow₀ (le_trans (by norm_num) hB.a12)
        (by norm_num))
      linarith
    linarith [abs_nonneg (r - a)]
  · have h5 : Real.log (r / R0 a) ≤ mm a / 100 + |r - a| / 50 := by
      have h6 : Real.log (r / R0 a) ≤ Real.log r :=
        Real.log_le_log (by positivity) (div_le_self hr0.le hR1)
      rcases le_or_gt r (2 * a) with h | h
      · have h7 : Real.log r ≤ Real.log (2 * a) := Real.log_le_log hr0 h
        rw [Real.log_mul two_ne_zero ha.ne'] at h7
        have h8 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        linarith [abs_nonneg (r - a)]
      · have h7 := hN r (by linarith)
        have h8 : r / 2 ≤ |r - a| := le_trans (by linarith) (le_abs_self _)
        linarith
    linarith [abs_nonneg (r - a)]

/-- The lower bound for `k_e'` in terms of `r`. -/
theorem ke1_lower (c : Ch) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) {a r τ : ℝ} (hm : 0 < mm a)
    (hs : |τ + R0 a - r| ≤ (mm a + |r - a|) / 10) :
    c.C1 / a + c.C3 / 2 / (mm a ^ 2 + (r - a) ^ 2)
      + c.C3 / 4 * (if a - 2 * mm a ≤ r then 1 / (mm a + max (r - a) 0) else 0)
      ≤ ke1 c a τ := by
  obtain ⟨e1, e2⟩ := abs_le.1 hs
  set m := mm a with hmdef
  have hk : ke1 c a τ = c.C1 / a + c.C3 / (m ^ 2 + (a - (τ + R0 a)) ^ 2)
      + c.C3 * sig ((τ + R0 a - a + 3 * m) / m) / √(m ^ 2 + max (τ + R0 a - a) 0 ^ 2) := rfl
  have A : c.C3 / 2 / (m ^ 2 + (r - a) ^ 2) ≤ c.C3 / (m ^ 2 + (a - (τ + R0 a)) ^ 2) := by
    have h4 : m ^ 2 + (a - (τ + R0 a)) ^ 2 ≤ 2 * (m ^ 2 + (r - a) ^ 2) := by
      have h5 : |a - (τ + R0 a)| ≤ 11 / 10 * |r - a| + m / 10 := by
        have : a - (τ + R0 a) = -(r - a) + -(τ + R0 a - r) := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg]
        linarith
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rw [sq_abs] at h6
      nlinarith [sq_abs (r - a), abs_nonneg (r - a), sq_nonneg (|r - a| - m)]
    have h7 : c.C3 / 2 / (m ^ 2 + (r - a) ^ 2) = c.C3 / (2 * (m ^ 2 + (r - a) ^ 2)) := by
      rw [div_div]
    rw [h7]
    exact div_le_div_of_nonneg_left h3 (by positivity) h4
  have B : c.C3 / 4 * (if a - 2 * m ≤ r then 1 / (m + max (r - a) 0) else 0)
      ≤ c.C3 * sig ((τ + R0 a - a + 3 * m) / m) / √(m ^ 2 + max (τ + R0 a - a) 0 ^ 2) := by
    split_ifs with h
    swap
    · rw [mul_zero]
      exact div_nonneg (mul_nonneg h3 (sig_mem _).1) (Real.sqrt_nonneg _)
    have hs2 : 1 / 2 ≤ sig ((τ + R0 a - a + 3 * m) / m) := by
      have h4 : 7 / 10 ≤ (τ + R0 a - a + 3 * m) / m := by
        rw [le_div_iff₀ hm]
        rcases le_total (r - a) 0 with h5 | h5
        · rw [abs_of_nonpos h5] at e1; linarith
        · rw [abs_of_nonneg h5] at e1; linarith
      have h6 : (7 / 10 : ℝ) ≤ clamp ((τ + R0 a - a + 3 * m) / m) :=
        le_trans (le_min h4 (by norm_num)) (le_max_right _ _)
      rw [sig_eq_clamp]
      obtain ⟨-, p1⟩ := clamp_mem ((τ + R0 a - a + 3 * m) / m)
      generalize clamp ((τ + R0 a - a + 3 * m) / m) = p at h6 p1 ⊢
      have h7 : (7 / 10 : ℝ) ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (by norm_num) h6 3
      have h8 : 1 ≤ 10 - 15 * p + 6 * p ^ 2 := by nlinarith [sq_nonneg (p - 1)]
      have h9 : 3 / 2 ≤ 10 - 15 * p + 6 * p ^ 2 ∨ 8 / 10 ≤ p := by
        rcases le_or_gt (8 / 10) p with h | h
        · exact Or.inr h
        · exact Or.inl (by nlinarith)
      rcases h9 with h9 | h9
      · have := mul_le_mul h7 h9 (by norm_num) (by positivity)
        exact le_trans (by norm_num) this
      · have h10 : (8 / 10 : ℝ) ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (by norm_num) h9 3
        have := mul_le_mul h10 h8 zero_le_one (by positivity)
        exact le_trans (by norm_num) this
    have hS : √(m ^ 2 + max (τ + R0 a - a) 0 ^ 2) ≤ 2 * (m + max (r - a) 0) := by
      have h4 : max (τ + R0 a - a) 0 ≤ 11 / 10 * max (r - a) 0 + 3 / 10 * m := by
        refine max_le ?_ (by have := le_max_right (r - a) 0; linarith)
        rcases le_total (r - a) 0 with h5 | h5
        · rw [abs_of_nonpos h5] at e2
          rw [max_eq_right h5]; linarith
        · rw [abs_of_nonneg h5] at e2
          rw [max_eq_left h5]; linarith
      have h6 : 0 ≤ max (r - a) 0 := le_max_right _ _
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have h7 := pow_le_pow_left₀ (le_max_right _ _) h4 2
      nlinarith [sq_nonneg (max (r - a) 0), mul_nonneg h6 hm.le]
    have hS0 : 0 < √(m ^ 2 + max (τ + R0 a - a) 0 ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h8 : 0 < m + max (r - a) 0 := by
      have := le_max_right (r - a) 0
      linarith
    have e : c.C3 / 4 * (1 / (m + max (r - a) 0))
        = c.C3 * (1 / 2) / (2 * (m + max (r - a) 0)) := by
      field_simp; ring
    rw [e]
    exact div_le_div₀ (mul_nonneg h3 (sig_mem _).1) (mul_le_mul_of_nonneg_left hs2 h3) hS0 hS
  rw [hk]; linarith

end Results.Exchange.OneE
