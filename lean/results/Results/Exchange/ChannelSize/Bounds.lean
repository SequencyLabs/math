import Results.Exchange.ChannelSize.Good

/-! Sizes of the factors of the channels (part of package B15). -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Results.Exchange
namespace ChanSize

variable {n : ℕ}

/-- The part of `k_e'` near `r = a` is at most `6 C₃/(x + 4m)` for `x = τ + R₀ - a ≥ -3m`. -/
theorem third_le {C3 m x : ℝ} (h3 : 0 ≤ C3) (hm : 0 < m) (hx : -(3 * m) ≤ x) :
    C3 * sig ((x + 3 * m) / m) / √(m ^ 2 + max x 0 ^ 2) ≤ 6 * C3 / (x + 4 * m) := by
  have s1' := (Chan.sig_mem ((x + 3 * m) / m)).2
  have q : 0 < √(m ^ 2 + max x 0 ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg _))
  have d : 0 < x + 4 * m := by linarith
  have key : x + 4 * m ≤ 6 * √(m ^ 2 + max x 0 ^ 2) := by
    rcases le_total x 0 with h | h
    · have : m ≤ √(m ^ 2 + max x 0 ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      linarith
    · rw [max_eq_left h]
      have : (x + 4 * m) / 6 ≤ √(m ^ 2 + x ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg (x - 4 * m), sq_nonneg x, sq_nonneg m]
      linarith
  rw [div_le_div_iff₀ q d]
  have h1 : C3 * sig ((x + 3 * m) / m) ≤ C3 := mul_le_of_le_one_right h3 s1'
  have h2 := mul_le_mul h1 key d.le h3
  linarith

/-- The size of `k_e`. -/
theorem ke_bound {c : Ch} {a T : ℝ} (h : Large a) (h3 : 0 ≤ c.C3) (hT : 0 ≤ T) :
    ke c a T ≤ c.C1 * T / a + 4 * c.C3
      + 6 * c.C3 * Real.log (4 + max (T + R0 a - a) 0 / mm a) := by
  have ha := h.pos
  have hm : 0 < mm a := lt_of_lt_of_le (by norm_num) h.m_ge
  have hm1 : 1 ≤ mm a := le_trans (by norm_num) h.m_ge
  have hR : 0 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have hRm : R0 a ≤ mm a := by unfold R0; linarith [h.log_m, h.log_ge]
  set f2 : ℝ → ℝ := fun t => c.C3 / (mm a ^ 2 + (a - (t + R0 a)) ^ 2) with hf2
  set f3 : ℝ → ℝ := fun t => c.C3 * sig ((t + R0 a - a + 3 * mm a) / mm a)
    / √(mm a ^ 2 + max (t + R0 a - a) 0 ^ 2) with hf3
  have c2 : Continuous f2 := by
    refine continuous_const.div ?_ fun t =>
      (add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg _)).ne'
    exact continuous_const.add ((continuous_const.sub (continuous_id.add continuous_const)).pow 2)
  have c3 : Continuous f3 := by
    have e : f3 = fun t => ke1 c a t - c.C1 / a - f2 t := by
      funext t; simp only [hf2, hf3, ke1]; ring
    rw [e]
    exact ((contDiff_ke1 c ha).continuous.sub continuous_const).sub c2
  have split : ke c a T
      = c.C1 / a * T + (∫ t in (0 : ℝ)..T, f2 t) + ∫ t in (0 : ℝ)..T, f3 t := by
    have e : ke c a T = ∫ t in (0 : ℝ)..T, (c.C1 / a + f2 t + f3 t) := rfl
    rw [e, intervalIntegral.integral_add ((continuous_const.fun_add c2).intervalIntegrable _ _)
      (c3.intervalIntegrable _ _), intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T]
  have I2 : (∫ t in (0 : ℝ)..T, f2 t) ≤ 4 * c.C3 := by
    set F : ℝ → ℝ := fun t => c.C3 / mm a * Real.arctan ((t + R0 a - a) / mm a) with hF
    have hd : ∀ t : ℝ, HasDerivAt F (f2 t) t := by
      intro t
      have h0 := ((((hasDerivAt_id t).add_const (R0 a)).sub_const a).div_const (mm a)).arctan
      refine (h0.const_mul (c.C3 / mm a)).congr_deriv ?_
      have e : (a - (t + R0 a)) ^ 2 = (t + R0 a - a) ^ 2 := by ring
      simp only [hf2, id_eq, e]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (c2.intervalIntegrable _ _)]
    have u := Real.arctan_lt_pi_div_two ((T + R0 a - a) / mm a)
    have l := Real.neg_pi_div_two_lt_arctan ((0 + R0 a - a) / mm a)
    have k : c.C3 / mm a ≤ c.C3 := div_le_self h3 hm1
    have k0 : 0 ≤ c.C3 / mm a := div_nonneg h3 hm.le
    have p := Real.pi_le_four
    simp only [hF, ← mul_sub]
    calc _ ≤ c.C3 / mm a * 4 := mul_le_mul_of_nonneg_left (by linarith) k0
      _ ≤ 4 * c.C3 := by linarith
  have L0 : 0 ≤ Real.log (4 + max (T + R0 a - a) 0 / mm a) := by
    have : 0 ≤ max (T + R0 a - a) 0 / mm a := div_nonneg (le_max_right _ _) hm.le
    exact Real.log_nonneg (by linarith)
  have I3 : (∫ t in (0 : ℝ)..T, f3 t)
      ≤ 6 * c.C3 * Real.log (4 + max (T + R0 a - a) 0 / mm a) := by
    set t0 : ℝ := a - 3 * mm a - R0 a with ht0
    have t00 : 0 ≤ t0 := by linarith [h.m_le]
    have zero : ∀ b, 0 ≤ b → b ≤ t0 → ∫ t in (0 : ℝ)..b, f3 t = 0 := by
      intro b b0 b1
      have : ∫ t in (0 : ℝ)..b, f3 t = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le b0] at ht
        have : (t + R0 a - a + 3 * mm a) / mm a ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hm.le
        simp only [hf3, Chan.sig_of_nonpos this, mul_zero, zero_div]
      rw [this, intervalIntegral.integral_zero]
    rcases le_total T t0 with hc | hc
    · rw [zero T hT hc]
      exact mul_nonneg (mul_nonneg (by norm_num) h3) L0
    have pos : ∀ t ∈ uIcc t0 T, 0 < t + R0 a - a + 4 * mm a := by
      intro t ht
      rw [uIcc_of_le hc] at ht
      linarith [ht.1]
    set G : ℝ → ℝ := fun t => 6 * c.C3 * Real.log (t + R0 a - a + 4 * mm a) with hG
    have hd : ∀ t ∈ uIcc t0 T, HasDerivAt G (6 * c.C3 / (t + R0 a - a + 4 * mm a)) t := by
      intro t ht
      have h0 := ((((hasDerivAt_id t).add_const (R0 a)).sub_const a).add_const (4 * mm a)).log
        (pos t ht).ne'
      refine (h0.const_mul (6 * c.C3)).congr_deriv ?_
      simp only [id_eq, mul_one_div]
    have gi : IntervalIntegrable (fun t => 6 * c.C3 / (t + R0 a - a + 4 * mm a)) volume t0 T :=
      (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
        fun t ht => (pos t ht).ne').intervalIntegrable
    have le : (∫ t in t0..T, f3 t) ≤ G T - G t0 := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd gi]
      refine intervalIntegral.integral_mono_on hc (c3.intervalIntegrable _ _) gi fun t ht => ?_
      exact third_le h3 hm (by linarith [ht.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (c3.intervalIntegrable 0 t0)
      (c3.intervalIntegrable t0 T), zero t0 t00 le_rfl, zero_add]
    refine le.trans ?_
    have e0 : t0 + R0 a - a + 4 * mm a = mm a := by rw [ht0]; ring
    have pT : 0 < T + R0 a - a + 4 * mm a := pos T right_mem_uIcc
    simp only [hG, e0, ← mul_sub]
    rw [← Real.log_div pT.ne' hm.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos pT hm) ?_)
      (mul_nonneg (by norm_num) h3)
    rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
    linarith [le_max_left (T + R0 a - a) 0]
  rw [split, show c.C1 * T / a = c.C1 / a * T by ring]
  linarith

/-- `log x ≤ log a + y/a` if `0 < x ≤ a + y`. -/
theorem log_le_log_add {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≤ a + y) :
    Real.log x ≤ Real.log a + y / a := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h1
  have h2 : x / a ≤ 1 + y / a := by
    rw [div_le_iff₀ ha, add_mul, one_mul, div_mul_cancel₀ _ ha.ne']; exact h
  linarith

/-- The common constant. -/
def Aown (c : Ch) : ℝ := 3 * c.C1 + 40 * c.C3 + 10

/-- The integrals of an own electron, without a loss. -/
theorem own_bound {c : Ch} {a r : ℝ} (h : Large a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) (hr : 0 ≤ r) :
    ke c a (tau (R0 a) r) + A0 a * tau (Rs a) r
      ≤ Aown c + Aown c * (r / a) + Aown c * Real.log (1 + max (r - a) 0 / mm a) := by
  have ha := h.pos
  have hm : 0 < mm a := lt_of_lt_of_le (by norm_num) h.m_ge
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have hRs : 10 ≤ Rs a := h.Rs_ge
  set T := tau (R0 a) r with hTd
  have T0 : 0 ≤ T := Chan.tau_nonneg _ hr
  have hT := Chan.tau_le hR hr
  rw [← hTd] at hT
  have m1 : 0 < max 1 r := lt_of_lt_of_le one_pos (le_max_left _ _)
  have lr : Real.log (max 1 r) ≤ r := by
    have := Real.log_le_sub_one_of_pos m1
    have : max 1 r ≤ 1 + r := max_le (by linarith) (by linarith)
    linarith
  have la : Real.log (max 1 r) ≤ Real.log a + r / a :=
    log_le_log_add ha m1 (max_le (by linarith [h.a_ge]) (by linarith [h.a_ge]))
  set u := max (r - a) 0 / mm a with hu
  set v := r / a with hv
  have u0 : 0 ≤ u := div_nonneg (le_max_right _ _) hm.le
  have v0 : 0 ≤ v := div_nonneg hr ha.le
  have X : max (T + R0 a - a) 0 / mm a ≤ u + 1 + v := by
    have l0 : 0 ≤ Real.log (max 1 r) := Real.log_nonneg (le_max_left _ _)
    have e : R0 a = 3 * Real.log a := rfl
    have b : max (T + R0 a - a) 0 ≤ max (r - a) 0 + 4 * Real.log a + v + 1 := by
      refine max_le ?_ ?_
      · linarith [le_max_left (r - a) 0]
      · linarith [le_max_right (r - a) 0, h.log_ge]
    rw [div_le_iff₀ hm]
    have um : u * mm a = max (r - a) 0 := by rw [hu, div_mul_cancel₀ _ hm.ne']
    have vm : v ≤ v * mm a := le_mul_of_one_le_right v0 (le_trans (by norm_num) h.m_ge)
    have lm : 4 * Real.log a + 1 ≤ mm a := by linarith [h.log_m, h.log_ge]
    rw [add_mul, add_mul, one_mul, um]
    linarith
  have L : Real.log (4 + max (T + R0 a - a) 0 / mm a) ≤ 4 + Real.log (1 + u) + v := by
    have p : 0 ≤ max (T + R0 a - a) 0 / mm a := div_nonneg (le_max_right _ _) hm.le
    have le : 4 + max (T + R0 a - a) 0 / mm a ≤ 5 * ((1 + u) * (1 + v)) := by
      nlinarith [mul_nonneg u0 v0]
    have h5 := Real.log_le_log (by linarith) le
    have u1 : (0 : ℝ) < 1 + u := by linarith
    have v1 : (0 : ℝ) < 1 + v := by linarith
    rw [Real.log_mul (by norm_num) (mul_pos u1 v1).ne', Real.log_mul u1.ne' v1.ne'] at h5
    have l5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    have lv := Real.log_le_sub_one_of_pos v1
    linarith
  have K := ke_bound (c := c) h h3 T0
  have T2 : T ≤ 2 * r + 1 := by linarith
  have c1 : c.C1 * T / a ≤ 2 * c.C1 * v + c.C1 := by
    rw [div_le_iff₀ ha]
    have e : (2 * c.C1 * v + c.C1) * a = c.C1 * (2 * r + a) := by
      rw [hv]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [h.a_ge]) h1
  have As : A0 a * tau (Rs a) r ≤ 2 * v + 1 := by
    have t1 := Chan.tau_le hRs hr
    have t0 := Chan.tau_nonneg (Rs a) hr
    have A1 : A0 a ≤ a⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.a_ge]) (by norm_num)
    have A00 : 0 ≤ A0 a := Real.rpow_nonneg ha.le _
    have h2 := mul_le_mul A1 (show tau (Rs a) r ≤ 2 * r + 1 by linarith) t0 (inv_nonneg.2 ha.le)
    have e : a⁻¹ * (2 * r + 1) = 2 * v + a⁻¹ := by rw [hv]; ring
    have : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.a_ge])
    linarith
  have lu : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have KL := mul_le_mul_of_nonneg_left L (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) h3)
  unfold Aown
  have p1 := mul_nonneg h1 v0
  have p2 := mul_nonneg h3 v0
  have p3 := mul_nonneg h1 lu
  have p4 := mul_nonneg h3 lu
  linarith

/-- The attraction and repulsion terms of one partner are at most `3 log a`. -/
theorem partner_le {a : ℝ} (h : Large a) {ci cj : E3} (hc : ‖ci - cj‖ = a) (y : E3) (r : ℝ) :
    -Real.log ((1 + xij ci cj a (star a ci y)) / (1 + 2 * a))
      + be a r * ell a (xij ci cj a y) - cusp ‖y - cj‖ ≤ 3 * Real.log a := by
  have ha := h.pos
  have hm : 0 ≤ mm a := le_trans (by norm_num) h.m_ge
  have ξ0 : 0 ≤ xij ci cj a y := Chan.xij_nonneg hc
  have ξs : 0 ≤ xij ci cj a (star a ci y) := Chan.xij_nonneg hc
  have l1 : -Real.log ((1 + xij ci cj a (star a ci y)) / (1 + 2 * a)) ≤ 2 * Real.log a := by
    have d : (0 : ℝ) < 1 + 2 * a := by linarith
    have n1 : (0 : ℝ) < 1 + xij ci cj a (star a ci y) := by linarith
    rw [Real.log_div n1.ne' d.ne']
    have h1 : 0 ≤ Real.log (1 + xij ci cj a (star a ci y)) := Real.log_nonneg (by linarith)
    have h2 : Real.log (1 + 2 * a) ≤ Real.log (a ^ 2) :=
      Real.log_le_log d (by nlinarith [h.a_ge])
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have l2 : be a r * ell a (xij ci cj a y) ≤ Real.log a := by
    have b1 : be a r ≤ 1 := (Chan.sig_mem _).2
    refine (mul_le_of_le_one_left (Chan.ell_nonneg hm ξ0) b1).trans ((Chan.ell_le hm ξ0).trans ?_)
    exact Real.log_le_log (by linarith) (by linarith [h.m_le, h.m_ge])
  have l3 := (Chan.cusp_mem (norm_nonneg (y - cj))).1
  linarith

/-- The number of partners is at most `2`. -/
theorem card_erase_le (hn : n ≤ 3) (i : Fin n) : ((Finset.univ.erase i).card : ℝ) ≤ 2 := by
  have : (Finset.univ.erase i).card ≤ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  exact_mod_cast this

/-- The constant of the factor bounds with a loss. -/
def Afac (c : Ch) : ℝ := 2 * Aown c + c.C1 + 12

/-- `logO ≤ -r + β + A' log a + A' r/a`. -/
theorem logO_le (hn : n ≤ 3) {c : Ch} {a : ℝ} (h : Large a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3)
    {C : Fin n → E3} (hC : Equi a C) {k : ℕ} (hk : k ≤ n) (i : Fin n) (v : Ver n) (y : E3) :
    logO c C a k i v y
      ≤ -‖y - C i‖ + betaO C a i v y + Afac c * Real.log a + Afac c * ‖y - C i‖ / a := by
  have ha := h.pos
  have hm : 0 < mm a := lt_of_lt_of_le (by norm_num) h.m_ge
  have hr := norm_nonneg (y - C i)
  have la : 600 ≤ Real.log a := h.log_ge
  have S : (∑ j ∈ Finset.univ.erase i,
      (-Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
        + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y) - cusp ‖y - C j‖)) ≤ 6 * Real.log a := by
    refine (Finset.sum_le_card_nsmul _ _ (3 * Real.log a) fun j hj => ?_).trans ?_
    · exact partner_le h (hC i j (Finset.ne_of_mem_erase hj).symm) y _
    · rw [nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right (card_erase_le hn i)
        (show 0 ≤ 3 * Real.log a by linarith)
      linarith
  have O := own_bound (c := c) h h1 h3 hr
  have lu : Real.log (1 + max (‖y - C i‖ - a) 0 / mm a) ≤ Real.log a + ‖y - C i‖ / a := by
    have p : 0 ≤ max (‖y - C i‖ - a) 0 / mm a := div_nonneg (le_max_right _ _) hm.le
    have q : max (‖y - C i‖ - a) 0 / mm a ≤ ‖y - C i‖ :=
      (div_le_self (le_max_right _ _) (le_trans (by norm_num) h.m_ge)).trans
        (max_le (by linarith) hr)
    exact log_le_log_add ha (by linarith) (by linarith [h.a_ge])
  have P : (k : ℝ) * Real.log (Pch n a (tau (R0 a) ‖y - C i‖)) ≤ 6 * Real.log a := by
    have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact i.elim0)
    have t0 := Chan.tau_nonneg (R0 a) hr
    have h2 := Chan.logP_le_two n1 (by linarith [h.a_ge] : (2 : ℝ) ≤ a) t0
    have h3' := Chan.logP_nonneg (n := n) (a := a) t0
    have k3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk.trans hn
    have := mul_le_mul k3 h2 h3' (by norm_num)
    linarith
  have A0' : 0 ≤ Aown c := by unfold Aown; linarith
  have v0 : 0 ≤ ‖y - C i‖ / a := div_nonneg hr ha.le
  have Au := mul_le_mul_of_nonneg_left lu A0'
  have F : Aown c ≤ Aown c * Real.log a := le_mul_of_one_le_right A0' (by linarith)
  have G : 2 * Aown c * (‖y - C i‖ / a) ≤ Afac c * (‖y - C i‖ / a) :=
    mul_le_mul_of_nonneg_right (by unfold Afac; linarith) v0
  have H : (2 * Aown c + 12) * Real.log a ≤ Afac c * Real.log a :=
    mul_le_mul_of_nonneg_right (by unfold Afac; linarith) (by linarith)
  unfold logO
  rw [mul_div_assoc (Afac c)]
  linarith

/-- `logQ ≤ -a - r + β' + A' log a + A' r/a`. -/
theorem logQ_le (hn : n ≤ 3) {c : Ch} {a : ℝ} (h : Large a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3)
    (C : Fin n → E3) {k : ℕ} (hk : k ≤ n) (i : Fin n) (v : Ver n) (y : E3) :
    logQ c C a k i v y
      ≤ -a - ‖y - C i‖ + betaW C a i v y + Afac c * Real.log a + Afac c * ‖y - C i‖ / a := by
  have ha := h.pos
  have hr := norm_nonneg (y - C i)
  have la : 600 ≤ Real.log a := h.log_ge
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have S : 0 ≤ ∑ l ∈ Finset.univ.erase i, cusp ‖y - C l‖ :=
    Finset.sum_nonneg fun l _ => (Chan.cusp_mem (norm_nonneg _)).1
  have P : (k : ℝ) * Real.log (Pch n a (tau (R0 a) ‖y - C i‖)) ≤ 6 * Real.log a := by
    have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact i.elim0)
    have t0 := Chan.tau_nonneg (R0 a) hr
    have h2 := Chan.logP_le_two n1 (by linarith [h.a_ge] : (2 : ℝ) ≤ a) t0
    have h3' := Chan.logP_nonneg (n := n) (a := a) t0
    have k3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk.trans hn
    have := mul_le_mul k3 h2 h3' (by norm_num)
    linarith
  have T : c.C1 * tau (R0 a) ‖y - C i‖ / a ≤ 2 * c.C1 * (‖y - C i‖ / a) + c.C1 := by
    have t1 := Chan.tau_le hR hr
    have m1 : 0 < max 1 ‖y - C i‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have lr : Real.log (max 1 ‖y - C i‖) ≤ ‖y - C i‖ := by
      have := Real.log_le_sub_one_of_pos m1
      have : max 1 ‖y - C i‖ ≤ 1 + ‖y - C i‖ := max_le (by linarith) (by linarith)
      linarith
    rw [div_le_iff₀ ha]
    have e : (2 * c.C1 * (‖y - C i‖ / a) + c.C1) * a = c.C1 * (2 * ‖y - C i‖ + a) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [h.a_ge]) h1
  have v0 : 0 ≤ ‖y - C i‖ / a := div_nonneg hr ha.le
  have G : 2 * c.C1 * (‖y - C i‖ / a) ≤ Afac c * (‖y - C i‖ / a) :=
    mul_le_mul_of_nonneg_right (by unfold Afac Aown; linarith) v0
  have H : (c.C1 + 6) * Real.log a ≤ Afac c * Real.log a :=
    mul_le_mul_of_nonneg_right (by unfold Afac Aown; linarith) (by linarith)
  have F : c.C1 ≤ c.C1 * Real.log a := le_mul_of_one_le_right h1 (by linarith)
  unfold logQ
  rw [mul_div_assoc (Afac c)]
  linarith

/-! ### The exponents `β` -/

/-- `β ≤ 4 c₀ r + 2 c₀` for an own electron. -/
theorem betaO_le {a : ℝ} (h : Large a) {C : Fin n → E3} (hC : Equi a C) (i : Fin n) (v : Ver n)
    (hv : v ≠ .lat i) (y : E3) : betaO C a i v y ≤ ‖y - C i‖ / 100 + 1 := by
  have ha := h.pos
  have hm : 0 < mm a := lt_of_lt_of_le (by norm_num) h.m_ge
  have hr := norm_nonneg (y - C i)
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have hR0 : 0 < R0 a := by linarith
  have c00 : 0 ≤ c0 := by norm_num [c0]
  have T0 := Chan.tau_nonneg (R0 a) hr
  have T2 : tau (R0 a) ‖y - C i‖ ≤ 2 * ‖y - C i‖ + 1 := by
    have t1 := Chan.tau_le hR hr
    have m1 : 0 < max 1 ‖y - C i‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := Real.log_le_sub_one_of_pos m1
    have : max 1 ‖y - C i‖ ≤ 1 + ‖y - C i‖ := max_le (by linarith) (by linarith)
    linarith
  cases v with
  | plain => simp only [betaO]; linarith
  | front =>
    have := mul_le_mul_of_nonneg_left T2 c00
    simp only [betaO, c0] at this ⊢
    linarith
  | lat j =>
    have ij : i ≠ j := fun e => hv (by rw [e])
    have E1 : exc (C i) (C j) a y ≤ 2 * ‖y - C i‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub y (C i) (C j)
      rw [hC i j ij] at h1
      unfold exc; linarith
    have E0 : 0 ≤ exc (C i) (C j) a y := Chan.exc_nonneg (hC i j ij)
    have s := Chan.sig_mem (‖y - C i‖ / R0 a - 1)
    have P : exc (C i) (C j) a y * sig (‖y - C i‖ / R0 a - 1) ≤ 2 * ‖y - C i‖ :=
      (mul_le_of_le_one_right E0 s.2).trans E1
    have K : (∫ t in (0 : ℝ)..tau (R0 a) ‖y - C i‖, kl1 a t)
        ≤ c0 * tau (R0 a) ‖y - C i‖ := by
      have k : 500 * c0 * (1 / R0 a + 1 / mm a) ≤ c0 := by
        have k1 : 1 / R0 a ≤ 1 / 1800 := one_div_le_one_div_of_le (by norm_num) h.R0_ge
        have k2 : 1 / mm a ≤ 1 / 3000 := one_div_le_one_div_of_le (by norm_num) h.m_ge
        have := mul_le_mul_of_nonneg_left (add_le_add k1 k2)
          (show (0 : ℝ) ≤ 500 * c0 by norm_num [c0])
        refine this.trans ?_
        norm_num [c0]
      have n1 : ‖∫ t in (0 : ℝ)..tau (R0 a) ‖y - C i‖, kl1 a t‖
          ≤ c0 * |tau (R0 a) ‖y - C i‖ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [uIoc_of_le T0] at ht
        obtain ⟨u0, u1⟩ := kl1_bounds ha hR0 ht.1.le
        rw [Real.norm_of_nonneg u0]
        exact u1.trans k
      rw [sub_zero, abs_of_nonneg T0] at n1
      exact (le_abs_self _).trans n1
    have h2 := mul_le_mul_of_nonneg_left P c00
    have h3 := mul_le_mul_of_nonneg_left T2 c00
    simp only [betaO, c0] at h2 h3 K ⊢
    linarith

/-- `β' ≤ r/100 + const` for an electron at a wrong nucleus. -/
theorem betaW_le {a : ℝ} (h : Large a) (C : Fin n → E3) (j : Fin n) (v : Ver n) (y : E3) :
    betaW C a j v y ≤ ‖y - C j‖ / 100 + c0 * (a + 2 * R0 a + 2000 * Real.log a + 2) := by
  have hr := norm_nonneg (y - C j)
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have c00 : 0 ≤ c0 := by norm_num [c0]
  have la : 600 ≤ Real.log a := h.log_ge
  have a0 := h.pos
  have T2 : tau (R0 a) ‖y - C j‖ ≤ 2 * ‖y - C j‖ + 1 := by
    have t1 := Chan.tau_le hR hr
    have m1 : 0 < max 1 ‖y - C j‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := Real.log_le_sub_one_of_pos m1
    have : max 1 ‖y - C j‖ ≤ 1 + ‖y - C j‖ := max_le (by linarith) (by linarith)
    linarith
  have h3 := mul_le_mul_of_nonneg_left T2 c00
  cases v with
  | plain =>
    simp only [betaW]
    exact add_nonneg (by linarith) (mul_nonneg c00 (by linarith))
  | front =>
    simp only [betaW, c0] at h3 ⊢
    linarith
  | lat l =>
    have e : (if j = l then (0 : ℝ) else a) ≤ a := by
      split_ifs
      · exact a0.le
      · exact le_rfl
    have h4 := mul_le_mul_of_nonneg_left e c00
    simp only [betaW, c0] at h3 h4 ⊢
    linarith

end ChanSize
end Results.Exchange
