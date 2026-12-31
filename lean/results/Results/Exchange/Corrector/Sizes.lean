import Results.Exchange.Corrector.Electron

/-! The sizes of the corrector and of `h`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Cor

variable {n : ℕ} {a u A C5 : ℝ}

/-- A function with a smaller derivative grows less. -/
theorem sub_le_of_deriv {f g f' g' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : ∀ x ∈ Set.Icc p q, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.Icc p q, HasDerivAt g (g' x) x) (h : ∀ x ∈ Set.Icc p q, f' x ≤ g' x) :
    f q - f p ≤ g q - g p := by
  have mono : MonotoneOn (fun x => g x - f x) (Set.Icc p q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g' x - f' x) (convex_Icc p q)
      (fun x hx => ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · exact ((hg x (interior_subset hx)).sub (hf x (interior_subset hx))).hasDerivWithinAt
    · exact sub_nonneg.2 (h x (interior_subset hx))
  have := mono (Set.left_mem_Icc.2 hpq) (Set.right_mem_Icc.2 hpq) hpq
  simp only at this
  linarith

/-- `k ≤ 16 C₅/u`: the integral of `k'` is small, however large `τ` is. -/
theorem kc_le (S : Sc a u) (hR : 0 < R0 a) (hC : 0 ≤ C5) {τ : ℝ} (hτ : 0 ≤ τ) :
    kc C5 a τ ≤ C5 * (16 / u) := by
  have hu : 100 ≤ u := S.hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have ha := S.ha
  have hL : 0 < Lam a := by rw [S.L]; positivity
  have hm : 0 < mm a := by rw [S.m]; positivity
  set c := (u ^ 3)⁻¹ with hc
  have c0 : 0 < c := by positivity
  set G : ℝ → ℝ := fun r => -(Lam a * c / 2) * (Lam a + r)⁻¹
    + (Lam a / (2 * c) + Lam a) / mm a * Real.arctan ((r - a) / mm a)
    + 16 * Lam a / mm a * Real.arctan (r / (8 * Lam a))
    - 4 * Lam a ^ (-(1 / 2) : ℝ) * (1 + r) ^ (-(1 / 4) : ℝ) with hG
  set G1 : ℝ → ℝ := fun r => Lam a * c / 2 / (Lam a + r) ^ 2
    + (Lam a / (2 * c) + Lam a) / Dm a r ^ 2
    + 2 / mm a / (1 + (r / (8 * Lam a)) ^ 2)
    + Lam a ^ (-(1 / 2) : ℝ) * (1 + r) ^ (-(5 / 4) : ℝ) with hG1
  have dG : ∀ r, 0 ≤ r → HasDerivAt G (G1 r) r := by
    intro r hr
    have h0 : Lam a + r ≠ 0 := by positivity
    have h2 : (1 : ℝ) + r ≠ 0 := by positivity
    have d1 := ((((hasDerivAt_id r).const_add (Lam a)).inv h0).const_mul (-(Lam a * c / 2)))
    have d2 := ((((hasDerivAt_id r).sub_const a).div_const (mm a)).arctan).const_mul
      ((Lam a / (2 * c) + Lam a) / mm a)
    have d3 := (((hasDerivAt_id r).div_const (8 * Lam a)).arctan).const_mul (16 * Lam a / mm a)
    have d4 := (((hasDerivAt_id r).const_add 1).rpow_const (p := (-(1 / 4) : ℝ))
      (Or.inl h2)).const_mul (4 * Lam a ^ (-(1 / 2) : ℝ))
    refine (((d1.add d2).add d3).sub d4).congr_deriv ?_
    have e : (1 + r) ^ ((-(1 / 4) : ℝ) - 1) = (1 + r) ^ (-(5 / 4) : ℝ) := by
      congr 1; norm_num
    have eD : Dm a r ^ 2 = mm a ^ 2 + (r - a) ^ 2 := by
      rw [(Dm_bounds ha r).2.2.2.2]; ring
    have h3 : mm a ^ 2 + (r - a) ^ 2 ≠ 0 := by
      rw [← eD]; exact pow_ne_zero _ (Dm_bounds ha r).1.ne'
    simp only [id_eq, hG1]
    rw [e, eD]
    have h4 : (1 : ℝ) + (r / (8 * Lam a)) ^ 2 ≠ 0 := by positivity
    have h5 : (1 : ℝ) + ((r - a) / mm a) ^ 2 ≠ 0 := by positivity
    have hm' := hm.ne'
    have hL' := hL.ne'
    have c' := c0.ne'
    have t2 : (Lam a / (2 * c) + Lam a) / mm a * (1 / (1 + ((r - a) / mm a) ^ 2) * (1 / mm a))
        = (Lam a / (2 * c) + Lam a) / (mm a ^ 2 + (r - a) ^ 2) := by
      field_simp
    have t3 : 16 * Lam a / mm a * (1 / (1 + (r / (8 * Lam a)) ^ 2) * (1 / (8 * Lam a)))
        = 2 / mm a / (1 + (r / (8 * Lam a)) ^ 2) := by
      generalize hq : (1 : ℝ) + (r / (8 * Lam a)) ^ 2 = q at h4 ⊢
      field_simp
      ring
    rw [t2, t3]
    ring
  have below : ∀ r, 0 ≤ r → kr a r ≤ G1 r := by
    intro r hr
    have hD := (Dm_bounds ha r).1
    have hLr : 0 < Lam a + r := by positivity
    have h1 : t1 a r ≤ Lam a * c / 2 / (Lam a + r) ^ 2 + Lam a / (2 * c) / Dm a r ^ 2 := by
      have e : Lam a * c / 2 / (Lam a + r) ^ 2 + Lam a / (2 * c) / Dm a r ^ 2 - t1 a r
          = Lam a / (2 * c) * (c / (Lam a + r) - 1 / Dm a r) ^ 2 := by
        unfold t1
        have := c0.ne'
        have := hD.ne'
        have := hLr.ne'
        field_simp
        ring
      have : 0 ≤ Lam a / (2 * c) * (c / (Lam a + r) - 1 / Dm a r) ^ 2 :=
        mul_nonneg (div_nonneg hL.le (by positivity)) (sq_nonneg _)
      linarith
    have h3 : t3 a r ≤ 2 / mm a / (1 + (r / (8 * Lam a)) ^ 2) := by
      unfold t3
      set v := r / (8 * Lam a)
      have h4 : (0 : ℝ) < 1 + v ^ 4 := by positivity
      have h5 : (0 : ℝ) < 1 + v ^ 2 := by positivity
      rw [div_le_div_iff₀ h4 h5]
      have h6 : 1 + v ^ 2 ≤ 2 * (1 + v ^ 4) := by
        nlinarith [sq_nonneg (v ^ 2 - 1 / 4)]
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 / mm a from
        div_nonneg zero_le_one hm.le)
      linear_combination h7
    unfold kr
    simp only [hG1]
    have e : (Lam a / (2 * c) + Lam a) / Dm a r ^ 2
        = Lam a / (2 * c) / Dm a r ^ 2 + t2 a r := by
      unfold t2; rw [add_div]
    rw [e]
    have h4 : t4 a r = Lam a ^ (-(1 / 2) : ℝ) * (1 + r) ^ (-(5 / 4) : ℝ) := rfl
    linarith
  have mono : kc C5 a τ - kc C5 a 0 ≤ C5 * G (τ + R0 a) - C5 * G (0 + R0 a) := by
    refine sub_le_of_deriv (f' := kc1 C5 a) (g := fun t => C5 * G (t + R0 a))
      (g' := fun t => C5 * G1 (t + R0 a)) hτ (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · exact hasDerivAt_kc ha hR (by linarith [ht.1])
    · have := ((dG (t + R0 a) (by linarith [ht.1])).comp t
        ((hasDerivAt_id t).add_const (R0 a))).const_mul C5
      simp only [mul_one] at this
      exact this
    · rw [kc1_eq]
      exact mul_le_mul_of_nonneg_left (below _ (by linarith [ht.1])) hC
  have k0 : kc C5 a 0 = 0 := intervalIntegral.integral_same
  rw [k0, sub_zero, zero_add, ← mul_sub] at mono
  refine mono.trans (mul_le_mul_of_nonneg_left ?_ hC)
  set r1 := R0 a with hr1
  set r2 := τ + R0 a with hr2
  have h1 : (Lam a + r2)⁻¹ * (Lam a * c / 2) ≥ 0 :=
    mul_nonneg (inv_nonneg.2 (by positivity)) (by positivity)
  have h2 : Lam a * c / 2 * (Lam a + r1)⁻¹ ≤ c / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : 0 ≤ c / 2 * r1 := mul_nonneg (by positivity) hR.le
    linear_combination this
  have pi4 : Real.pi ≤ 4 := Real.pi_le_four
  have h3 : (Lam a / (2 * c) + Lam a) / mm a * Real.arctan ((r2 - a) / mm a)
      - (Lam a / (2 * c) + Lam a) / mm a * Real.arctan ((r1 - a) / mm a)
      ≤ (Lam a / (2 * c) + Lam a) / mm a * 4 := by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hm.le)
    have := Real.arctan_lt_pi_div_two ((r2 - a) / mm a)
    have := Real.neg_pi_div_two_lt_arctan ((r1 - a) / mm a)
    linarith
  have h4 : 16 * Lam a / mm a * Real.arctan (r2 / (8 * Lam a))
      - 16 * Lam a / mm a * Real.arctan (r1 / (8 * Lam a)) ≤ 16 * Lam a / mm a * 2 := by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hm.le)
    have h5 := Real.arctan_lt_pi_div_two (r2 / (8 * Lam a))
    have h6 : 0 ≤ Real.arctan (r1 / (8 * Lam a)) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (div_nonneg hR.le (by positivity))
    linarith
  have h7 : 4 * Lam a ^ (-(1 / 2) : ℝ) * (1 + r1) ^ (-(1 / 4) : ℝ) ≤ 4 * u⁻¹ := by
    rw [S.l2]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have h8 : 0 ≤ 4 * Lam a ^ (-(1 / 2) : ℝ) * (1 + r2) ^ (-(1 / 4) : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL.le _))
      (Real.rpow_nonneg (by linarith) _)
  have v1 : c / 2 ≤ u⁻¹ := by
    have := inv_pow_le hu1 (i := 1) (j := 3) (by norm_num)
    rw [pow_one, ← hc] at this
    linarith
  have v2 : (Lam a / (2 * c) + Lam a) / mm a * 4 ≤ 6 * u⁻¹ := by
    have e : (Lam a / (2 * c) + Lam a) / mm a * 4 = 2 * (u ^ 3)⁻¹ + 4 * (u ^ 6)⁻¹ := by
      rw [S.L, S.m, hc]; field_simp; ring
    rw [e]
    have i3 := inv_pow_le hu1 (i := 1) (j := 3) (by norm_num)
    have i6 := inv_pow_le hu1 (i := 1) (j := 6) (by norm_num)
    rw [pow_one] at i3 i6
    linarith
  have v3 : 16 * Lam a / mm a * 2 ≤ u⁻¹ := by
    have e : 16 * Lam a / mm a * 2 = 32 * (u ^ 6)⁻¹ := by
      rw [S.L, S.m]; field_simp; ring
    rw [e]
    have h9 : 32 ≤ u ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num) hu 5
      exact le_trans (by norm_num) this
    have e' : u⁻¹ = u ^ 5 * (u ^ 6)⁻¹ := by field_simp
    rw [e']
    exact mul_le_mul_of_nonneg_right h9 (by positivity)
  have e16 : 16 / u = 16 * u⁻¹ := div_eq_mul_inv _ _
  have ui : 0 ≤ u⁻¹ := inv_nonneg.2 hu0.le
  simp only [hG]
  linarith

/-- The integral of `k_s'` over the whole range of the slab coordinate. -/
theorem ks_int_le (S : Sc a u) (hC : 0 ≤ C5) {L K : ℝ} (hL0 : 0 ≤ L)
    (hL : L ≤ K * u ^ 2) (hlog : Real.log a ≤ u ^ 2 / 48) (ha2 : 2 ≤ a) :
    ∫ s in (-L)..(3 * a), ks1 C5 a s ≤ C5 * ((3 * K + 2) / u) := by
  have hu : 100 ≤ u := S.hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have ha := S.ha
  have hc := continuous_ks1 ha C5
  have low : ∫ s in (-L)..(0 : ℝ), ks1 C5 a s ≤ L * (C5 * (3 / u ^ 3)) := by
    have h := intervalIntegral.integral_mono_on (by linarith : -L ≤ 0)
      (hc.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
      (fun s _ => ks1_le S hC s)
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg] at h
    exact h
  set H : ℝ → ℝ := fun s => C5 * (8 * (u ^ 3)⁻¹ * Real.log (10 + s)
    - 4 * u⁻¹ * (u ^ 8 + s) ^ (-(1 / 4) : ℝ)) with hH
  set H1 : ℝ → ℝ := fun s => C5 * (8 * (u ^ 3)⁻¹ * (10 + s)⁻¹
    + u⁻¹ * (u ^ 8 + s) ^ (-(5 / 4) : ℝ)) with hH1
  have dH : ∀ s, 0 ≤ s → HasDerivAt H (H1 s) s := by
    intro s hs
    have h0 : (10 : ℝ) + s ≠ 0 := by positivity
    have h1 : u ^ 8 + s ≠ 0 := by positivity
    have d1 := (((hasDerivAt_id s).const_add 10).log h0).const_mul (8 * (u ^ 3)⁻¹)
    have d2 := (((hasDerivAt_id s).const_add (u ^ 8)).rpow_const (p := (-(1 / 4) : ℝ))
      (Or.inl h1)).const_mul (4 * u⁻¹)
    refine ((d1.sub d2).const_mul C5).congr_deriv ?_
    have e : (u ^ 8 + s) ^ ((-(1 / 4) : ℝ) - 1) = (u ^ 8 + s) ^ (-(5 / 4) : ℝ) := by
      congr 1; norm_num
    simp only [id_eq, hH1]
    rw [e]
    ring
  have below : ∀ s, 0 ≤ s → ks1 C5 a s ≤ H1 s := by
    intro s hs
    have p0 := (spl_bounds s).1
    have ps := (spl_bounds s).2.1
    rw [ks1_eq]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h1 : ksq a s ≤ 8 * (u ^ 3)⁻¹ * (10 + s)⁻¹ := by
      unfold ksq
      rw [S.l3, S.m, one_div]
      have h2 : (u ^ 3)⁻¹ + (u ^ 8)⁻¹ ≤ 2 * (u ^ 3)⁻¹ := by
        have := inv_pow_le hu1 (i := 3) (j := 8) (by norm_num)
        linarith
      refine (mul_le_mul h2 (qs_le_inv hs) (qs_bounds s).1.le (by positivity)).trans
        (le_of_eq ?_)
      ring
    have h2 : ksp a s ≤ u⁻¹ * (u ^ 8 + s) ^ (-(5 / 4) : ℝ) := by
      unfold ksp
      rw [S.l2, S.m]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hu0.le)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    linarith
  have high : ∫ s in (0 : ℝ)..(3 * a), ks1 C5 a s ≤ H (3 * a) - H 0 := by
    have h3a : (0 : ℝ) ≤ 3 * a := by linarith
    have h := sub_le_of_deriv (f := fun t => ∫ s in (0 : ℝ)..t, ks1 C5 a s) (g := H)
      (f' := ks1 C5 a) (g' := H1) h3a
      (fun t _ => intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
      (fun t ht => dH t ht.1) (fun t ht => below t ht.1)
    simpa only [intervalIntegral.integral_same, sub_zero] using h
  have split : ∫ s in (-L)..(3 * a), ks1 C5 a s
      = (∫ s in (-L)..(0 : ℝ), ks1 C5 a s) + ∫ s in (0 : ℝ)..(3 * a), ks1 C5 a s :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have vlow : L * (C5 * (3 / u ^ 3)) ≤ C5 * (3 * K / u) := by
    have h1 := mul_le_mul_of_nonneg_right hL
      (show 0 ≤ C5 * (3 / u ^ 3) from mul_nonneg hC (by positivity))
    refine h1.trans (le_of_eq ?_)
    field_simp
  have vhigh : H (3 * a) - H 0 ≤ C5 * (2 / u) := by
    simp only [hH, add_zero]
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have l1 : Real.log (10 + 3 * a) - Real.log 10 ≤ Real.log (a * 10) - Real.log 10
        ∨ a < 2 := by
      rcases lt_or_ge a 2 with h | h
      · exact Or.inr h
      · exact Or.inl (sub_le_sub_right (Real.log_le_log (by positivity) (by linarith)) _)
    have l2 : Real.log (10 + 3 * a) - Real.log 10 ≤ u ^ 2 / 48 := by
      rcases l1 with h | h
      · rw [Real.log_mul ha.ne' (by norm_num)] at h
        linarith
      · linarith
    have t1' : 8 * (u ^ 3)⁻¹ * (Real.log (10 + 3 * a) - Real.log 10) ≤ u⁻¹ := by
      refine (mul_le_mul_of_nonneg_left l2 (by positivity)).trans ?_
      have e : 8 * (u ^ 3)⁻¹ * (u ^ 2 / 48) = u⁻¹ / 6 := by field_simp; ring
      rw [e]
      have : 0 ≤ u⁻¹ := inv_nonneg.2 hu0.le
      linarith
    have t2' : 4 * u⁻¹ * (u ^ 8) ^ (-(1 / 4) : ℝ) ≤ u⁻¹ := by
      have e : (u ^ 8) ^ (-(1 / 4) : ℝ) = (u ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast u 8, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 2,
          ← Real.rpow_neg hu0.le]
        norm_num
      rw [e]
      have h4 : 4 * (u ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        have := pow_le_pow_left₀ (by norm_num) hu 2
        exact le_trans (by norm_num) this
      have := mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 hu0.le)
      linear_combination this
    have t3' : 0 ≤ 4 * u⁻¹ * (u ^ 8 + 3 * a) ^ (-(1 / 4) : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hu0.le))
        (Real.rpow_nonneg (by positivity) _)
    have e2 : 2 / u = 2 * u⁻¹ := div_eq_mul_inv _ _
    linarith
  have e : C5 * (3 * K / u) + C5 * (2 / u) = C5 * ((3 * K + 2) / u) := by ring
  rw [split, ← e]
  exact add_le_add (low.trans vlow) (high.trans vhigh)

/-- The smoothed position of a moving electron of `D_f` is far from the other nucleus. -/
theorem xi_far {c c' y : E3} (F : Fine a u C5 A) (hc : ‖c - c'‖ = a)
    (ex : exc c c' a y ≤ Lam a) (far : mm a / 2 ≤ ‖y - c'‖) :
    mm a / 2 ≤ xij c c' a (star a c y) ∧ xij c c' a (star a c y) ≤ 2 * a := by
  obtain ⟨ha, _, hR, hRL, hmL, ham, hL0, hm7, _⟩ := F.facts
  refine ⟨?_, ?_⟩
  · rcases le_total (2 * R0 a) ‖y - c‖ with h | h
    · have es : star a c y = y := by
        have h1 := (B_high (by linarith) h).1
        unfold B0 at h1
        unfold star
        rw [h1, one_smul, add_sub_cancel]
      rw [es]
      have hex : ‖y - c‖ + ‖y - c'‖ - a ≤ Lam a := ex
      unfold xij
      linarith
    · have h1 : ‖star a c y - c‖ ≤ 2 * R0 a := (star_dist a c y).trans h
      have h2 := norm_sub_le_norm_sub_add_norm_sub c (star a c y) c'
      rw [hc, norm_sub_rev c (star a c y)] at h2
      unfold xij
      linarith
  · have h := norm_sub_le_norm_sub_add_norm_sub (star a c y) c c'
    rw [hc] at h
    unfold xij
    linarith

/-- The data of `D_f` for the two moving electrons. -/
theorem Df_facts (F : Fine a u C5 A) {K : ℝ} {C : Fin n → E3} {p q : Fin n}
    {x : Pos n} (hx : x ∈ Df C a K p q) (cpq : ‖C p - C q‖ = a) :
    ‖x p - C p‖ ≤ a ∧ ‖x q - C q‖ ≤ a ∧
    0 ≤ tau (R0 a) ‖x p - C p‖ ∧ tau (R0 a) ‖x p - C p‖ ≤ a - mm a / 6 ∧
    0 ≤ tau (R0 a) ‖x q - C q‖ ∧ tau (R0 a) ‖x q - C q‖ ≤ a - mm a / 6 ∧
    -(10 * K * Real.log a) ≤ slab C a p q (stars C a x) ∧
    slab C a p q (stars C a x) ≤ 3 * a ∧ ‖stars C a x q - stars C a x p‖ ≤ 3 * a := by
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, _⟩ := F.facts
  obtain ⟨hsum, ex1, ex2, far1, far2, _⟩ := hx
  have h1 : ‖x p - C p‖ + ‖x p - C q‖ - a ≤ Lam a := ex1
  have h2 : ‖x q - C q‖ + ‖x q - C p‖ - a ≤ Lam a := ex2
  have r1 : ‖x p - C p‖ ≤ a + Lam a - mm a / 2 := by linarith
  have r2 : ‖x q - C q‖ ≤ a + Lam a - mm a / 2 := by linarith
  have r1a : ‖x p - C p‖ ≤ a := by linarith
  have r2a : ‖x q - C q‖ ≤ a := by linarith
  have τle : ∀ r : ℝ, 0 ≤ r → r ≤ a + Lam a - mm a / 2 →
      0 ≤ tau (R0 a) r ∧ tau (R0 a) r ≤ a - mm a / 6 := by
    intro r r0 r3
    obtain ⟨t0, _, t2⟩ := tau_near F r0 (by linarith)
    refine ⟨t0, t2.trans ?_⟩
    have hlg := F.lg
    rcases le_total (R0 a) r with h | h
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  obtain ⟨t1, t2⟩ := τle _ (norm_nonneg _) r1
  obtain ⟨t3, t4⟩ := τle _ (norm_nonneg _) r2
  set ys := stars C a x p with hys
  set zs := stars C a x q with hzs
  have d1 : ‖ys - C p‖ ≤ ‖x p - C p‖ := star_dist a (C p) (x p)
  have d2 : ‖zs - C q‖ ≤ ‖x q - C q‖ := star_dist a (C q) (x q)
  set e := ax C a p q with he
  have cqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, cpq]
  have e1 : ‖e‖ = 1 := norm_axis ha cpq
  have split : zs - ys = ((zs - C q) - (ys - C p)) + a • e := by
    have : a • e = C q - C p := smul_inv_smul₀ ha.ne' _
    rw [this]; abel
  have sl : slab C a p q (stars C a x) = ⟪(zs - C q) - (ys - C p), e⟫_ℝ + a := by
    show ⟪zs - ys, e⟫_ℝ = _
    rw [split, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, e1]
    ring
  have w : ‖(zs - C q) - (ys - C p)‖ ≤ ‖x p - C p‖ + ‖x q - C q‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  have ib := abs_le.1 (abs_real_inner_le_norm ((zs - C q) - (ys - C p)) e)
  rw [e1, mul_one] at ib
  obtain ⟨i1, i2⟩ := ib
  refine ⟨r1a, r2a, t1, t2, t3, t4, ?_, ?_, ?_⟩
  · rw [sl]; linarith
  · rw [sl]; linarith
  · rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha.le, e1, mul_one]
    linarith

/-- On `D_f` the corrector is small. -/
theorem Kcor_small (hn : n = 2 ∨ n = 3) (F : Fine a u C5 A) {K ε U : ℝ} (hK : 1 ≤ K)
    (hU : (C5 * (3 * K * 10 + 40) + 9) / ε ≤ U) (hε : 0 < ε) (hUu : U ≤ u) (hU0 : 0 < U)
    (hAa : A0 a * a ≤ 1 / U) (hbig : 10 * K * Real.log a ≤ a) {C : Fin n → E3} (hC : Equi a C)
    {p q : Fin n} (hpq : p ≠ q) {x : Pos n} (hx : x ∈ Df C a K p q) :
    |Kcor C5 C a p q x| ≤ ε := by
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, hL7⟩ := F.facts
  have hu : 100 ≤ u := F.sc.hu
  have hu0 : 0 < u := by linarith
  have hC0 : 0 ≤ C5 := le_trans zero_le_one F.C1
  have hlg := F.lg
  have cpq : ‖C p - C q‖ = a := hC p q hpq
  obtain ⟨r1, r2, t1, _, t3, _, s1, s2, _⟩ := Df_facts F hx cpq
  have hthird := hx.2.2.2.2.2
  have rall : ∀ i, ‖x i - C i‖ ≤ a := by
    intro i
    by_cases h1 : i = p
    · rw [h1]; exact r1
    by_cases h2 : i = q
    · rw [h2]; exact r2
    exact (hthird i h1 h2).trans hbig
  have k1' := kc_le F.sc (by linarith) hC0 t1
  have k2' := kc_le F.sc (by linarith) hC0 t3
  have n1 := kc_nonneg F.sc.ha (show 0 < R0 a by linarith) hC0 t1
  have n2 := kc_nonneg F.sc.ha (show 0 < R0 a by linarith) hC0 t3
  -- the slab
  set s0 := slab C a p q (stars C a x) with hs0
  set L := 10 * K * Real.log a with hL
  have L0 : 0 ≤ L := by
    rw [hL]; exact mul_nonneg (by linarith) (by linarith)
  have hlog : Real.log a ≤ u ^ 2 / 48 := by
    have := F.hL
    rw [F.sc.L] at this
    linarith
  have hLu : L ≤ 10 * K * u ^ 2 := by
    rw [hL]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : 0 ≤ u ^ 2 := sq_nonneg _
    linarith
  have hall := ks_int_le F.sc hC0 L0 hLu hlog (by linarith)
  have hcont := continuous_ks1 ha C5
  have nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (-L) (3 * a))] ks1 C5 a :=
    Filter.Eventually.of_forall fun s => ks1_nonneg ha hC0 s
  have slabb : |∫ s in s0..a, ks1 C5 a s| ≤ C5 * ((3 * (10 * K) + 2) / u) := by
    refine le_trans ?_ hall
    have part : ∀ v w : ℝ, -L ≤ v → v ≤ w → w ≤ 3 * a →
        0 ≤ ∫ s in v..w, ks1 C5 a s ∧
        ∫ s in v..w, ks1 C5 a s ≤ ∫ s in (-L)..(3 * a), ks1 C5 a s := by
      intro v w h1 h2 h3
      exact ⟨intervalIntegral.integral_nonneg h2 fun s _ => ks1_nonneg ha hC0 s,
        intervalIntegral.integral_mono_interval h1 h2 h3 nonneg (hcont.intervalIntegrable _ _)⟩
    rcases le_total s0 a with h | h
    · obtain ⟨p1, p2⟩ := part s0 a s1 h (by linarith)
      rw [abs_of_nonneg p1]; exact p2
    · obtain ⟨p1, p2⟩ := part a s0 (by linarith) h s2
      rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg p1]; exact p2
  -- the term with `A₀`
  have hRs : 5 ≤ Rs a := by unfold Rs; linarith
  have ts : ∀ i, 0 ≤ tau (Rs a) ‖x i - C i‖ ∧ tau (Rs a) ‖x i - C i‖ ≤ 3 * a := by
    intro i
    obtain ⟨t0, _, t2, _⟩ := F.tau (Rs a) _ hRs (norm_nonneg (x i - C i))
    refine ⟨t0, ?_⟩
    have h1 : max (‖x i - C i‖ - Rs a) 0 ≤ a :=
      max_le (by linarith [rall i]) ha.le
    have h2 : Real.log (max 1 (‖x i - C i‖ / Rs a)) ≤ Real.log a := by
      refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) ?_)
      rw [div_le_iff₀ (by linarith)]
      exact (rall i).trans (le_mul_of_one_le_right ha.le (by linarith))
    have h3 : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha).trans (by linarith)
    have := F.hA
    linarith
  have A00 : 0 ≤ A0 a := (Real.rpow_pos_of_pos ha _).le
  have hsum0 : 0 ≤ ∑ i, tau (Rs a) ‖x i - C i‖ := Finset.sum_nonneg fun i _ => (ts i).1
  have hsum : ∑ i, tau (Rs a) ‖x i - C i‖ ≤ 9 * a := by
    have h1 : ∑ i, tau (Rs a) ‖x i - C i‖ ≤ ∑ _i : Fin n, 3 * a :=
      Finset.sum_le_sum fun i _ => (ts i).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (n : ℝ) ≤ 3 := by
      have : n ≤ 3 := by omega
      exact_mod_cast this
    refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by linarith)).trans (le_of_eq (by ring)))
  have third : 0 ≤ A0 a * ∑ i, tau (Rs a) ‖x i - C i‖ ∧
      A0 a * ∑ i, tau (Rs a) ‖x i - C i‖ ≤ 9 / U := by
    refine ⟨mul_nonneg A00 hsum0, ?_⟩
    refine (mul_le_mul_of_nonneg_left hsum A00).trans ?_
    have e : A0 a * (9 * a) = 9 * (A0 a * a) := by ring
    rw [e, show (9 : ℝ) / U = 9 * (1 / U) by ring]
    exact mul_le_mul_of_nonneg_left hAa (by norm_num)
  -- the total
  have total : C5 * ((3 * K * 10 + 40) / u) + 9 / U ≤ ε := by
    have h1 : C5 * ((3 * K * 10 + 40) / u) ≤ C5 * ((3 * K * 10 + 40) / U) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) hU0 hUu) hC0
    have h2 : C5 * ((3 * K * 10 + 40) / U) + 9 / U = (C5 * (3 * K * 10 + 40) + 9) / U := by
      ring
    have h3 : (C5 * (3 * K * 10 + 40) + 9) / U ≤ ε := by
      rw [div_le_iff₀ hU0]
      rw [div_le_iff₀ hε] at hU
      linarith
    linarith
  have split : C5 * ((3 * K * 10 + 40) / u)
      = C5 * (16 / u) + C5 * (16 / u) + C5 * ((3 * (10 * K) + 2) / u) + C5 * (6 / u) := by
    ring
  have six : 0 ≤ C5 * (6 / u) := mul_nonneg hC0 (by positivity)
  obtain ⟨sl1, sl2⟩ := abs_le.1 slabb
  unfold Kcor ti
  rw [← hs0]
  obtain ⟨th1, th2⟩ := third
  have e9 : (0 : ℝ) ≤ 9 / U := div_nonneg (by norm_num) hU0.le
  have p0 : 0 ≤ C5 * (16 / u) := mul_nonneg hC0 (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- On `K_s` the corrector is nonnegative and `h` is tiny. -/
theorem Ks_facts (F : Fine a u C5 A) {C : Fin n → E3} (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) {x : Pos n} (hx : x ∈ Ks C a) :
    0 ≤ Kcor C5 C a p q x ∧ |hfun C a p q x| ≤ a ^ (-3 : ℝ) := by
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, hL7⟩ := F.facts
  have hC0 : 0 ≤ C5 := le_trans zero_le_one F.C1
  have hlg := F.lg
  have cpq : ‖C p - C q‖ = a := hC p q hpq
  have cqp : ‖C q - C p‖ = a := hC q p hpq.symm
  have hr : ∀ i, ‖x i - C i‖ ≤ R0 a := by
    intro i
    refine (hx i).trans ?_
    unfold Rs R0
    linarith
  have st : stars C a x = C := by
    funext i
    have h1 := (B_low (a := a) (by linarith) (hr i)).1
    unfold B0 at h1
    unfold stars star
    rw [h1, zero_smul, add_zero]
  have e1 : ‖ax C a p q‖ = 1 := norm_axis ha cpq
  have sa : slab C a p q C = a := by
    show ⟪C q - C p, ax C a p q⟫_ℝ = a
    have h1 : C q - C p = a • ax C a p q := (smul_inv_smul₀ ha.ne' _).symm
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, e1]
    ring
  have hRs : 5 ≤ Rs a := by unfold Rs; linarith
  have ts : ∀ i, 0 ≤ tau (Rs a) ‖x i - C i‖ := fun i =>
    (F.tau (Rs a) _ hRs (norm_nonneg _)).1
  have t0 : ∀ i, 0 ≤ tau (R0 a) ‖x i - C i‖ := fun i =>
    (F.tau (R0 a) _ (by linarith) (norm_nonneg _)).1
  refine ⟨?_, ?_⟩
  · unfold Kcor ti
    rw [st, sa, intervalIntegral.integral_same, add_zero]
    have k1' := kc_nonneg ha (show 0 < R0 a by linarith) hC0 (t0 p)
    have k2' := kc_nonneg ha (show 0 < R0 a by linarith) hC0 (t0 q)
    have s0 : 0 ≤ A0 a * ∑ i, tau (Rs a) ‖x i - C i‖ :=
      mul_nonneg (Real.rpow_pos_of_pos ha _).le (Finset.sum_nonneg fun i _ => ts i)
    linarith
  · set T := 40 * √a / a ^ 3 with hT
    have sqa : 4000 ≤ √a := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    have sqa2 : √a * √a = a := Real.mul_self_sqrt ha.le
    have tT : ∀ i, tau (R0 a) ‖x i - C i‖ ≤ T := by
      intro i
      have h1 := (F.tau (R0 a) _ (by linarith) (norm_nonneg (x i - C i))).2.2.2 (hr i)
      refine h1.trans ?_
      have h2 : Real.exp (‖x i - C i‖ - R0 a) ≤ √a / a ^ 3 := by
        have h3 : ‖x i - C i‖ - R0 a
            ≤ Real.log a / 2 - ((3 : ℕ) : ℝ) * Real.log a := by
          have := hx i
          unfold Rs at this
          rw [hR0]
          push_cast
          linarith
        refine (Real.exp_le_exp.2 h3).trans (le_of_eq ?_)
        rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log ha, ← Real.log_sqrt ha.le,
          Real.exp_log (Real.sqrt_pos.2 ha)]
      rw [hT, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have T0 : 0 ≤ T := by positivity
    have small : 3 * T / a ≤ a ^ (-3 : ℝ) := by
      have e : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
        rw [Real.rpow_neg ha.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [e, div_le_iff₀ ha, hT]
      have h1 : 120 * √a ≤ a := by
        have := mul_le_mul_of_nonneg_right (show 120 ≤ √a by linarith) (Real.sqrt_nonneg a)
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (a ^ 3)⁻¹ by positivity)
      rw [div_eq_mul_inv]
      linear_combination h2
    have Ta : T ≤ a / 2 := by
      rw [hT, div_le_iff₀ (pow_pos ha 3)]
      have h1 : 40 * √a ≤ a := by
        have := mul_le_mul_of_nonneg_right (show 40 ≤ √a by linarith) (Real.sqrt_nonneg a)
        linarith
      have h2 : 2 ≤ a ^ 3 := by
        have : (1 : ℝ) ≤ a := by linarith
        have := le_self_pow₀ this (show (3 : ℕ) ≠ 0 by norm_num)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 ha.le
      linarith
    have h0 : hfun C a p q x = Fpq a (ti C a p x) (ti C a q x) := by
      have f0 : frep (2 * a) ≠ 0 := by
        have := one_le_frep (show 0 ≤ 2 * a by linarith)
        positivity
      have xs : xiS C a p q x = 2 * a := by
        unfold xiS
        rw [st, sa, cqp]; ring
      have x1 : xij (C p) (C q) a (C p) = 2 * a := by
        unfold xij; rw [cpq, sub_self, norm_zero]; ring
      have x2 : xij (C q) (C p) a (C q) = 2 * a := by
        unfold xij; rw [cqp, sub_self, norm_zero]; ring
      have f1 : (1 + 2 * a) ≠ 0 := by positivity
      unfold hfun
      rw [xs, st, x1, x2, div_self f0, div_self f1]
      simp
    rw [h0]
    refine le_trans ?_ small
    have a1 : 0 ≤ ti C a p x := t0 p
    have a2 : 0 ≤ ti C a q x := t0 q
    have b1 : ti C a p x ≤ T := tT p
    have b2 : ti C a q x ≤ T := tT q
    set t := ti C a p x
    set s := ti C a q x
    have q1 : |t - s| ≤ T := abs_le.2 ⟨by linarith, by linarith⟩
    have q0 := abs_nonneg (t - s)
    set v := |t - s| / a with hv
    have v0 : 0 ≤ v := div_nonneg q0 ha.le
    have v2 : v ≤ 1 / 2 := by
      rw [hv, div_le_iff₀ ha]; linarith
    have lg : -(2 * v) ≤ Real.log (1 - v) ∧ Real.log (1 - v) ≤ 0 := by
      have p1 : 0 < 1 - v := by linarith
      refine ⟨?_, Real.log_nonpos p1.le (by linarith)⟩
      have h1 := Real.one_sub_inv_le_log_of_pos p1
      have h2 : (1 - v)⁻¹ ≤ 1 + 2 * v := by
        rw [inv_le_iff_one_le_mul₀ p1]
        nlinarith
      linarith
    have e : Fpq a t s = -((t + s) / a) / 2 + v / 2 + 1 / 2 * Real.log (1 - v) := by
      unfold Fpq; rw [hv]; ring
    have w1 : 0 ≤ (t + s) / a := div_nonneg (by linarith) ha.le
    have w2 : (t + s) / a ≤ 2 * (T / a) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    have w3 : v ≤ T / a := div_le_div_of_nonneg_right q1 ha.le
    have w4 : 3 * T / a = 3 * (T / a) := mul_div_assoc _ _ _
    have w5 : 0 ≤ T / a := div_nonneg T0 ha.le
    obtain ⟨l1, l2⟩ := lg
    rw [e, abs_le]
    constructor <;> linarith

/-- On `D_f` the bounds for `h`. -/
theorem h_bounds (F : Fine a u C5 A) {K Af : ℝ} (hAf : 0 < Af)
    (hf : ∀ ξ : ℝ, 0 ≤ ξ → Af⁻¹ * √(1 + ξ) ≤ frep ξ ∧ frep ξ ≤ Af * √(1 + ξ))
    {C : Fin n → E3} (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) {x : Pos n}
    (hx : x ∈ Df C a K p q) :
    hfun C a p q x ≤ 2 * Real.log a + (2 * |Real.log Af| + 10) ∧
      -((2 * |Real.log Af| + 10) + Real.log a) ≤ hfun C a p q x := by
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, hL7⟩ := F.facts
  have hlg := F.lg
  have cpq : ‖C p - C q‖ = a := hC p q hpq
  have cqp : ‖C q - C p‖ = a := hC q p hpq.symm
  obtain ⟨_, _, t1, t2, t3, t4, _, _, dst⟩ := Df_facts F hx cpq
  obtain ⟨_, ex1, ex2, far1, far2, _⟩ := hx
  obtain ⟨x1, x2⟩ := xi_far F cpq ex1 far1
  obtain ⟨y1, y2⟩ := xi_far F cqp ex2 far2
  have e1 : ‖ax C a p q‖ = 1 := norm_axis ha cpq
  set X := xiS C a p q x with hX
  have X0 : 0 ≤ X := X_nonneg e1 _
  have Xu : X ≤ 6 * a := by
    have h1 := abs_le.1 (abs_real_inner_le_norm (stars C a x q - stars C a x p) (ax C a p q))
    rw [e1, mul_one] at h1
    have h2 : X = ‖stars C a x q - stars C a x p‖
        + ⟪stars C a x q - stars C a x p, ax C a p q⟫_ℝ := rfl
    linarith [h1.2]
  have l3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have l30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl := le_abs_self (Real.log Af)
  have hl' := neg_abs_le (Real.log Af)
  -- the repulsion
  have rep : Real.log (frep X / frep (2 * a)) ≤ 2 * |Real.log Af| + 1 ∧
      -(2 * |Real.log Af| + 1 + Real.log a / 2) ≤ Real.log (frep X / frep (2 * a)) := by
    have f1 := one_le_frep X0
    have f2 := one_le_frep (show 0 ≤ 2 * a by linarith)
    have p1 : 0 < frep X := by linarith
    have p2 : 0 < frep (2 * a) := by linarith
    have lsq : ∀ v : ℝ, 0 ≤ v → Real.log (√(1 + v)) = Real.log (1 + v) / 2 := fun v hv =>
      Real.log_sqrt (by linarith)
    have low : ∀ v : ℝ, 0 ≤ v → -Real.log Af + Real.log (1 + v) / 2 ≤ Real.log (frep v) ∧
        Real.log (frep v) ≤ Real.log Af + Real.log (1 + v) / 2 := by
      intro v hv
      obtain ⟨g1, g2⟩ := hf v hv
      have s0 : 0 < √(1 + v) := Real.sqrt_pos.2 (by linarith)
      have f0 : 0 < frep v := by have := one_le_frep hv; linarith
      refine ⟨?_, ?_⟩
      · have h := Real.log_le_log (mul_pos (inv_pos.2 hAf) s0) g1
        rwa [Real.log_mul (inv_ne_zero hAf.ne') s0.ne', Real.log_inv, lsq v hv] at h
      · have h := Real.log_le_log f0 g2
        rwa [Real.log_mul hAf.ne' s0.ne', lsq v hv] at h
    obtain ⟨a1, a2⟩ := low X X0
    obtain ⟨b1, b2⟩ := low (2 * a) (by linarith)
    have c1 : Real.log (1 + X) ≤ Real.log 3 + Real.log (1 + 2 * a) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have c2 : 0 ≤ Real.log (1 + X) := Real.log_nonneg (by linarith)
    have c3 : Real.log (1 + 2 * a) ≤ Real.log 3 + Real.log a := by
      rw [← Real.log_mul (by norm_num) ha.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div p1.ne' p2.ne']
    constructor <;> linarith
  -- the attraction
  have att : ∀ ξ : ℝ, mm a / 2 ≤ ξ → ξ ≤ 2 * a →
      Real.log ((1 + ξ) / (1 + 2 * a)) ≤ 0 ∧
      -(Real.log 3 + Real.log a) ≤ Real.log ((1 + ξ) / (1 + 2 * a)) := by
    intro ξ h1 h2
    have p1 : 0 < 1 + ξ := by linarith
    have p2 : 0 < 1 + 2 * a := by linarith
    rw [Real.log_div p1.ne' p2.ne']
    have c1 := Real.log_le_log p1 (show 1 + ξ ≤ 1 + 2 * a by linarith)
    have c2 : 0 ≤ Real.log (1 + ξ) := Real.log_nonneg (by linarith)
    have c3 : Real.log (1 + 2 * a) ≤ Real.log 3 + Real.log a := by
      rw [← Real.log_mul (by norm_num) ha.ne']
      exact Real.log_le_log p2 (by linarith)
    constructor <;> linarith
  obtain ⟨u1, u2⟩ := att _ x1 x2
  obtain ⟨v1, v2⟩ := att _ y1 y2
  -- the function `F`
  have Fb : Fpq a (ti C a p x) (ti C a q x) ≤ 0 ∧
      -(1 + Real.log a / 2) ≤ Fpq a (ti C a p x) (ti C a q x) := by
    set t := ti C a p x with ht
    set s := ti C a q x with hs
    have a1 : 0 ≤ t := t1
    have a2 : 0 ≤ s := t3
    have b1 : t ≤ a - mm a / 6 := t2
    have b2 : s ≤ a - mm a / 6 := t4
    have q1 : |t - s| ≤ a - mm a / 6 := abs_le.2 ⟨by linarith, by linarith⟩
    have q2 : |t - s| ≤ t + s := abs_le.2 ⟨by linarith, by linarith⟩
    set v := |t - s| / a with hv
    have v0 : 0 ≤ v := div_nonneg (abs_nonneg _) ha.le
    have v1' : 1 / a ≤ 1 - v := by
      have h1 : 1 - v = (a - |t - s|) / a := by rw [hv]; field_simp
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    have p1 : 0 < 1 - v := lt_of_lt_of_le (by positivity) v1'
    have lg1 : Real.log (1 - v) ≤ 0 := Real.log_nonpos p1.le (by linarith)
    have lg2 : -Real.log a ≤ Real.log (1 - v) := by
      have h := Real.log_le_log (show (0 : ℝ) < 1 / a by positivity) v1'
      rwa [one_div, Real.log_inv] at h
    have e : Fpq a t s = -((t + s) / a) / 2 + v / 2 + 1 / 2 * Real.log (1 - v) := by
      unfold Fpq; rw [hv]; ring
    have w1 : v ≤ (t + s) / a := div_le_div_of_nonneg_right q2 ha.le
    have w2 : (t + s) / a ≤ 2 := by
      rw [div_le_iff₀ ha]; linarith
    rw [e]
    constructor <;> linarith
  obtain ⟨f1, f2⟩ := Fb
  obtain ⟨r1, r2⟩ := rep
  have h0 : hfun C a p q x = Real.log (frep X / frep (2 * a))
      - Real.log ((1 + xij (C p) (C q) a (star a (C p) (x p))) / (1 + 2 * a))
      - Real.log ((1 + xij (C q) (C p) a (star a (C q) (x q))) / (1 + 2 * a))
      + Fpq a (ti C a p x) (ti C a q x) := rfl
  rw [h0]
  constructor <;> linarith

end Results.Exchange.Cor
