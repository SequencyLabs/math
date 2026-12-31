import Results.Exchange.MainResidual.Pair

/-! The three cases of Proposition 8: both moving, one sitting, both sitting. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

/-- Residual of a sitting electron, when the other one is at distance of order `L`. -/
theorem sit_bound {a A L : ℝ} {c c' y y' : E3} (B : Big a A) (T : TauSize A)
    (E : Elec a c c' y) (h2 : ‖y - c‖ ≤ 2 * R0 a) (E' : Elec a c' c y') (hL : 1 ≤ L) (hLa : L ≤ a)
    (hz1 : L + 2 * R0 a ≤ ‖star a c' y' - c‖)
    (hz2 : L + 4 * R0 a ≤ ‖star a c' y' - c‖ + ⟪star a c' y' - c, a⁻¹ • (c' - c)⟫_ℝ)
    (hτ : L / 3 ≤ a - tau (R0 a) ‖y - c‖) (hτ' : L / 3 ≤ a - tau (R0 a) ‖y' - c'‖) :
    |L3 c (Hone c c' a (star a c' y') (tau (R0 a) ‖y' - c'‖)) y|
      ≤ 10000 * (wR (R0 a) ‖y - c‖ + cR (R0 a)) / L := by
  obtain ⟨ha, hR, hL', hm, ham⟩ := B.facts
  obtain ⟨_, _, _, _, t0, _, _, _⟩ := E.facts B T
  obtain ⟨_, _, _, _, s0, _, _, _⟩ := E'.facts B T
  refine sitting hR E.hc (by linarith) E.ne h2 hL hLa hz1 hz2 ?_
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The gradient of the repulsion logarithm when `|d| ≥ R/2` and `ξ ≥ R`. -/
theorem small_grad {e d : E3} {R : ℝ} (he : ‖e‖ = 1) (hd : d ≠ 0) (hR : 0 < R)
    (hd2 : R / 2 ≤ ‖d‖) (hξ : R ≤ ‖d‖ + ⟪d, e⟫_ℝ) : ‖gradient (gE e) d‖ ≤ 4 / R := by
  obtain ⟨_, _, _, gM⟩ := gE_facts he hd
  set ξ := ‖d‖ + ⟪d, e⟫_ℝ with hξd
  have hM : min 1 (√(‖d‖ * (1 + ξ)))⁻¹ ≤ 2 / R := by
    refine (min_le_right _ _).trans ?_
    have h3 : R / 2 ≤ √(‖d‖ * (1 + ξ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : R / 2 * R ≤ ‖d‖ * (1 + ξ) := mul_le_mul hd2 (by linarith) hR.le (norm_nonneg _)
      nlinarith [sq_nonneg R]
    rw [show 2 / R = (R / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) h3
  refine gM.trans ((mul_le_mul_of_nonneg_left hM zero_le_two).trans_eq ?_)
  ring

/-- `(n - e)·∇ log f` for `d` nearly parallel to `e`. -/
theorem near_inner {n e d : E3} {R lam μ : ℝ} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hd : d ≠ 0)
    (hR : 1 ≤ R) (hθ : ‖n - e‖ ^ 2 ≤ 4 * μ) (hd2 : R / 2 ≤ ‖d‖)
    (hex : ‖d‖ - ⟪d, e⟫_ℝ ≤ 2 * lam) (hξ : R ≤ ‖d‖ + ⟪d, e⟫_ℝ) :
    |⟪n - e, L1 (‖d‖ + ⟪d, e⟫_ℝ) • (‖d‖⁻¹ • d + e)⟫_ℝ| ≤ 6 * μ / R + 4 * lam / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have hlam : 0 ≤ lam := by
    have := real_inner_le_norm d e
    rw [he, mul_one] at this
    linarith
  have hμ : 0 ≤ μ := by
    have := sq_nonneg ‖n - e‖
    linarith
  have s1 := inner_split (d := d) hn he
  have s3 : ‖‖d‖⁻¹ • d - e‖ ^ 2 ≤ 8 * lam / R := by
    have h3 : ‖‖d‖⁻¹ • d - e‖ ^ 2 = 2 * (‖d‖ - ⟪d, e⟫_ℝ) / ‖d‖ := by
      rw [norm_sub_sq_real, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn, he,
        real_inner_smul_left]
      field_simp
      ring
    rw [h3]
    refine (div_le_div₀ (c := 4 * lam) (by linarith) (by linarith)
      (by positivity) hd2).trans_eq ?_
    field_simp
    ring
  obtain ⟨l0, l1, _⟩ := L_bounds hR hξ
  rw [real_inner_smul_right, abs_mul, abs_of_nonneg l0]
  have s4 : |⟪n - e, ‖d‖⁻¹ • d + e⟫_ℝ| ≤ 6 * μ + 4 * lam / R := by
    have e1 : 1 / 2 * (8 * lam / R) = 4 * lam / R := by ring
    linarith
  refine (mul_le_mul l1 s4 (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- Both electrons near their nuclei. -/
theorem caseC {a A : ℝ} {c₁ c₂ y₁ y₂ : E3} (B : Big a A) (T : TauSize A) (E₁ : Elec a c₁ c₂ y₁)
    (E₂ : Elec a c₂ c₁ y₂) (h1 : ‖y₁ - c₁‖ ≤ 2 * R0 a) (h2 : ‖y₂ - c₂‖ ≤ 2 * R0 a) :
    |pairRes a c₁ c₂ y₁ y₂| ≤ 1000000 * (Real.log a / a ^ 2)
      + 40000 * (Bone a ‖y₁ - c₁‖ ‖y₁ - c₂‖ + Bone a ‖y₂ - c₂‖ ‖y₂ - c₁‖) := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : R0 a = 3 * Real.log a := rfl
  obtain ⟨c0', clog, _⟩ := cR_small B
  -- one electron
  have one : ∀ (c c' y y' : E3) (E : Elec a c c' y) (E' : Elec a c' c y'),
      ‖y - c‖ ≤ 2 * R0 a → ‖y' - c'‖ ≤ 2 * R0 a →
      |L3 c (Hone c c' a (star a c' y') (tau (R0 a) ‖y' - c'‖)) y|
        ≤ 20000 * Bone a ‖y - c‖ ‖y - c'‖ + 20000 * cR (R0 a) := by
    intro c c' y y' E E' h h'
    have hw := (rad_le a c' y').trans h'
    have he := norm_axis ha E.hc
    have hcc : ‖c' - c‖ = a := by rw [norm_sub_rev, E.hc]
    set z := star a c' y' with hz
    have d1 : a - 2 * R0 a ≤ ‖z - c‖ := by
      have h3 := norm_sub_norm_le (c' - c) (c' - z)
      rw [sub_sub_sub_cancel_left, hcc, norm_sub_rev c' z] at h3
      linarith
    have d2 : a - 2 * R0 a ≤ ⟪z - c, a⁻¹ • (c' - c)⟫_ℝ := by
      have e : z - c = (c' - c) + (z - c') := by abel
      have h3 := (abs_le.1 (abs_real_inner_le_norm (z - c') (a⁻¹ • (c' - c)))).1
      rw [he, mul_one] at h3
      have h4 : ⟪c' - c, a⁻¹ • (c' - c)⟫_ℝ = a := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hcc]; field_simp
      rw [e, inner_add_left, h4]; linarith
    have τ5 : ∀ (c c' y : E3), Elec a c c' y → ‖y - c‖ ≤ 2 * R0 a →
        a / 2 / 3 ≤ a - tau (R0 a) ‖y - c‖ := by
      intro c c' y E h
      obtain ⟨_, _, _, _, _, _, _, hi⟩ := E.facts B T
      have : max (‖y - c‖ - R0 a) 0 ≤ R0 a := max_le (by linarith) (by linarith)
      linarith
    have hb := sit_bound (L := a / 2) B T E h E' (by linarith) (by linarith) (by linarith)
      (by linarith) (τ5 c c' y E h) (τ5 c' c y' E' h')
    obtain ⟨w0, _, _⟩ := wR_bounds (R0 a) ‖y - c‖
    obtain ⟨_, _, hsit⟩ := Bone_ge (a := a) (r := ‖y - c‖) (R := ‖y - c'‖)
      (by linarith) (by linarith) (norm_nonneg _) (norm_nonneg _)
    have hs := hsit h
    set w := wR (R0 a) ‖y - c‖ with hwd
    have hma : mm a ≤ a := by linarith
    have hm0 : 0 < mm a := by linarith
    have i1 : w / a ≤ w / mm a := div_le_div_of_nonneg_left w0 hm0 hma
    have i2 : cR (R0 a) / a ≤ cR (R0 a) := div_le_self c0' (by linarith)
    have e : 10000 * (w + cR (R0 a)) / (a / 2) = 20000 * (w / a) + 20000 * (cR (R0 a) / a) := by
      field_simp; ring
    linarith
  have p1 := one c₁ c₂ y₁ y₂ E₁ E₂ h1 h2
  have p2 := one c₂ c₁ y₂ y₁ E₂ E₁ h2 h1
  -- the potential
  have near : ∀ X : ℝ, |X - a| ≤ 4 * R0 a → |1 / a - 1 / X| ≤ 8 * R0 a / a ^ 2 := by
    intro X hX
    obtain ⟨x1, x2⟩ := abs_le.1 hX
    have h := inv_diff (X := a) (Y := X) (d := 4 * R0 a) (l := a) (m := a / 2) ha (by positivity)
      le_rfl (by linarith) (by rwa [abs_sub_comm])
    refine h.trans_eq ?_
    field_simp
    ring
  have close : ∀ (c c' y : E3), ‖c - c'‖ = a → ‖y - c‖ ≤ 2 * R0 a →
      |‖y - c'‖ - a| ≤ 2 * R0 a := by
    intro c c' y hc h
    have h3 := abs_norm_sub_norm_le (y - c') (c - c')
    rw [sub_sub_sub_cancel_right, hc] at h3
    exact h3.trans h
  have q1 := close c₁ c₂ y₁ E₁.hc h1
  have q2 := close c₂ c₁ y₂ E₂.hc h2
  have q3 : |‖y₁ - y₂‖ - a| ≤ 4 * R0 a := by
    have h3 := abs_norm_sub_norm_le (y₁ - y₂) (y₁ - c₂)
    rw [sub_sub_sub_cancel_left, norm_sub_rev c₂ y₂] at h3
    have h4 := abs_sub_le ‖y₁ - y₂‖ ‖y₁ - c₂‖ a
    linarith
  have hW : |Wpair a c₁ c₂ y₁ y₂| ≤ 24 * R0 a / a ^ 2 := by
    have b1 := near _ (q1.trans (by linarith))
    have b2 := near _ (q2.trans (by linarith))
    have b3 := near _ q3
    have e : Wpair a c₁ c₂ y₁ y₂ = (1 / a - 1 / ‖y₁ - c₂‖) + (1 / a - 1 / ‖y₂ - c₁‖)
        - (1 / a - 1 / ‖y₁ - y₂‖) := by unfold Wpair; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add b1 b2) b3).trans_eq ?_
    ring
  have hW' : 24 * R0 a / a ^ 2 = 72 * (Real.log a / a ^ 2) := by rw [hR0]; ring
  have hc8 : cR (R0 a) ≤ 8 * (Real.log a / a ^ 2) := clog.trans_eq (by ring)
  have B1 := (Bone_ge (a := a) (r := ‖y₁ - c₁‖) (R := ‖y₁ - c₂‖)
    (by linarith) (by linarith) (norm_nonneg _) (norm_nonneg _)).1
  have B2 := (Bone_ge (a := a) (r := ‖y₂ - c₂‖) (R := ‖y₂ - c₁‖)
    (by linarith) (by linarith) (norm_nonneg _) (norm_nonneg _)).1
  have hl : 0 ≤ Real.log a / a ^ 2 := div_nonneg (by linarith [B.lg]) (sq_nonneg _)
  unfold pairRes
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- The first electron moves, the second one is near its nucleus. -/
theorem caseB {a A : ℝ} {c₁ c₂ y₁ y₂ : E3} (B : Big a A) (T : TauSize A) (E₁ : Elec a c₁ c₂ y₁)
    (E₂ : Elec a c₂ c₁ y₂) (h1 : 2 * R0 a < ‖y₁ - c₁‖) (h2 : ‖y₂ - c₂‖ ≤ 2 * R0 a) :
    |pairRes a c₁ c₂ y₁ y₂| ≤ 1000000 * (Real.log a / a ^ 2)
      + 40000 * (Bone a ‖y₁ - c₁‖ ‖y₁ - c₂‖ + Bone a ‖y₂ - c₂‖ ‖y₂ - c₁‖) := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : R0 a = 3 * Real.log a := rfl
  have hlg := B.lg
  obtain ⟨c0', clog, _⟩ := cR_small B
  obtain ⟨hr1, hra1, htri1, hR12, t10, t1R, t1lo, t1hi⟩ := E₁.facts B T
  obtain ⟨hr2, hra2, htri2, hR22, t20, t2R, t2lo, t2hi⟩ := E₂.facts B T
  obtain ⟨hn, hdot, hθ⟩ := E₁.dir B T
  have hfar1 := E₁.far
  have hex1 : ‖y₁ - c₁‖ + ‖y₁ - c₂‖ - a ≤ Lam a := E₁.ex
  set r₁ := ‖y₁ - c₁‖ with hr1d
  set R₁ := ‖y₁ - c₂‖ with hR1d
  set r₂ := ‖y₂ - c₂‖ with hr2d
  set τ₁ := tau (R0 a) r₁ with hτ1
  set τ₂ := tau (R0 a) r₂ with hτ2
  have hR1m : 8 * Lam a ≤ R₁ := by linarith
  have hR1 : 0 < R₁ := by linarith
  have hmono : τ₂ ≤ τ₁ := tau_mono (by linarith) hr2 (by linarith)
  have hm1 : max (r₁ - R0 a) 0 = r₁ - R0 a := max_eq_left (by linarith)
  have hm2 : max (r₂ - R0 a) 0 ≤ R0 a := max_le (by linarith) (by linarith)
  have τ2small : τ₂ ≤ 5 * Real.log a := by linarith
  set Q := a - (τ₁ - τ₂) with hQd
  have hQR : R₁ / 3 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQa : Q ≤ a := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQdiff : |Q - R₁| ≤ Lam a := abs_le.2 ⟨by linarith, by linarith⟩
  -- the smoothed position of the second electron
  have hw2 := (rad_le a c₂ y₂).trans h2
  set z := star a c₂ y₂ with hz
  set e := a⁻¹ • (c₂ - c₁) with he_def
  have he : ‖e‖ = 1 := norm_axis ha E₁.hc
  set d := z - y₁ with hd_def
  have hdR : |‖d‖ - R₁| ≤ 2 * R0 a := by
    have h3 := abs_norm_sub_norm_le (z - y₁) (c₂ - y₁)
    rw [sub_sub_sub_cancel_right, norm_sub_rev c₂ y₁, ← hR1d, ← hd_def] at h3
    exact h3.trans hw2
  obtain ⟨dR1, dR2⟩ := abs_le.1 hdR
  have hd2 : R₁ / 2 ≤ ‖d‖ := by linarith
  have hd0 : d ≠ 0 := norm_pos_iff.1 (by linarith)
  have hde : R₁ - Lam a - 2 * R0 a ≤ ⟪d, e⟫_ℝ := by
    have e1 : d = (c₂ - y₁) + (z - c₂) := by rw [hd_def]; abel
    have h3 := (abs_le.1 (abs_real_inner_le_norm (z - c₂) e)).1
    rw [he, mul_one] at h3
    rw [e1, inner_add_left]
    linarith
  set ξ := ‖d‖ + ⟪d, e⟫_ℝ with hξd
  have hξR : R₁ ≤ ξ := by linarith
  have q := moving_bound (t := τ₂) (Q := Q) B T E₁ h1 hd0 hQ0 (by
    rw [← hr1d, ← hτ1, abs_of_nonneg (by linarith : 0 ≤ τ₁ - τ₂)]; linarith)
  simp only [← hr1d, ← hR1d, ← he_def, ← hd_def, ← hτ1] at q
  obtain ⟨_, gG, _, gM⟩ := gE_facts he hd0
  rw [← hξd] at gG gM
  set G := gradient (gE e) d with hG
  -- the gradient of the repulsion
  have hG4 : ‖G‖ ≤ 4 / R₁ := small_grad he hd0 (by linarith) hd2 hξR
  set μ := min 1 (Lam a / r₁) with hμ
  have hμ0 : 0 ≤ μ := le_min zero_le_one (div_nonneg (by linarith) hr1.le)
  have hnG : |⟪r₁⁻¹ • (y₁ - c₁) - e, G⟫_ℝ| ≤ 6 * μ / R₁ + 4 * Lam a / R₁ ^ 2 := by
    rw [hG, (gE_facts he hd0).2.1]
    refine near_inner hn he hd0 (by linarith) ?_ hd2 (by linarith) hξR
    exact (pow_le_pow_left₀ (norm_nonneg _) hθ 2).trans (theta_sq (by linarith) hr1)
  -- the errors of the moving electron
  have hΛ : 0 ≤ Lam a := by linarith
  have hQi : 1 / Q ≤ 3 / R₁ := by
    rw [div_le_div_iff₀ hQ0 hR1]; linarith
  have e800 : 800 / Q ^ 2 ≤ 7200 / R₁ ^ 2 := by
    have h3 := pow_le_pow_left₀ (one_div_nonneg.2 hQ0.le) hQi 2
    have e1 : 800 / Q ^ 2 = 800 * (1 / Q) ^ 2 := by ring_nf
    have e2 : 7200 / R₁ ^ 2 = 800 * (3 / R₁) ^ 2 := by ring
    rw [e1, e2]; linarith
  have eG : ‖G‖ * (2 / R₁ + 20 / Q) ≤ 248 / R₁ ^ 2 := by
    have h3 : 2 / R₁ + 20 / Q ≤ 62 / R₁ := by
      have e1 : 20 / Q = 20 * (1 / Q) := by ring
      have e2 : 62 / R₁ = 2 / R₁ + 20 * (3 / R₁) := by ring
      rw [e1, e2]; linarith
    refine (mul_le_mul hG4 h3 (by positivity) (by positivity)).trans_eq ?_
    ring
  have e40 : 40 / (R₁ * Q) ≤ 120 / R₁ ^ 2 := by
    have e1 : 40 / (R₁ * Q) = 40 / R₁ * (1 / Q) := by ring_nf
    have e2 : 120 / R₁ ^ 2 = 40 / R₁ * (3 / R₁) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hQi (by positivity)
  have err : |L3 c₁ (Hone c₁ c₂ a z τ₂) y₁
      - (-⟪r₁⁻¹ • (y₁ - c₁) - e, G⟫_ℝ - 1 / (2 * ‖d‖) + 1 / R₁
        + k1 a τ₂ τ₁ * (1 - cR (R0 a)))|
      ≤ 2 * μ / R₁ + 2 * Lam a / R₁ ^ 2 + 7568 / R₁ ^ 2 := by
    have e1 : 7568 / R₁ ^ 2 = 7200 / R₁ ^ 2 + 248 / R₁ ^ 2 + 120 / R₁ ^ 2 := by ring
    linarith
  -- the slope of F
  have hk : k1 a τ₂ τ₁ = -1 / (2 * Q) := by
    rw [hQd]; exact k1_of_le ha hmono (by linarith)
  have kR : |1 / (2 * R₁) + k1 a τ₂ τ₁| ≤ 3 / 2 * Lam a / R₁ ^ 2 := by
    have e1 : 1 / (2 * R₁) + k1 a τ₂ τ₁ = (Q - R₁) / (2 * R₁ * Q) := by
      rw [hk]; field_simp; ring
    rw [e1, abs_div, abs_of_pos (by positivity : 0 < 2 * R₁ * Q)]
    refine (div_le_div₀ hΛ hQdiff (b := 2 * R₁ * Q) (d := 2 * R₁ * (R₁ / 3)) (by positivity)
      (mul_le_mul_of_nonneg_left hQR (by positivity))).trans_eq ?_
    field_simp
  have kc : |k1 a τ₂ τ₁ * cR (R0 a)| ≤ cR (R0 a) := by
    rw [abs_mul, abs_of_nonneg c0', hk]
    refine mul_le_of_le_one_left c0' ?_
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  -- the potential
  have hclose : |‖y₂ - c₁‖ - a| ≤ 2 * R0 a := by
    have h3 := abs_norm_sub_norm_le (y₂ - c₁) (c₂ - c₁)
    rw [sub_sub_sub_cancel_right, E₂.hc] at h3
    exact h3.trans h2
  have W1 : |1 / a - 1 / ‖y₂ - c₁‖| ≤ 4 * R0 a / a ^ 2 := by
    obtain ⟨x1, x2⟩ := abs_le.1 hclose
    have h := inv_diff (X := a) (Y := ‖y₂ - c₁‖) (d := 2 * R0 a) (l := a) (m := a / 2) ha
      (by positivity) le_rfl (by linarith) (by rwa [abs_sub_comm])
    refine h.trans_eq ?_
    field_simp
    ring
  have hD : |‖y₁ - y₂‖ - R₁| ≤ 2 * R0 a := by
    have h3 := abs_norm_sub_norm_le (y₁ - y₂) (y₁ - c₂)
    rw [sub_sub_sub_cancel_left, norm_sub_rev c₂ y₂, ← hR1d, ← hr2d] at h3
    exact h3.trans h2
  have W2 : |1 / ‖y₁ - y₂‖ - 1 / R₁| ≤ 4 * R0 a / R₁ ^ 2 := by
    obtain ⟨x1, x2⟩ := abs_le.1 hD
    have h := inv_diff (X := ‖y₁ - y₂‖) (Y := R₁) (d := 2 * R0 a) (l := R₁ / 2) (m := R₁)
      (by positivity) hR1 (by linarith) le_rfl hD
    refine h.trans_eq ?_
    field_simp
    ring
  have W3 : |1 / (2 * R₁) - 1 / (2 * ‖d‖)| ≤ 2 * R0 a / R₁ ^ 2 := by
    have h := inv_diff (X := R₁) (Y := ‖d‖) (d := 2 * R0 a) (l := R₁) (m := R₁ / 2)
      hR1 (by positivity) le_rfl hd2 (by rwa [abs_sub_comm])
    have e1 : 1 / (2 * R₁) - 1 / (2 * ‖d‖) = 1 / 2 * (1 / R₁ - 1 / ‖d‖) := by ring
    rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    field_simp
  -- the sitting electron
  have p2 : |L3 c₂ (Hone c₂ c₁ a (star a c₁ y₁) τ₁) y₂|
      ≤ 40000 * Bone a r₂ ‖y₂ - c₁‖ + 20000 * cR (R0 a) := by
    have hs1 : star a c₁ y₁ = y₁ := star_far (by linarith) (by rw [← hr1d]; linarith)
    have he' : a⁻¹ • (c₁ - c₂) = -e := by rw [he_def, ← smul_neg, neg_sub]
    have hz2 : R₁ - Lam a ≤ ⟪y₁ - c₂, a⁻¹ • (c₁ - c₂)⟫_ℝ := by
      rw [he', show y₁ - c₂ = -(c₂ - y₁) by abel, inner_neg_neg]
      linarith
    have hb := sit_bound (L := R₁ / 2) B T E₂ h2 E₁ (by linarith) (by linarith)
      (by rw [hs1, ← hR1d]; linarith) (by rw [hs1, ← hR1d]; linarith)
      (by rw [← hr2d, ← hτ2]; linarith) (by rw [← hr1d, ← hτ1]; linarith)
    rw [← hr2d, ← hr1d, ← hτ1] at hb
    obtain ⟨w0, _, _⟩ := wR_bounds (R0 a) r₂
    obtain ⟨_, _, hsit⟩ := Bone_ge (a := a) (r := r₂) (R := ‖y₂ - c₁‖)
      hΛ (by linarith) hr2.le (norm_nonneg _)
    have hs := hsit h2
    set w := wR (R0 a) r₂ with hwd
    have hm0 : 0 < mm a := by linarith
    have i1 : w / R₁ ≤ 2 * (w / mm a) := by
      have h3 : w / R₁ ≤ w / (mm a / 2) := div_le_div_of_nonneg_left w0 (by positivity) hfar1
      have e1 : w / (mm a / 2) = 2 * (w / mm a) := by field_simp
      linarith
    have i2 : cR (R0 a) / R₁ ≤ cR (R0 a) := div_le_self c0' (by linarith)
    have e1 : 10000 * (w + cR (R0 a)) / (R₁ / 2)
        = 20000 * (w / R₁) + 20000 * (cR (R0 a) / R₁) := by
      field_simp; ring
    linarith
  -- sum
  obtain ⟨_, hmov, _⟩ := Bone_ge (a := a) (r := r₁) (R := R₁) hΛ (by linarith) hr1.le hR1.le
  have hb1 := hmov (by linarith)
  rw [← hμ] at hb1
  have B2 := (Bone_ge (a := a) (r := r₂) (R := ‖y₂ - c₁‖) hΛ (by linarith) hr2.le
    (norm_nonneg _)).1
  have B1 := (Bone_ge (a := a) (r := r₁) (R := R₁) hΛ (by linarith) hr1.le hR1.le).1
  have hsum : pairRes a c₁ c₂ y₁ y₂
      = (1 / a - 1 / ‖y₂ - c₁‖) + (1 / ‖y₁ - y₂‖ - 1 / R₁) + (1 / (2 * R₁) - 1 / (2 * ‖d‖))
        + (1 / (2 * R₁) + k1 a τ₂ τ₁) - k1 a τ₂ τ₁ * cR (R0 a)
        - ⟪r₁⁻¹ • (y₁ - c₁) - e, G⟫_ℝ
        + (L3 c₁ (Hone c₁ c₂ a z τ₂) y₁
          - (-⟪r₁⁻¹ • (y₁ - c₁) - e, G⟫_ℝ - 1 / (2 * ‖d‖) + 1 / R₁
            + k1 a τ₂ τ₁ * (1 - cR (R0 a))))
        + L3 c₂ (Hone c₂ c₁ a (star a c₁ y₁) τ₁) y₂ := by
    unfold pairRes Wpair
    rw [← hR1d, ← hr1d, ← hr2d, ← hτ1, ← hτ2, ← hz]
    ring
  have sm : (6 * R0 a + 3 / 2 * Lam a + 4 * Lam a + 2 * Lam a + 7568) / R₁ ^ 2
      ≤ 8000 * (Lam a / R₁ ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have esm : (6 * R0 a + 3 / 2 * Lam a + 4 * Lam a + 2 * Lam a + 7568) / R₁ ^ 2
      = 4 * R0 a / R₁ ^ 2 + 2 * R0 a / R₁ ^ 2 + 3 / 2 * Lam a / R₁ ^ 2 + 4 * Lam a / R₁ ^ 2
        + 2 * Lam a / R₁ ^ 2 + 7568 / R₁ ^ 2 := by ring
  have mu8 : 6 * μ / R₁ + 2 * μ / R₁ = 8 * (μ / R₁) := by ring
  have hμR : 0 ≤ μ / R₁ := div_nonneg hμ0 hR1.le
  have W1' : 4 * R0 a / a ^ 2 = 12 * (Real.log a / a ^ 2) := by rw [hR0]; ring
  have hc8 : cR (R0 a) ≤ 8 * (Real.log a / a ^ 2) := clog.trans_eq (by ring)
  have hl : 0 ≤ Real.log a / a ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have tri : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℝ, |x1 + x2 + x3 + x4 - x5 - x6 + x7 + x8|
      ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| := by
    intro x1 x2 x3 x4 x5 x6 x7 x8
    have := le_abs_self x1; have := neg_abs_le x1
    have := le_abs_self x2; have := neg_abs_le x2
    have := le_abs_self x3; have := neg_abs_le x3
    have := le_abs_self x4; have := neg_abs_le x4
    have := le_abs_self x5; have := neg_abs_le x5
    have := le_abs_self x6; have := neg_abs_le x6
    have := le_abs_self x7; have := neg_abs_le x7
    have := le_abs_self x8; have := neg_abs_le x8
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [hsum]
  refine (tri _ _ _ _ _ _ _ _).trans ?_
  linarith

/-- Both electrons move. -/
theorem caseA {a A : ℝ} {c₁ c₂ y₁ y₂ : E3} (B : Big a A) (T : TauSize A) (E₁ : Elec a c₁ c₂ y₁)
    (E₂ : Elec a c₂ c₁ y₂) (h1 : 2 * R0 a < ‖y₁ - c₁‖) (h2 : 2 * R0 a < ‖y₂ - c₂‖)
    (h12 : y₁ ≠ y₂) :
    |pairRes a c₁ c₂ y₁ y₂| ≤ 1000000 * (Real.log a / a ^ 2)
      + 40000 * (Bone a ‖y₁ - c₁‖ ‖y₁ - c₂‖ + Bone a ‖y₂ - c₂‖ ‖y₂ - c₁‖
        + Btwo a ‖y₁ - c₁‖ ‖y₂ - c₂‖ ‖y₂ - y₁‖
          (‖y₂ - y₁‖ + ⟪y₂ - y₁, a⁻¹ • (c₂ - c₁)⟫_ℝ)) := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hlg := B.lg
  obtain ⟨c0', clog, _⟩ := cR_small B
  obtain ⟨hr1, hra1, htri1, hR12, t10, t1R, t1lo, t1hi⟩ := E₁.facts B T
  obtain ⟨hr2, hra2, htri2, hR22, t20, t2R, t2lo, t2hi⟩ := E₂.facts B T
  obtain ⟨_, _, hθ1⟩ := E₁.dir B T
  obtain ⟨_, _, hθ2⟩ := E₂.dir B T
  have hfar1 := E₁.far
  have hfar2 := E₂.far
  set r₁ := ‖y₁ - c₁‖ with hr1d
  set R₁ := ‖y₁ - c₂‖ with hR1d
  set r₂ := ‖y₂ - c₂‖ with hr2d
  set R₂ := ‖y₂ - c₁‖ with hR2d
  set τ₁ := tau (R0 a) r₁ with hτ1
  set τ₂ := tau (R0 a) r₂ with hτ2
  have hm0 : 0 < mm a := by linarith
  have hΛ : 0 ≤ Lam a := by linarith
  have hR1 : 0 < R₁ := by linarith
  have hR2 : 0 < R₂ := by linarith
  set Q := a - |τ₁ - τ₂| with hQd
  have hQmin : min R₁ R₂ / 3 ≤ Q := by
    have m1 := min_le_left R₁ R₂
    have m2 := min_le_right R₁ R₂
    have : |τ₁ - τ₂| ≤ a - min R₁ R₂ / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hmin0 : 0 < min R₁ R₂ := lt_min hR1 hR2
  have hQ0 : 0 < Q := by linarith
  have hQm : mm a / 6 ≤ Q := by
    have : mm a / 2 ≤ min R₁ R₂ := le_min hfar1 hfar2
    linarith
  have hQ6 : 6 ≤ Q := by linarith
  set e := a⁻¹ • (c₂ - c₁) with he_def
  have he : ‖e‖ = 1 := norm_axis ha E₁.hc
  have he' : a⁻¹ • (c₁ - c₂) = -e := by rw [he_def, ← smul_neg, neg_sub]
  set d := y₂ - y₁ with hd_def
  have hd0 : d ≠ 0 := sub_ne_zero.2 h12.symm
  have hd' : y₁ - y₂ = -d := by rw [hd_def, neg_sub]
  set ξ := ‖d‖ + ⟪d, e⟫_ℝ with hξd
  have hs1 : star a c₁ y₁ = y₁ := star_far (by linarith) (by rw [← hr1d]; linarith)
  have hs2 : star a c₂ y₂ = y₂ := star_far (by linarith) (by rw [← hr2d]; linarith)
  have q1 := moving_bound (t := τ₂) (Q := Q) (z := y₂) B T E₁ h1 hd0 hQ0 (by
    rw [← hr1d, ← hτ1]; linarith)
  have q2 := moving_bound (t := τ₁) (Q := Q) (z := y₁) B T E₂ h2
    (by rw [hd']; exact neg_ne_zero.2 hd0) hQ0 (by
      rw [← hr2d, ← hτ2, abs_sub_comm]; linarith)
  simp only [← hr1d, ← hR1d, ← he_def, ← hd_def, ← hτ1] at q1
  simp only [← hr2d, ← hR2d, ← hτ2, he', hd', norm_neg] at q2
  -- the two repulsion gradients are opposite
  obtain ⟨_, gG, _, gM⟩ := gE_facts he hd0
  obtain ⟨_, gG', _, _⟩ := gE_facts (e := -e) (d := -d) (by rwa [norm_neg]) (neg_ne_zero.2 hd0)
  rw [← hξd] at gG gM
  set G := gradient (gE e) d with hG
  have hGneg : gradient (gE (-e)) (-d) = -G := by
    rw [gG', gG, norm_neg, inner_neg_neg, ← hξd]
    simp only [he_def, smul_neg, smul_add, neg_add]
  rw [hGneg] at q2
  rw [norm_neg] at q2
  set M := min 1 (√(‖d‖ * (1 + ξ)))⁻¹ with hMd
  have hM0 : 0 ≤ M := le_min zero_le_one (inv_nonneg.2 (Real.sqrt_nonneg _))
  set θ₁ := min 2 √(2 * Lam a / r₁) with hθ1d
  set θ₂ := min 2 √(2 * Lam a / r₂) with hθ2d
  have hθ10 : 0 ≤ θ₁ := le_min zero_le_two (Real.sqrt_nonneg _)
  have hθ20 : 0 ≤ θ₂ := le_min zero_le_two (Real.sqrt_nonneg _)
  set n₁ := r₁⁻¹ • (y₁ - c₁) with hn1d
  set n₂ := r₂⁻¹ • (y₂ - c₂) with hn2d
  have g1 : |⟪n₁ - e, G⟫_ℝ| ≤ θ₁ * (2 * M) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hθ1 gM (norm_nonneg _) hθ10)
  have g2 : |⟪n₂ - -e, -G⟫_ℝ| ≤ θ₂ * (2 * M) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (by rw [norm_neg]; exact gM)
      (norm_nonneg _) hθ20)
    rwa [he'] at hθ2
  -- errors
  set s := 1 / R₁ ^ 2 + 1 / R₂ ^ 2 with hs
  have hi1 : 1 / R₁ ≤ 2 / mm a := by
    rw [div_le_div_iff₀ hR1 hm0]; linarith
  have hi2 : 1 / R₂ ≤ 2 / mm a := by
    rw [div_le_div_iff₀ hR2 hm0]; linarith
  have hQi : 1 / Q ≤ 6 / mm a := by
    rw [div_le_div_iff₀ hQ0 hm0]; linarith
  have hQs : 1 / Q ^ 2 ≤ 9 * s := by
    have key : ∀ R : ℝ, 0 < R → R / 3 ≤ Q → 1 / Q ^ 2 ≤ 9 * (1 / R ^ 2) := by
      intro R hR0' h
      have h3 : 1 / Q ≤ 3 / R := by
        rw [div_le_div_iff₀ hQ0 hR0']; linarith
      have h4 := pow_le_pow_left₀ (one_div_nonneg.2 hQ0.le) h3 2
      have e1 : (1 / Q) ^ 2 = 1 / Q ^ 2 := by ring_nf
      have e2 : (3 / R) ^ 2 = 9 * (1 / R ^ 2) := by ring
      rwa [e1, e2] at h4
    have p1 : 0 ≤ 1 / R₁ ^ 2 := by positivity
    have p2 : 0 ≤ 1 / R₂ ^ 2 := by positivity
    rcases le_total R₁ R₂ with h | h
    · rw [min_eq_left h] at hQmin
      have := key R₁ hR1 hQmin
      linarith
    · rw [min_eq_right h] at hQmin
      have := key R₂ hR2 hQmin
      linarith
  have err : ∀ R : ℝ, 0 < R → 1 / R ≤ 2 / mm a → 1 / R ^ 2 ≤ s →
      ∀ Gn : ℝ, Gn ≤ 2 * M →
      800 / Q ^ 2 + Gn * (2 / R + 20 / Q) + 40 / (R * Q)
        ≤ 7560 * s + 248 * (M / mm a) := by
    intro R hR0' hiR hRs Gn hGn
    have t1 : 800 / Q ^ 2 ≤ 7200 * s := by
      have e1 : 800 / Q ^ 2 = 800 * (1 / Q ^ 2) := by ring
      rw [e1]; linarith
    have t2 : Gn * (2 / R + 20 / Q) ≤ 248 * (M / mm a) := by
      have h3 : 2 / R + 20 / Q ≤ 124 / mm a := by
        have e1 : 2 / R = 2 * (1 / R) := by ring
        have e2 : 20 / Q = 20 * (1 / Q) := by ring
        have e3 : 124 / mm a = 2 * (2 / mm a) + 20 * (6 / mm a) := by ring
        rw [e1, e2, e3]; linarith
      refine (mul_le_mul hGn h3 (by positivity) (by positivity)).trans_eq ?_
      ring
    have t3 : 40 / (R * Q) ≤ 360 * s := by
      have e1 : 40 / (R * Q) = 40 * (1 / R * (1 / Q)) := by ring_nf
      have h3 := two_mul_le_add_sq (1 / R) (1 / Q)
      have e2 : (1 / R) ^ 2 = 1 / R ^ 2 := by ring
      have e3 : (1 / Q) ^ 2 = 1 / Q ^ 2 := by ring_nf
      have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / R ^ 2).trans hRs
      rw [e1]; rw [e2, e3] at h3; linarith
    linarith
  have s1 : 1 / R₁ ^ 2 ≤ s := by
    have : 0 ≤ 1 / R₂ ^ 2 := by positivity
    linarith
  have s2 : 1 / R₂ ^ 2 ≤ s := by
    have : 0 ≤ 1 / R₁ ^ 2 := by positivity
    linarith
  have x1 := err R₁ hR1 hi1 s1 ‖G‖ gM
  have x2 := err R₂ hR2 hi2 s2 ‖G‖ gM
  -- sum
  have hk : k1 a τ₂ τ₁ + k1 a τ₁ τ₂ = -1 / a := k1_add a τ₁ τ₂
  have hsum : pairRes a c₁ c₂ y₁ y₂
      = cR (R0 a) / a - ⟪n₁ - e, G⟫_ℝ - ⟪n₂ - -e, -G⟫_ℝ
        + (L3 c₁ (Hone c₁ c₂ a y₂ τ₂) y₁
          - (-⟪n₁ - e, G⟫_ℝ - 1 / (2 * ‖d‖) + 1 / R₁ + k1 a τ₂ τ₁ * (1 - cR (R0 a))))
        + (L3 c₂ (Hone c₂ c₁ a y₁ τ₁) y₂
          - (-⟪n₂ - -e, -G⟫_ℝ - 1 / (2 * ‖d‖) + 1 / R₂ + k1 a τ₁ τ₂ * (1 - cR (R0 a)))) := by
    have hk' : k1 a τ₁ τ₂ = -1 / a - k1 a τ₂ τ₁ := by linarith
    have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
    unfold pairRes Wpair
    rw [hs1, hs2, ← hR1d, ← hR2d, ← hr1d, ← hr2d, ← hτ1, ← hτ2, hd', norm_neg, hk']
    ring
  have hb : ∀ (r R : ℝ), 2 * R0 a < r → 0 < R →
      min 1 (Lam a / r) / R + Lam a / R ^ 2 ≤ Bone a r R := by
    intro r R h hR0'
    exact (Bone_ge hΛ hm0.le (by linarith) hR0'.le).2.1 (by linarith)
  have hb1 := hb r₁ R₁ h1 hR1
  have hb2 := hb r₂ R₂ h2 hR2
  have hB : Btwo a r₁ r₂ ‖d‖ ξ = (θ₁ + θ₂ + 1 / mm a) * M := by
    unfold Btwo
    rw [ite_eq_left ⟨h1.le, h2.le⟩]
  have hμ1 : 0 ≤ min 1 (Lam a / r₁) / R₁ :=
    div_nonneg (le_min zero_le_one (div_nonneg hΛ hr1.le)) hR1.le
  have hμ2 : 0 ≤ min 1 (Lam a / r₂) / R₂ :=
    div_nonneg (le_min zero_le_one (div_nonneg hΛ hr2.le)) hR2.le
  have hΛs : 15120 * s ≤ 100 * (Lam a / R₁ ^ 2) + 100 * (Lam a / R₂ ^ 2) := by
    have e1 : 100 * (Lam a / R₁ ^ 2) + 100 * (Lam a / R₂ ^ 2) = 100 * Lam a * s := by
      rw [hs]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hΛs1 : 0 ≤ Lam a / R₁ ^ 2 := div_nonneg hΛ (sq_nonneg _)
  have hΛs2 : 0 ≤ Lam a / R₂ ^ 2 := div_nonneg hΛ (sq_nonneg _)
  have hmu1 : 2 * min 1 (Lam a / r₁) / R₁ = 2 * (min 1 (Lam a / r₁) / R₁) := by ring
  have hmu2 : 2 * min 1 (Lam a / r₂) / R₂ = 2 * (min 1 (Lam a / r₂) / R₂) := by ring
  have hl2a : 2 * Lam a / R₁ ^ 2 = 2 * (Lam a / R₁ ^ 2) := by ring
  have hl2b : 2 * Lam a / R₂ ^ 2 = 2 * (Lam a / R₂ ^ 2) := by ring
  have hBM : θ₁ * (2 * M) + θ₂ * (2 * M) + 2 * (248 * (M / mm a))
      ≤ 500 * ((θ₁ + θ₂ + 1 / mm a) * M) := by
    have e1 : 500 * ((θ₁ + θ₂ + 1 / mm a) * M)
        = 500 * (θ₁ * M) + 500 * (θ₂ * M) + 500 * (M / mm a) := by ring
    have p1 := mul_nonneg hθ10 hM0
    have p2 := mul_nonneg hθ20 hM0
    have p3 : 0 ≤ M / mm a := div_nonneg hM0 hm0.le
    rw [e1]; linarith
  have hca : |cR (R0 a) / a| ≤ 8 * (Real.log a / a ^ 2) := by
    rw [abs_of_nonneg (div_nonneg c0' ha.le)]
    exact (div_le_self c0' (by linarith)).trans (clog.trans_eq (by ring))
  have hl : 0 ≤ Real.log a / a ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have tri : ∀ x1 x2 x3 x4 x5 : ℝ, |x1 - x2 - x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by
    intro x1 x2 x3 x4 x5
    have := le_abs_self x1; have := neg_abs_le x1
    have := le_abs_self x2; have := neg_abs_le x2
    have := le_abs_self x3; have := neg_abs_le x3
    have := le_abs_self x4; have := neg_abs_le x4
    have := le_abs_self x5; have := neg_abs_le x5
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have p4 : 0 ≤ (θ₁ + θ₂ + 1 / mm a) * M :=
    mul_nonneg (add_nonneg (add_nonneg hθ10 hθ20) (one_div_nonneg.2 hm0.le)) hM0
  rw [hsum, hB]
  refine (tri _ _ _ _ _).trans ?_
  linarith

end Results.Exchange.MR
