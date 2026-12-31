import Results.Exchange.Corrector.Slab
import Results.Exchange.Corrector.Resid

/-! Sizes of `k'` and `k_s'`, and the payments of the terms of Proposition 8. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Cor

variable {a U A C5 r : ℝ}

/-- The powers of `u` that the parameters are. -/
structure Sc (a u : ℝ) : Prop where
  ha : 0 < a
  hu : 100 ≤ u
  L : Lam a = u ^ 2
  m : mm a = u ^ 8
  l2 : Lam a ^ (-(1 / 2) : ℝ) = u⁻¹
  l3 : Lam a ^ (-(3 / 2) : ℝ) = (u ^ 3)⁻¹

/-- `Sc` holds with `u = √Λ`. -/
theorem Big.sc (B : Big a U A) (hU : 100 ≤ U) : Sc a (uu a) :=
  ⟨B.pos, hU.trans B.hu, Lam_eq B.pos, mm_eq B.pos, Lam_half B.pos, Lam_three B.pos⟩

/-- Monotonicity of inverse powers. -/
theorem inv_pow_le {u : ℝ} (hu : 1 ≤ u) {i j : ℕ} (h : i ≤ j) : (u ^ j)⁻¹ ≤ (u ^ i)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) i) (pow_le_pow_right₀ hu h)

/-- `(x)^(-5/4) ≤ (y^4)^(-5/4) = y^(-5)`. -/
theorem rpow_neg_le {x y : ℝ} (hy : 0 < y) (h : y ^ 4 ≤ x) :
    x ^ (-(5 / 4) : ℝ) ≤ (y ^ 5)⁻¹ := by
  have e : (y ^ 4) ^ (-(5 / 4) : ℝ) = (y ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast y 4, ← Real.rpow_mul hy.le, ← Real.rpow_natCast y 5,
      ← Real.rpow_neg hy.le]
    norm_num
  rw [← e]
  exact Real.rpow_le_rpow_of_nonpos (pow_pos hy 4) h (by norm_num)

/-- `x = (x^(1/4))^4`. -/
theorem fourth_root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx]
  norm_num

/-- `x^(-5/4)` as a power of the fourth root. -/
theorem rpow_root {x : ℝ} (hx : 0 ≤ x) : x ^ (-(5 / 4) : ℝ) = ((x ^ (1 / 4 : ℝ)) ^ 5)⁻¹ := by
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 5, ← Real.rpow_mul hx, ← Real.rpow_neg hx]
  norm_num

/-- `k_s' ≤ 3 C₅ u⁻³`. -/
theorem ks1_le {u : ℝ} (S : Sc a u) (hC : 0 ≤ C5) (s : ℝ) : ks1 C5 a s ≤ C5 * (3 / u ^ 3) := by
  have hu1 : 1 ≤ u := by linarith [S.hu]
  have hu0 : 0 < u := by linarith
  have p0 := (spl_bounds s).1
  rw [ks1_eq]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 : ksq a s ≤ (u ^ 3)⁻¹ + (u ^ 3)⁻¹ := by
    unfold ksq
    rw [S.l3, S.m, one_div]
    refine (mul_le_of_le_one_right (by positivity) (qs_bounds s).2).trans ?_
    exact add_le_add le_rfl (inv_pow_le hu1 (by norm_num))
  have h2 : ksp a s ≤ (u ^ 3)⁻¹ := by
    unfold ksp
    rw [S.l2, S.m]
    have h3 : (u ^ 8 + spl s) ^ (-(5 / 4) : ℝ) ≤ ((u ^ 2) ^ 5)⁻¹ :=
      rpow_neg_le (by positivity) (by rw [← pow_mul]; norm_num; linarith)
    refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hu0.le)).trans ?_
    rw [← pow_mul, ← mul_inv, ← pow_succ']
    exact inv_pow_le hu1 (by norm_num)
  rw [div_eq_mul_inv]
  linarith

/-- Far up the slab `k_s'` is much smaller: `s ≥ m/4`. -/
theorem ks1_far {u s : ℝ} (S : Sc a u) (hC : 0 ≤ C5) (hs : u ^ 8 / 4 ≤ s) :
    ks1 C5 a s ≤ C5 * (33 / u ^ 11) := by
  have hu1 : 1 ≤ u := by linarith [S.hu]
  have hu0 : 0 < u := by linarith
  have h8 : 0 < u ^ 8 := pow_pos hu0 8
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have p0 := (spl_bounds s).1
  rw [ks1_eq]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hq : qs s ≤ 16 / u ^ 8 := by
    refine (qs_le_inv hs0).trans ?_
    rw [div_le_div_iff₀ (by positivity) h8]
    linarith
  have h1 : ksq a s ≤ 32 * (u ^ 11)⁻¹ := by
    unfold ksq
    rw [S.l3, S.m, one_div]
    have h2 : (u ^ 3)⁻¹ + (u ^ 8)⁻¹ ≤ 2 * (u ^ 3)⁻¹ := by
      have := inv_pow_le hu1 (i := 3) (j := 8) (by norm_num)
      linarith
    refine (mul_le_mul h2 hq (qs_bounds s).1.le (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h2 : ksp a s ≤ (u ^ 11)⁻¹ := by
    unfold ksp
    rw [S.l2, S.m]
    have h3 : (u ^ 8 + spl s) ^ (-(5 / 4) : ℝ) ≤ ((u ^ 2) ^ 5)⁻¹ :=
      rpow_neg_le (by positivity) (by rw [← pow_mul]; norm_num; linarith)
    refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hu0.le)).trans (le_of_eq ?_)
    rw [← pow_mul, ← mul_inv, ← pow_succ']
  rw [div_eq_mul_inv]
  linarith

/-- `k'/C₅ ≤ 4/u`. -/
theorem kr_le {u : ℝ} (S : Sc a u) (hr : 0 ≤ r) : kr a r ≤ 4 / u := by
  have hu1 : 1 ≤ u := by linarith [S.hu]
  have hu0 : 0 < u := by linarith
  have hL : 0 < Lam a := by rw [S.L]; positivity
  have hm : 0 < mm a := by rw [S.m]; positivity
  obtain ⟨hD, hDm, _, _, _⟩ := Dm_bounds S.ha r
  have hmu : (mm a)⁻¹ ≤ u⁻¹ := by
    rw [S.m]; simpa using inv_pow_le hu1 (i := 1) (j := 8) (by norm_num)
  have h1 : t1 a r ≤ u⁻¹ := by
    refine le_trans ?_ hmu
    unfold t1
    rw [div_le_iff₀ (mul_pos (by linarith) hD), ← div_eq_inv_mul, le_div_iff₀ hm]
    exact mul_le_mul (by linarith) hDm hm.le (by linarith)
  have h2 : t2 a r ≤ u⁻¹ := by
    have h3 : t2 a r ≤ Lam a / mm a ^ 2 :=
      div_le_div_of_nonneg_left hL.le (pow_pos hm 2) (pow_le_pow_left₀ hm.le hDm 2)
    refine h3.trans ?_
    rw [S.L, S.m]
    have : u ^ 2 / (u ^ 8) ^ 2 = (u ^ 14)⁻¹ := by field_simp
    rw [this]
    simpa using inv_pow_le hu1 (i := 1) (j := 14) (by norm_num)
  have h3 : t3 a r ≤ u⁻¹ := by
    refine le_trans ?_ hmu
    unfold t3
    rw [one_div]
    refine div_le_self (inv_nonneg.2 hm.le) ?_
    have : 0 ≤ (r / (8 * Lam a)) ^ 4 := by positivity
    linarith
  have h4 : t4 a r ≤ u⁻¹ := by
    unfold t4
    rw [S.l2]
    exact mul_le_of_le_one_right (inv_nonneg.2 hu0.le)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  unfold kr
  rw [div_eq_mul_inv]
  linarith

/-- What is known about an electron at distance `r` when `k'` is taken at `rt = τ + R₀`. -/
structure Near (a r rt R : ℝ) : Prop where
  r0 : 0 < r
  ra : r ≤ a
  R0le : R0 a ≤ rt
  near : |rt - r| ≤ 5 * Real.log a
  R2 : mm a / 2 ≤ R
  aR : a - r ≤ R

variable {rt R u : ℝ}

/-- Payment of the first two terms of (i), and of (ii). -/
theorem pay_kr (S : Sc a u) (hlg : 0 ≤ Real.log a) (hL : 48 * Real.log a ≤ Lam a)
    (hR0 : R0 a = 3 * Real.log a) (N : Near a r rt R) :
    min 1 (Lam a / r) / R ≤ 12 * kr a rt ∧ Lam a / R ^ 2 ≤ 16 * kr a rt ∧
      (r ≤ 8 * Lam a → 1 / mm a ≤ 17 * kr a rt) := by
  have hu0 : 0 < u := by linarith [S.hu]
  have hL0 : 0 < Lam a := by rw [S.L]; positivity
  have hm0 : 0 < mm a := by rw [S.m]; positivity
  have hLm : 2 * Lam a ≤ mm a := by
    have h1 : 2 ≤ u ^ 6 := by
      have h2 : 2 ≤ u := by linarith [S.hu]
      exact h2.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [S.L, S.m, show u ^ 8 = u ^ 6 * u ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hrt0 : 0 ≤ rt := le_trans (by rw [hR0]; positivity) N.R0le
  have hR : 0 < R := lt_of_lt_of_le (by linarith) N.R2
  obtain ⟨n1, n2, n3, n4⟩ := t_nonneg S.ha hrt0
  obtain ⟨hD, _, _, hDu, _⟩ := Dm_bounds S.ha rt
  obtain ⟨h1, h2⟩ := abs_le.1 N.near
  have hRm := N.R2
  have haR := N.aR
  have hra := N.ra
  have hD4 : Dm a rt ≤ 4 * R := by
    refine hDu.trans ?_
    have : |a - rt| ≤ (a - r) + 5 * Real.log a := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hkr : ∀ t, t = t1 a rt ∨ t = t2 a rt ∨ t = t3 a rt → t ≤ kr a rt := by
    intro t ht
    unfold kr
    rcases ht with h | h | h <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · have hmin : min 1 (Lam a / r) * (Lam a + rt) ≤ 3 * Lam a := by
      have hr := N.r0
      have hp : 0 ≤ Lam a + rt := by linarith
      rcases le_total r (Lam a) with h | h
      · refine (mul_le_of_le_one_left hp (min_le_left _ _)).trans ?_
        linarith
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hr,
          show 3 * Lam a * r = Lam a * (3 * r) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
    have h3 : min 1 (Lam a / r) / R ≤ 12 * t1 a rt := by
      have hp : 0 < Lam a + rt := by linarith
      have h4 : Lam a / ((Lam a + rt) * (4 * R)) ≤ t1 a rt :=
        div_le_div_of_nonneg_left hL0.le (mul_pos hp hD) (mul_le_mul_of_nonneg_left hD4 hp.le)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num))
      rw [mul_div_assoc', div_le_div_iff₀ hR (mul_pos hp (by positivity))]
      have := mul_le_mul_of_nonneg_right hmin (by positivity : (0 : ℝ) ≤ 4 * R)
      linear_combination this
    exact h3.trans (mul_le_mul_of_nonneg_left (hkr _ (Or.inl rfl)) (by norm_num))
  · have h3 : Lam a / R ^ 2 ≤ 16 * t2 a rt := by
      have h4 : Lam a / (4 * R) ^ 2 ≤ t2 a rt :=
        div_le_div_of_nonneg_left hL0.le (pow_pos hD 2) (pow_le_pow_left₀ hD.le hD4 2)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by norm_num))
      field_simp
      ring
    exact h3.trans (mul_le_mul_of_nonneg_left (hkr _ (Or.inr (Or.inl rfl))) (by norm_num))
  · intro hr4
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hkr _ (Or.inr (Or.inr rfl))) (by norm_num))
    have h16 : rt / (8 * Lam a) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h0 : 0 ≤ rt / (8 * Lam a) := by positivity
    have h17 : 1 + (rt / (8 * Lam a)) ^ 4 ≤ 17 := by
      have := pow_le_pow_left₀ h0 h16 4
      linarith
    unfold t3
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm (17 : ℝ)]
    exact mul_le_mul_of_nonneg_left h17 (by positivity)

/-- Payment by the fourth term, for `r ≥ 2R₀`. -/
theorem pay_far (S : Sc a u) (hlg : 1 ≤ Real.log a) (hR0 : R0 a = 3 * Real.log a)
    (N : Near a r rt R) (hr : 2 * R0 a ≤ r) : u⁻¹ * r ^ (-(5 / 4) : ℝ) ≤ 4 * kr a rt := by
  have hu0 : 0 < u := by linarith [S.hu]
  have hrt0 : 0 ≤ rt := le_trans (by rw [hR0]; linarith) N.R0le
  obtain ⟨n1, n2, n3, _⟩ := t_nonneg S.ha hrt0
  obtain ⟨h1, h2⟩ := abs_le.1 N.near
  have hr1 : 0 < 1 + rt := by linarith
  have h3 : 1 + rt ≤ 3 * r := by rw [hR0] at hr; linarith
  have h4 : (3 * r) ^ (-(5 / 4) : ℝ) ≤ (1 + rt) ^ (-(5 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr1 h3 (by norm_num)
  have h5 : r ^ (-(5 / 4) : ℝ) / 4 ≤ (3 * r) ^ (-(5 / 4) : ℝ) := by
    rw [Real.mul_rpow (by norm_num) N.r0.le, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg N.r0.le _)
    have h6 : (3 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
      have h7 : ((3 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ 4 ^ 4 := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
          show (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h7
    rw [Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h6
  have h8 : u⁻¹ * (r ^ (-(5 / 4) : ℝ) / 4) ≤ t4 a rt := by
    unfold t4
    rw [S.l2]
    exact mul_le_mul_of_nonneg_left (h5.trans h4) (inv_nonneg.2 hu0.le)
  have h9 : t4 a rt ≤ kr a rt := by unfold kr; linarith
  linarith

/-- The repulsion term (iii) of one moving electron, paid by `k'` and `k_s'`. -/
theorem pay_two {s M K κ : ℝ} (S : Sc a u) (hr : 0 < r) (hM0 : 0 ≤ M) (hMq : M ≤ 4 * qs s)
    (hMs : 0 < s → M ≤ 1 / s) (hnear : r ≤ 8 * Lam a → mm a / 4 ≤ s)
    (hlow : s < mm a / 4 → mm a / 5 ≤ r) (hκ : ksq a s + ksp a s ≤ κ)
    (hK0 : 0 ≤ K) (hK4 : u⁻¹ * r ^ (-(5 / 4) : ℝ) ≤ 4 * K)
    (hK3 : r ≤ 8 * Lam a → 1 / mm a ≤ 17 * K) :
    (min 2 √(2 * Lam a / r) + 1 / mm a) * M
      ≤ 40 * (K + if 8 * Lam a ≤ r then κ else 0) := by
  have hu0 : 0 < u := by linarith [S.hu]
  have hu1 : 1 ≤ u := by linarith [S.hu]
  have h8 : 0 < u ^ 8 := pow_pos hu0 8
  have p0 := (spl_bounds s).1
  have hq := qs_bounds s
  have hks := ks_parts_nonneg S.ha s
  have hκ0 : 0 ≤ κ := le_trans (add_nonneg hks.1 hks.2) hκ
  have hθ0 : 0 ≤ min 2 √(2 * Lam a / r) := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hksq : (u ^ 3)⁻¹ * qs s + (u ^ 8)⁻¹ * qs s ≤ κ := by
    refine le_trans ?_ hκ
    have : ksq a s = (u ^ 3)⁻¹ * qs s + (u ^ 8)⁻¹ * qs s := by
      unfold ksq; rw [S.l3, S.m]; ring
    rw [this]
    linarith [hks.2]
  have hθu : min 2 √(2 * Lam a / r) ≤ √2 * u * (√r)⁻¹ := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [S.L, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hu0.le,
      div_eq_mul_inv]
  have hmr : 1 / mm a = (u ^ 8)⁻¹ := by rw [S.m, one_div]
  -- the far part of the slab
  have far : mm a / 4 ≤ s → min 2 √(2 * Lam a / r) * M
      ≤ 2 * (u⁻¹ * r ^ (-(5 / 4) : ℝ)) + 2 * (u⁻¹ * s ^ (-(5 / 4) : ℝ)) := by
    intro hs
    rw [S.m] at hs
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    set ρ := r ^ (1 / 4 : ℝ) with hρ
    set σ := s ^ (1 / 4 : ℝ) with hσ
    have ρ0 : 0 < ρ := Real.rpow_pos_of_pos hr _
    have σ0 : 0 < σ := Real.rpow_pos_of_pos hs0 _
    have er : r = ρ ^ 4 := (fourth_root hr.le).symm
    have es : s = σ ^ 4 := (fourth_root hs0.le).symm
    have esr : √r = ρ ^ 2 := by
      rw [er, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hσu : u ^ 2 ≤ √2 * σ := by
      have h1 : (u ^ 2) ^ 4 ≤ (√2 * σ) ^ 4 := by
        have e : (√2) ^ 4 = 4 := by
          rw [show (√2) ^ 4 = ((√2) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
          norm_num
        rw [mul_pow, e, ← es, ← pow_mul]
        change u ^ 8 ≤ 4 * s
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
    have key : (ρ ^ 2)⁻¹ * (σ ^ 3)⁻¹ ≤ (ρ ^ 5)⁻¹ + (σ ^ 5)⁻¹ := by
      rcases le_total ρ σ with h | h
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        rw [show ρ ^ 5 = ρ ^ 2 * ρ ^ 3 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ0.le h 3) (by positivity)
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        rw [← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        rw [show σ ^ 5 = σ ^ 2 * σ ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ σ0.le h 2) (by positivity)
    have h1 : min 2 √(2 * Lam a / r) * M ≤ √2 * u * (ρ ^ 2)⁻¹ * (1 / s) := by
      rw [← esr]
      exact mul_le_mul hθu (hMs hs0) hM0 (by positivity)
    have h2 : √2 * u * (ρ ^ 2)⁻¹ * (1 / s) ≤ 2 * u⁻¹ * ((ρ ^ 2)⁻¹ * (σ ^ 3)⁻¹) := by
      have h3 : √2 * u ^ 2 ≤ 2 * σ := by
        have h4 := mul_le_mul_of_nonneg_left hσu (Real.sqrt_nonneg 2)
        rwa [← mul_assoc, Real.mul_self_sqrt (by norm_num)] at h4
      have e : √2 * u * (ρ ^ 2)⁻¹ * (1 / s)
          = (√2 * u ^ 2) * (u⁻¹ * (ρ ^ 2)⁻¹ * (σ ^ 4)⁻¹) := by
        rw [es]; field_simp
      have e' : 2 * u⁻¹ * ((ρ ^ 2)⁻¹ * (σ ^ 3)⁻¹)
          = (2 * σ) * (u⁻¹ * (ρ ^ 2)⁻¹ * (σ ^ 4)⁻¹) := by
        field_simp
      rw [e, e']
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : 2 * u⁻¹ * ((ρ ^ 2)⁻¹ * (σ ^ 3)⁻¹)
        ≤ 2 * u⁻¹ * ((ρ ^ 5)⁻¹ + (σ ^ 5)⁻¹) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    rw [rpow_root hr.le, rpow_root hs0.le, ← hρ, ← hσ]
    refine h1.trans (h2.trans (h5.trans (le_of_eq ?_)))
    ring
  -- the term with `1/m`
  have small : (1 / mm a) * M ≤ 4 * ((u ^ 8)⁻¹ * qs s) := by
    rw [hmr]
    refine (mul_le_mul_of_nonneg_left hMq (by positivity)).trans (le_of_eq ?_)
    ring
  have q3 : 0 ≤ (u ^ 3)⁻¹ * qs s := mul_nonneg (by positivity) hq.1.le
  have q8 : 0 ≤ (u ^ 8)⁻¹ * qs s := mul_nonneg (by positivity) hq.1.le
  rw [add_mul]
  by_cases hr8 : 8 * Lam a ≤ r
  · rw [ite_eq_left hr8]
    by_cases hs : s < mm a / 4
    · have h1 := hlow hs
      rw [S.m] at h1
      have hθ : min 2 √(2 * Lam a / r) ≤ 4 * (u ^ 3)⁻¹ := by
        refine (min_le_right _ _).trans ?_
        rw [Real.sqrt_le_left (by positivity), S.L, div_le_iff₀ hr]
        have e : (4 * (u ^ 3)⁻¹) ^ 2 * (u ^ 8 / 5) = 16 / 5 * u ^ 2 := by
          field_simp
          ring
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (4 * (u ^ 3)⁻¹))
        rw [e] at h2
        have : 0 ≤ u ^ 2 := sq_nonneg _
        linarith
      have h2 : min 2 √(2 * Lam a / r) * M ≤ 16 * ((u ^ 3)⁻¹ * qs s) := by
        refine (mul_le_mul hθ hMq hM0 (by positivity)).trans (le_of_eq ?_)
        ring
      linarith
    · have h1 := far (le_of_not_gt hs)
      have hs' : u ^ 8 / 4 ≤ s := by rw [← S.m]; exact le_of_not_gt hs
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs'
      have h2 : u⁻¹ * s ^ (-(5 / 4) : ℝ) ≤ 10 * ksp a s := by
        unfold ksp
        rw [S.l2, S.m]
        have hsp : spl s ≤ 2 * s := by
          have := (spl_bounds s).2.2
          rw [max_eq_left hs0.le] at this
          have h100 : 100 ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) S.hu 8
          have : (1 : ℝ) ≤ s := by
            have : (4 : ℝ) ≤ 100 ^ 8 := by norm_num
            linarith
          linarith
        have h3 : u ^ 8 + spl s ≤ 6 * s := by linarith
        have h4 : (6 * s) ^ (-(5 / 4) : ℝ) ≤ (u ^ 8 + spl s) ^ (-(5 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
        have h5 : s ^ (-(5 / 4) : ℝ) / 10 ≤ (6 * s) ^ (-(5 / 4) : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hs0.le, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0.le _)
          rw [Real.rpow_neg (by norm_num)]
          refine inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
          have h7 : ((6 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ 10 ^ 4 := by
            rw [← Real.rpow_natCast ((6 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
              show (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h7
        have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) (inv_nonneg.2 hu0.le)
        linarith
      have h3 : ksp a s + (u ^ 8)⁻¹ * qs s ≤ κ := by
        refine le_trans ?_ hκ
        have : ksq a s = (u ^ 3)⁻¹ * qs s + (u ^ 8)⁻¹ * qs s := by
          unfold ksq; rw [S.l3, S.m]; ring
        rw [this]
        linarith
      linarith [hks.2]
  · have hr8' : r ≤ 8 * Lam a := le_of_not_ge hr8
    rw [ite_eq_right hr8, add_zero]
    have hs := hnear hr8'
    have hs' : u ^ 8 / 4 ≤ s := by rw [← S.m]; exact hs
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs'
    have h1 := far hs
    have h2 : u⁻¹ * s ^ (-(5 / 4) : ℝ) ≤ 6 * (u ^ 11)⁻¹ := by
      have h3 : s ^ (-(5 / 4) : ℝ) ≤ (u ^ 8 / 4) ^ (-(5 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hs' (by norm_num)
      have h4 : (u ^ 8 / 4) ^ (-(5 / 4) : ℝ) ≤ 6 * (u ^ 10)⁻¹ := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        have e : (u ^ 8) ^ (-(5 / 4) : ℝ) = (u ^ 10)⁻¹ := by
          rw [← Real.rpow_natCast u 8, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 10,
            ← Real.rpow_neg hu0.le]
          norm_num
        have h5 : 1 / 6 ≤ (4 : ℝ) ^ (-(5 / 4) : ℝ) := by
          rw [Real.rpow_neg (by norm_num), one_div]
          refine inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
          have h7 : ((4 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ 6 ^ 4 := by
            rw [← Real.rpow_natCast ((4 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
              show (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h7
        rw [e, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        have h8 := mul_le_mul_of_nonneg_left h5
          (by positivity : (0 : ℝ) ≤ 6 * (u ^ 10)⁻¹)
        linarith
      refine (mul_le_mul_of_nonneg_left (h3.trans h4) (inv_nonneg.2 hu0.le)).trans
        (le_of_eq ?_)
      field_simp
    have h3 := hK3 hr8'
    rw [hmr] at h3
    have h4 : 204 * (u ^ 11)⁻¹ ≤ (u ^ 8)⁻¹ := by
      have h5 : 204 ≤ u ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) S.hu 3
        norm_num at this
        linarith
      have e : (u ^ 8)⁻¹ = u ^ 3 * (u ^ 11)⁻¹ := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have h6 : (u ^ 8)⁻¹ * qs s ≤ (u ^ 8)⁻¹ := mul_le_of_le_one_right (by positivity) hq.2
    have hqs : qs s ≤ 1 / 4 := by
      refine (qs_le_inv hs0.le).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h100 : 100 ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) S.hu 8
      have : (24 : ℝ) ≤ 100 ^ 8 := by norm_num
      linarith
    have h7 : (u ^ 8)⁻¹ * qs s ≤ (u ^ 8)⁻¹ * (1 / 4) :=
      mul_le_mul_of_nonneg_left hqs (by positivity)
    linarith

end Results.Exchange.Cor
