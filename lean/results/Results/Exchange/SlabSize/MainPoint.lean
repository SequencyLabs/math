import Results.Exchange.SlabSize.Point

/-! The main term on the slab: the pointwise bound (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The algebra of the bound `e^(2h) ≤ const (1 + ξ*) / H`. -/
theorem alg_bound {a Af u xp xq w H Rp Rq ff : ℝ} (ha : 8 ≤ a) (hH : 1 ≤ H)
    (hff : ff ≤ Af ^ 4 * (1 + u) / (1 + 2 * a)) (hff0 : 0 ≤ ff) (hu : 0 ≤ u)
    (hxp : Rp ≤ 1 + xp) (hxq : Rq ≤ 1 + xq) (hRp : 0 < Rp) (hRq : 0 < Rq)
    (hRR : a * H / 4 ≤ Rp * Rq) (hw0 : 0 ≤ w) (hw : w ≤ 3 * H / a) :
    ff * ((1 + 2 * a) / (1 + xp)) ^ 2 * ((1 + 2 * a) / (1 + xq)) ^ 2 * w
      ≤ 1296 * Af ^ 4 * (1 + u) / H := by
  have a0 : 0 < a := by linarith
  have H0 : 0 < H := by linarith
  have h2a : 0 < 1 + 2 * a := by linarith
  have b1 : ((1 + 2 * a) / (1 + xp)) ^ 2 ≤ ((1 + 2 * a) / Rp) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg h2a.le (by linarith))
      (div_le_div_of_nonneg_left h2a.le hRp hxp) 2
  have b2 : ((1 + 2 * a) / (1 + xq)) ^ 2 ≤ ((1 + 2 * a) / Rq) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg h2a.le (by linarith))
      (div_le_div_of_nonneg_left h2a.le hRq hxq) 2
  have step : ff * ((1 + 2 * a) / (1 + xp)) ^ 2 * ((1 + 2 * a) / (1 + xq)) ^ 2 * w
      ≤ Af ^ 4 * (1 + u) / (1 + 2 * a) * ((1 + 2 * a) / Rp) ^ 2 * ((1 + 2 * a) / Rq) ^ 2
        * (3 * H / a) := by
    have n1 : 0 ≤ Af ^ 4 * (1 + u) / (1 + 2 * a) := hff0.trans hff
    exact mul_le_mul (mul_le_mul (mul_le_mul hff b1 (sq_nonneg _) n1) b2 (sq_nonneg _)
      (mul_nonneg n1 (sq_nonneg _))) hw hw0
      (mul_nonneg (mul_nonneg n1 (sq_nonneg _)) (sq_nonneg _))
  refine step.trans ?_
  have e : Af ^ 4 * (1 + u) / (1 + 2 * a) * ((1 + 2 * a) / Rp) ^ 2 * ((1 + 2 * a) / Rq) ^ 2
      * (3 * H / a) = Af ^ 4 * (1 + u) * (3 * H * (1 + 2 * a) ^ 3) / (a * (Rp * Rq) ^ 2) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) H0]
  have c1 : (1 + 2 * a) ^ 3 ≤ 27 * a ^ 3 := by
    have : (1 + 2 * a) ^ 3 ≤ (3 * a) ^ 3 := pow_le_pow_left₀ h2a.le (by linarith) 3
    nlinarith
  have c2 : (a * H / 4) ^ 2 ≤ (Rp * Rq) ^ 2 := pow_le_pow_left₀ (by positivity) hRR 2
  have d1 : 3 * H * (1 + 2 * a) ^ 3 * H ≤ 1296 * (a * (a * H / 4) ^ 2) := by
    have := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 3 * H * H by positivity)
    nlinarith
  have d2 := d1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 a0.le)
    (by norm_num : (0 : ℝ) ≤ 1296))
  have := mul_le_mul_of_nonneg_left d2
    (show 0 ≤ Af ^ 4 * (1 + u) by positivity)
  nlinarith

/-- `e^(2F) ≤ 1 - |t₁ - t₂| / a`. -/
theorem exp_Fpq {a t₁ t₂ : ℝ} (ha : 0 < a) (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h : |t₁ - t₂| < a) :
    Real.exp (2 * Fpq a t₁ t₂) ≤ 1 - |t₁ - t₂| / a := by
  have w : 0 < 1 - |t₁ - t₂| / a := by
    have := (div_lt_one ha).2 h
    linarith
  have m : |t₁ - t₂| ≤ t₁ + t₂ := abs_le.2 ⟨by linarith, by linarith⟩
  have e : 2 * Fpq a t₁ t₂ = Real.log (1 - |t₁ - t₂| / a) - (t₁ + t₂ - |t₁ - t₂|) / a := by
    unfold Fpq; ring
  rw [e, Real.exp_sub, Real.exp_log w]
  refine div_le_self w.le (Real.one_le_exp (div_nonneg (by linarith) ha.le))

/-- The main term. -/
def gmain (C5 : ℝ) (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (hfun C a p q x + Kcor C5 C a p q x) * eta C a K p q x

/-- What holds at a point of the slab where the main term does not vanish. -/
def MainAt (C0 C5 K a : ℝ) (C : Fin n → E3) (p q : Fin n) (x : Pos n) : Prop :=
  lon C a p q (x p) ∈ Icc 0 a ∧ 1 ≤ Hl a (lon C a p q (x p)) ∧
    gmain C5 C a K p q x ^ 2 * omg C p q x
      ≤ C0 * Real.exp (-2 * a) * (Hl a (lon C a p q (x p)))⁻¹
        * (1 + rad C a p q (x p) + rad C a p q (x q))
        * Real.exp (-excl a (lon C a p q (x p)) (rad C a p q (x p)))
        * Real.exp (-excl a (lon C a p q (x q)) (rad C a p q (x q)))
        * ∏ i ∈ others p q, Real.exp (-(2 * ‖x i - C i‖))

set_option maxHeartbeats 1000000 in
-- one long pointwise estimate with many names in the context
/-- The pointwise bound of the main term. -/
theorem main_point (hn : n = 2 ∨ n = 3) {C5 : ℝ} (h5 : 1 ≤ C5) : ∃ C0 : ℝ, 0 < C0 ∧
    ∀ K, 4 ≤ K → ∀ᶠ a in atTop, 8 ≤ a ∧ ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q → ∀ x,
      |slab C a p q x| ≤ 2 → gmain C5 C a K p q x ≠ 0 → MainAt C0 C5 K a C p q x := by
  obtain ⟨As, hsize⟩ := main_size hn C5 h5
  obtain ⟨At0, htau⟩ := tau_size
  obtain ⟨Af, Af0, hf⟩ := frep_size
  set A := max At0 0 with hA
  have A0' : 0 ≤ A := le_max_right _ _
  have AA : At0 ≤ A := le_max_left _ _
  refine ⟨1296 * Af ^ 4 * 5 * Real.exp 2, by positivity, fun K hK => ?_⟩
  filter_upwards [hsize K (by linarith) 1 one_pos, eventually_bigM A K]
    with a hs B
  refine ⟨B.a8, fun C hC p q hpq x hslab hg => ?_⟩
  have a8 := B.a8
  have a0 : 0 < a := by linarith
  have lA := B.log
  have l0 : 0 ≤ Real.log a := by linarith
  have L2 := B.Lam2
  have Lm := B.Lamm
  have lm := B.logm
  have m0 : 0 < mm a := by linarith
  have Kl : 4 * Real.log a ≤ K * Real.log a := mul_le_mul_of_nonneg_right hK l0
  have K0 : 0 < 4 * K * Real.log a := by linarith
  have hη : eta C a K p q x ≠ 0 := fun h => hg (by unfold gmain; rw [h, mul_zero])
  obtain ⟨sR, sS, sE, sF, sT, sO⟩ := eta_support m0 (by linarith) K0 hη
  -- the coordinates
  set rp := ‖x p - C p‖ with hrp
  set Rp := ‖x p - C q‖ with hRp
  set rq := ‖x q - C q‖ with hrq
  set Rq := ‖x q - C p‖ with hRq
  set lp := lon C a p q (x p) with hlp
  set lq := lon C a p q (x q) with hlq
  set ρp := rad C a p q (x p) with hρp
  set ρq := rad C a p q (x q) with hρq
  have ρp0 : 0 ≤ ρp := norm_nonneg _
  have ρq0 : 0 ≤ ρq := norm_nonneg _
  have rpl : lp ≤ rp := by
    rw [hrp, norm_P a0 hC hpq]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have Rpl : a - lp ≤ Rp := by
    rw [hRp, norm_Q a0 hC hpq]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have Rql : lq ≤ Rq := by
    rw [hRq, norm_P a0 hC hpq]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have rql : a - lq ≤ rq := by
    rw [hrq, norm_Q a0 hC hpq]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have Ep : rp + Rp - a = excl a lp ρp := excess_eq a0 hC hpq (x p)
  have Eq' : Rq + rq - a = excl a lq ρq := excess_eq a0 hC hpq (x q)
  have EpL : rp + Rp - a ≤ Lam a := sE
  have EqL : rq + Rq - a ≤ Lam a := sF
  have Eq0 : 0 ≤ rq + Rq - a := Chan.exc_nonneg (y := x q) (hC q p hpq.symm)
  have sl : slab C a p q x = lq - lp := slab_eq C a p q x
  obtain ⟨sl1, sl2⟩ := abs_le.1 (sl ▸ hslab)
  -- the longitudinal position
  have h1 : mm a / 2 - Lam a ≤ a - lp := by linarith
  have h2 : mm a / 2 - Lam a ≤ lq := by linarith
  have h3 : mm a / 2 - Lam a - 2 ≤ lp := by linarith
  have lp0 : 0 ≤ lp := by linarith
  have lpa : lp ≤ a := by linarith
  set H := Hl a lp with hH
  have Hm : H = min lp (a - lp) := by
    rw [hH]; unfold Hl; exact max_eq_right (le_min lp0 (by linarith))
  have Hm4 : mm a / 4 ≤ H := by
    rw [Hm]; exact le_min (by linarith) (by linarith)
  have H12 : 12 * Real.log a ≤ H := by linarith
  have H1 : 1 ≤ H := by linarith
  have Hlp : H ≤ lp := Hm ▸ min_le_left _ _
  have Hla : H ≤ a - lp := Hm ▸ min_le_right _ _
  -- the radii
  have hR0 : R0 a = 3 * Real.log a := rfl
  have R05 : 5 ≤ R0 a := by linarith
  have rp2 : 2 * R0 a ≤ rp := by linarith
  have rq2 : 2 * R0 a ≤ rq := by
    have : mm a / 4 ≤ rq := by linarith
    linarith
  have rpa : rp ≤ a := by linarith
  have rqa : rq ≤ a := by linarith
  -- the residence times
  have cR1 := (cR_bounds R05).2
  have cR0 := (cR_bounds R05).1
  have ex : Real.exp (-R0 a) = (a ^ 3)⁻¹ := by
    rw [hR0, Real.exp_neg, show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num,
      Real.exp_natCast_mul, Real.exp_log a0]
  have cRa : cR (R0 a) * a ≤ 1 / 2 := by
    rw [ex] at cR1
    refine (mul_le_mul_of_nonneg_right cR1 a0.le).trans ?_
    have e : 8 * (a ^ 3)⁻¹ * a = 8 / a ^ 2 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  have low : ∀ r, 0 ≤ r → r ≤ a → r - R0 a - A - 1 ≤ tau (R0 a) r := by
    intro r r0 ra
    obtain ⟨t0, t1, _, _⟩ := htau (R0 a) r R05 r0
    have m1 : max (r - R0 a) 0 ≤ a := max_le (by linarith) a0.le
    have := mul_le_mul_of_nonneg_left m1 cR0.le
    have := le_max_left (r - R0 a) 0
    linarith
  have up : ∀ r, R0 a ≤ r → r ≤ a → 0 ≤ tau (R0 a) r ∧
      tau (R0 a) r ≤ r - R0 a + A + Real.log a := by
    intro r r0 ra
    obtain ⟨t0, _, t2, _⟩ := htau (R0 a) r R05 (by linarith)
    refine ⟨t0, ?_⟩
    have m1 : max (r - R0 a) 0 = r - R0 a := max_eq_left (by linarith)
    have m2 : max 1 (r / R0 a) ≤ a := by
      refine max_le (by linarith) ?_
      exact (div_le_self (by linarith) (by linarith)).trans ra
    have := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) m2
    linarith
  have tip : ti C a p x = tau (R0 a) rp := rfl
  have tiq : ti C a q x = tau (R0 a) rq := rfl
  set tp := tau (R0 a) rp with htp
  set tq := tau (R0 a) rq with htq
  obtain ⟨tp0, tpu⟩ := up rp (by linarith) rpa
  obtain ⟨tq0, tqu⟩ := up rq (by linarith) rqa
  have tpl := low rp (norm_nonneg _) rpa
  have tql := low rq (norm_nonneg _) rqa
  rw [← htp] at tp0 tpu tpl
  rw [← htq] at tq0 tqu tql
  have qa : |tp - tq| < a := by
    have b1 : tp < a := by linarith
    have b2 : tq < a := by linarith
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have q3 : a - 3 * H ≤ |tp - tq| := by
    rcases le_total lp (a - lp) with h | h
    · have e : H = lp := by rw [Hm, min_eq_left h]
      have : a - 3 * H ≤ tq - tp := by linarith
      exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · have e : H = a - lp := by rw [Hm, min_eq_right h]
      have : a - 3 * H ≤ tp - tq := by linarith
      exact this.trans (le_abs_self _)
  -- the stars and `h`
  have stp : star a (C p) (x p) = x p := star_far (by linarith) rp2
  have stq : star a (C q) (x q) = x q := star_far (by linarith) rq2
  have sts : slab C a p q (stars C a x) = slab C a p q x := by
    simp only [slab, stars, stp, stq]
  set u := ‖x q - x p‖ + slab C a p q x with hu
  have xiSu : xiS C a p q x = u := by
    unfold xiS; rw [sts]; simp only [stars, stp, stq, hu]
  set ξp := Rp - rp + a with hξp
  set ξq := Rq - rq + a with hξq
  have hh : hfun C a p q x = Real.log (frep u / frep (2 * a))
      - Real.log ((1 + ξp) / (1 + 2 * a)) - Real.log ((1 + ξq) / (1 + 2 * a))
      + Fpq a tp tq := by
    unfold hfun
    rw [xiSu, tip, tiq]
    simp only [xij, stars, stp, stq, hξp, hξq, hRp, hrp, hRq, hrq]
  have u0 : 0 ≤ u := by
    have h := abs_real_inner_le_norm (x q - x p) (ax C a p q)
    rw [norm_ax a0 hC hpq, mul_one] at h
    have := (abs_le.1 h).1
    unfold slab at hu
    linarith
  have uρ : 1 + u ≤ 5 * (1 + ρp + ρq) := by
    have := dist_le a0 hC hpq x
    have := le_abs_self (slab C a p q x)
    rw [← hρp, ← hρq] at *
    linarith
  -- the factors
  have Rp0 : 0 < Rp := by linarith
  have Rq0 : 0 < Rq := by linarith
  have xp1 : Rp ≤ 1 + ξp := by linarith
  have xq1 : Rq ≤ 1 + ξq := by linarith
  have fu := hf u u0
  have f2 := hf (2 * a) (by linarith)
  have fu0 : 0 < frep u :=
    lt_of_lt_of_le (mul_pos (inv_pos.2 Af0) (Real.sqrt_pos.2 (by linarith))) fu.1
  have f20 : 0 < frep (2 * a) :=
    lt_of_lt_of_le (mul_pos (inv_pos.2 Af0) (Real.sqrt_pos.2 (by linarith))) f2.1
  have ff : (frep u / frep (2 * a)) ^ 2 ≤ Af ^ 4 * (1 + u) / (1 + 2 * a) := by
    have e1 : frep u ^ 2 ≤ Af ^ 2 * (1 + u) := by
      have := pow_le_pow_left₀ fu0.le fu.2.1 2
      rwa [mul_pow, Real.sq_sqrt (by linarith)] at this
    have e2 : (1 + 2 * a) ≤ Af ^ 2 * frep (2 * a) ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (inv_pos.2 Af0).le (Real.sqrt_nonneg _)) f2.1 2
      rw [mul_pow, Real.sq_sqrt (by linarith), inv_pow, inv_mul_eq_div,
        div_le_iff₀ (by positivity)] at this
      linarith
    rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
    refine (mul_le_mul e1 e2 (by linarith)
      (mul_nonneg (sq_nonneg _) (by linarith))).trans_eq (by ring)
  have RR : a * H / 4 ≤ Rp * Rq := by
    have b1 : lp / 2 ≤ Rq := by linarith
    have b2 : a * H / 2 ≤ (a - lp) * lp := by
      rcases le_total lp (a - lp) with h | h
      · have e : H = lp := by rw [Hm, min_eq_left h]
        rw [e]
        have := mul_le_mul_of_nonneg_right (show a / 2 ≤ a - lp by linarith) lp0
        linarith
      · have e : H = a - lp := by rw [Hm, min_eq_right h]
        rw [e]
        have := mul_le_mul_of_nonneg_left (show a / 2 ≤ lp by linarith)
          (show 0 ≤ a - lp by linarith)
        linarith
    have := mul_le_mul Rpl b1 (by linarith) Rp0.le
    linarith
  have wF : Real.exp (2 * Fpq a tp tq) ≤ 3 * H / a := by
    refine (exp_Fpq a0 tp0 tq0 qa).trans ?_
    rw [le_div_iff₀ a0, sub_mul, one_mul, div_mul_cancel₀ _ a0.ne']
    linarith
  have key := alg_bound a8 H1 ff (sq_nonneg _) u0 xp1 xq1 Rp0 Rq0 RR
    (Real.exp_pos _).le wF
  have eh : Real.exp (hfun C a p q x) ^ 2
      = (frep u / frep (2 * a)) ^ 2 * ((1 + 2 * a) / (1 + ξp)) ^ 2
        * ((1 + 2 * a) / (1 + ξq)) ^ 2 * Real.exp (2 * Fpq a tp tq) := by
    have p1 : 0 < (1 + ξp) / (1 + 2 * a) := div_pos (by linarith) (by linarith)
    have p2 : 0 < (1 + ξq) / (1 + 2 * a) := div_pos (by linarith) (by linarith)
    rw [hh, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log (div_pos fu0 f20),
      Real.exp_log p1, Real.exp_log p2, two_mul (Fpq a tp tq), Real.exp_add]
    have : (1 + ξp) ≠ 0 := by linarith
    have : (1 + ξq) ≠ 0 := by linarith
    field_simp
  have eh2 : Real.exp (hfun C a p q x) ^ 2 ≤ 1296 * Af ^ 4 * 5 * (1 + ρp + ρq) / H := by
    rw [eh]
    refine key.trans (div_le_div_of_nonneg_right ?_ (by linarith))
    have := mul_le_mul_of_nonneg_left uρ (show 0 ≤ 1296 * Af ^ 4 by positivity)
    linarith
  -- the corrector
  have inD : x ∈ Df C a K p q := by
    have l2 : A * 1 + 1 ≤ Real.log a := by linarith
    refine ⟨?_, sE, sF, sR, sS, fun i ip iq => ?_⟩
    · change rp + rq ≤ a + 10 * K * Real.log a
      rw [tip, tiq] at sT
      linarith
    · have hi : i ∈ others p q := by
        simp [others, ip, iq]
      have ht := sO i hi
      change tau (R0 a) ‖x i - C i‖ ≤ 8 * K * Real.log a at ht
      set r := ‖x i - C i‖ with hr
      have r0 : 0 ≤ r := norm_nonneg _
      obtain ⟨_, t1, _, _⟩ := htau (R0 a) r R05 r0
      have c2 : cR (R0 a) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left (show 1 ≤ a by linarith) cR0.le
        linarith
      have m1 := mul_le_mul_of_nonneg_right c2 (le_max_right (r - R0 a) 0)
      have m2 := le_max_left (r - R0 a) 0
      have big : r ≤ a := by
        have := B.loga
        linarith
      have := low r r0 big
      linarith
  have hK1 := ((hs C hC p q hpq x).1) inD
  -- assembly
  refine ⟨⟨lp0, lpa⟩, H1, ?_⟩
  have U := U_omg (C := C) (a := a) hpq x
  rw [← hrp, ← hRp, ← hRq, ← hrq, Ep, Eq'] at U
  have η := eta_mem C a K p q x
  have ek : Real.exp (Kcor C5 C a p q x) ^ 2 ≤ Real.exp 2 := by
    rw [sq, ← Real.exp_add]
    have := (abs_le.1 hK1).2
    exact Real.exp_le_exp.2 (by linarith)
  have e2 : eta C a K p q x ^ 2 ≤ 1 := pow_le_one₀ η.1 η.2
  have om0 : 0 ≤ omg C p q x := (Real.exp_pos _).le
  have prod : (Real.exp (hfun C a p q x) ^ 2 * Real.exp (Kcor C5 C a p q x) ^ 2)
      * eta C a K p q x ^ 2 ≤ (1296 * Af ^ 4 * 5 * (1 + ρp + ρq) / H * Real.exp 2) * 1 := by
    refine mul_le_mul (mul_le_mul eh2 ek (sq_nonneg _) ?_) e2 (sq_nonneg _) ?_
    · exact div_nonneg (by positivity) (by linarith)
    · exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le
  have total := mul_le_mul U prod
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _).le) (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le))
  refine le_of_eq_of_le ?_ (total.trans (le_of_eq ?_))
  · unfold gmain
    rw [Real.exp_add]
    ring
  · rw [← hlp, ← hH, ← hρp, ← hρq, ← hlq]
    ring

end Slab
end Results.Exchange
