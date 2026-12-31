import Results.Exchange.Upper.Log

/-! What holds for large `a`, and the region in which the cut-off does not vanish. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

/-- The inequalities between the parameters; `A` bounds the residence function, `K` is the
constant of the cut-off and `C5` the one of the corrector. -/
structure Big (A K C5 a : ℝ) : Prop where
  pos : 0 < a
  lg : 300 ≤ Real.log a
  hA : A ≤ Real.log a
  hL : 48 * Real.log a ≤ Lam a
  hm : 16 * Lam a ≤ mm a
  am : 16 * mm a ≤ a
  hK : 100 * K * Real.log a ≤ mm a
  h5 : 16 * C5 ^ 2 ≤ Lam a

/-- A large power beats a constant. -/
theorem ev_rpow {s : ℝ} (hs : 0 < s) (C : ℝ) : ∀ᶠ a : ℝ in atTop, C ≤ a ^ s :=
  (tendsto_rpow_atTop hs).eventually_ge_atTop C

/-- A power beats the logarithm. -/
theorem ev_log {s : ℝ} (hs : 0 < s) (C : ℝ) : ∀ᶠ a : ℝ in atTop, C * Real.log a ≤ a ^ s := by
  have h := (isLittleO_log_rpow_atTop hs).bound (c := (|C| + 1)⁻¹) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with a ha h1
  have hl : 0 ≤ Real.log a := Real.log_nonneg h1
  have hp : 0 ≤ a ^ s := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at ha
  have hC : 0 < |C| + 1 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hC] at ha
  nlinarith [le_abs_self C]

/-- All size conditions hold for large separation. -/
theorem ev_big (A K C5 : ℝ) : ∀ᶠ a in atTop, Big A K C5 a := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 300 A),
    ev_log (s := 1 / 100) (by norm_num) 48, ev_rpow (s := 3 / 100) (by norm_num) 16,
    ev_rpow (s := 96 / 100) (by norm_num) 16, eventually_gt_atTop (0 : ℝ),
    ev_log (s := 1 / 25) (by norm_num) (100 * K),
    ev_rpow (s := 1 / 100) (by norm_num) (16 * C5 ^ 2)] with a h1 h2 h3 h4 h0 h6 h7
  refine ⟨h0, le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2, ?_, ?_, h6, h7⟩
  · have : mm a = a ^ (3 / 100 : ℝ) * Lam a := by
      unfold mm Lam
      rw [← Real.rpow_add h0]; norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg h0.le _)
  · have : a = a ^ (96 / 100 : ℝ) * mm a := by
      unfold mm
      rw [← Real.rpow_add h0]; norm_num
    conv_rhs => rw [this]
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h0.le _)

/-- The elementary consequences of `Big`. -/
structure Num (a : ℝ) : Prop where
  pos : 0 < a
  lg : 300 ≤ Real.log a
  R0ge : 900 ≤ R0 a
  Rsge : 5 ≤ Rs a
  Lge : 14400 ≤ Lam a
  Lm : 16 * Lam a ≤ mm a
  ma : 16 * mm a ≤ a

/-- The numerical facts. -/
theorem Big.num {A K C5 a : ℝ} (B : Big A K C5 a) : Num a := by
  have h := B.lg
  refine ⟨B.pos, h, ?_, ?_, ?_, B.hm, B.am⟩
  · unfold R0; linarith
  · unfold Rs; linarith
  · have := B.hL; linarith

/-- The separation is at least one. -/
theorem Big.one_le {A K C5 a : ℝ} (B : Big A K C5 a) : 1 ≤ a := by
  have N := B.num
  have := N.Lge; have := N.Lm; have := N.ma; linarith

/-- Bound on the radius constant. -/
theorem Big.cR_le {A K C5 a : ℝ} (B : Big A K C5 a) : 0 ≤ cR (R0 a) ∧ cR (R0 a) ≤ 8 / a ^ 3 := by
  have N := B.num
  have hb := cR_bounds (R := R0 a) (by linarith [N.R0ge])
  have e : Real.exp (-R0 a) = (a ^ 3)⁻¹ := by
    rw [Real.exp_neg, R0]
    congr 1
    rw [show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num, Real.exp_natCast_mul,
      Real.exp_log B.pos]
  exact ⟨hb.1.le, hb.2.trans (le_of_eq (by rw [e, div_eq_mul_inv]))⟩

/-- The corrector has slopes at most one. -/
theorem Big.sm {A K C5 a : ℝ} (B : Big A K C5 a) (h5 : 0 ≤ C5) : Sm C5 a := by
  have N := B.num
  have ha := B.one_le
  have hL : 0 < Lam a := by linarith [N.Lge]
  have hm : 1 ≤ mm a := by linarith [N.Lge, N.Lm]
  have hm0 : 0 < mm a := by linarith
  have hLm : Lam a ≤ mm a := by linarith [N.Lm]
  set w := Lam a ^ (-(1 / 2) : ℝ) with hw
  have w0 : 0 ≤ w := Real.rpow_nonneg hL.le _
  have inv_w : (Lam a)⁻¹ ≤ w := by
    rw [hw, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [N.Lge]) (by norm_num)
  have im : 1 / mm a ≤ w := by
    rw [one_div]
    exact (inv_anti₀ hL hLm).trans inv_w
  have im0 : 0 ≤ 1 / mm a := by positivity
  have i32 : Lam a ^ (-(3 / 2) : ℝ) ≤ w :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [N.Lge]) (by norm_num)
  have key : 4 * C5 * w ≤ 1 := by
    have h1 : 4 * C5 ≤ √(Lam a) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * C5)]
      exact Real.sqrt_le_sqrt (by nlinarith [B.h5])
    have h2 : w = (√(Lam a))⁻¹ := by
      rw [hw, Real.rpow_neg hL.le, Real.sqrt_eq_rpow]
    rw [h2, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hL)]
    exact h1
  refine ⟨fun t ht => ?_, fun s => ?_, ?_⟩
  · have hr : 0 ≤ t + R0 a := by linarith [N.R0ge]
    have hD : mm a ≤ Dm a (t + R0 a) := by
      unfold Dm
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (a - (t + R0 a))]
    have hD0 : 0 < Dm a (t + R0 a) := lt_of_lt_of_le hm0 hD
    have t1 : Lam a / ((Lam a + (t + R0 a)) * Dm a (t + R0 a)) ≤ 1 / mm a := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) hD0) hm0, one_mul]
      exact mul_le_mul (by linarith) hD hm0.le (by linarith)
    have t10 : 0 ≤ Lam a / ((Lam a + (t + R0 a)) * Dm a (t + R0 a)) :=
      div_nonneg hL.le (mul_nonneg (by linarith) hD0.le)
    have t2 : Lam a / Dm a (t + R0 a) ^ 2 ≤ 1 / mm a := by
      rw [div_le_div_iff₀ (pow_pos hD0 2) hm0, one_mul, sq]
      exact mul_le_mul (hLm.trans hD) hD hm0.le hD0.le
    have t20 : 0 ≤ Lam a / Dm a (t + R0 a) ^ 2 := div_nonneg hL.le (sq_nonneg _)
    have q0 : 0 ≤ ((t + R0 a) / (8 * Lam a)) ^ 4 := by positivity
    have t3 : 1 / mm a / (1 + ((t + R0 a) / (8 * Lam a)) ^ 4) ≤ 1 / mm a :=
      div_le_self im0 (by linarith)
    have t30 : 0 ≤ 1 / mm a / (1 + ((t + R0 a) / (8 * Lam a)) ^ 4) :=
      div_nonneg im0 (by linarith)
    have t4 : (1 + (t + R0 a)) ^ (-(5 / 4) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have t40 : 0 ≤ (1 + (t + R0 a)) ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
    have t5 := mul_le_of_le_one_right w0 t4
    have t50 := mul_nonneg w0 t40
    unfold kc1
    rw [← hw, abs_of_nonneg (mul_nonneg h5 (by linarith))]
    refine le_trans (mul_le_mul_of_nonneg_left (c := 4 * w) ?_ h5) (le_trans (le_of_eq ?_) key)
    · linarith
    · ring
  · have hs : 0 ≤ spl s := by
      unfold spl
      have : |s| ≤ √(1 + s ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      have := neg_abs_le s
      linarith
    have f1 : √10 / (√(10 + √(1 + s ^ 2)) * √(10 + spl s)) ≤ 1 := by
      have a1 : √10 ≤ √(10 + √(1 + s ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (1 + s ^ 2)])
      have a2 : 1 ≤ √(10 + spl s) := Real.le_sqrt_of_sq_le (by linarith)
      have a3 : 0 < √(10 + √(1 + s ^ 2)) := Real.sqrt_pos.2 (by positivity)
      rw [div_le_one (mul_pos a3 (by linarith))]
      exact a1.trans (le_mul_of_one_le_right a3.le a2)
    have f10 : 0 ≤ √10 / (√(10 + √(1 + s ^ 2)) * √(10 + spl s)) := by positivity
    have f2 : (mm a + spl s) ^ (-(5 / 4) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have f20 : 0 ≤ (mm a + spl s) ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
    have i320 : 0 ≤ Lam a ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hL.le _
    have p1 := mul_le_of_le_one_right (add_nonneg i320 im0) f1
    have p2 := mul_le_of_le_one_right w0 f2
    have p10 := mul_nonneg (add_nonneg i320 im0) f10
    have p20 := mul_nonneg w0 f20
    unfold ks1
    rw [← hw, abs_of_nonneg (mul_nonneg h5 (by linarith))]
    refine le_trans (mul_le_mul_of_nonneg_left (c := 3 * w) (by linarith) h5) ?_
    nlinarith [mul_nonneg h5 w0]
  · have h0 : 0 ≤ A0 a := Real.rpow_nonneg (by linarith) _
    rw [abs_of_nonneg h0]
    exact Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)

/-! ### The residence time -/

/-- The statement of `tau_size` for one constant. -/
def TauOK (A : ℝ) : Prop := ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧
    -cR R * max (r - R) 0 - A ≤ tau R r - max (r - R) 0 ∧
    tau R r - max (r - R) 0 ≤ A + Real.log (max 1 (r / R)) ∧
    (r ≤ R → tau R r ≤ 40 * Real.exp (r - R))

/-- A small radial coordinate forces a small radius. -/
theorem r_le_of_tau {A K C5 a r : ℝ} (B : Big A K C5 a) (hT : TauOK A) (hr0 : 0 ≤ r)
    (hr : r ≤ a) : r ≤ tau (R0 a) r + R0 a + A + 1 := by
  have N := B.num
  have h := (hT (R0 a) r (by linarith [N.R0ge]) hr0).2.1
  have c := B.cR_le
  have m0 : 0 ≤ max (r - R0 a) 0 := le_max_right _ _
  have m1 : max (r - R0 a) 0 ≤ a := max_le (by linarith [N.R0ge]) B.pos.le
  have ha : 256 ≤ a := by linarith [N.Lge, N.Lm, N.ma]
  have h1 : cR (R0 a) * max (r - R0 a) 0 ≤ 1 := by
    refine (mul_le_mul c.2 m1 m0 (div_nonneg (by norm_num) (pow_nonneg B.pos.le 3))).trans ?_
    rw [div_mul_eq_mul_div, div_le_one (pow_pos B.pos 3)]
    nlinarith [mul_le_mul ha ha (by norm_num) B.pos.le]
  have := le_max_left (r - R0 a) 0
  linarith

/-- Upper bound on the radial coordinate. -/
theorem tau_le_r {A K C5 a r : ℝ} (B : Big A K C5 a) (hT : TauOK A) (hr0 : 0 ≤ r)
    (hr : r ≤ a) : tau (R0 a) r ≤ max (r - R0 a) 0 + A + Real.log a := by
  have N := B.num
  have h := (hT (R0 a) r (by linarith [N.R0ge]) hr0).2.2.1
  have hl : Real.log (max 1 (r / R0 a)) ≤ Real.log a := by
    refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le B.one_le ?_)
    exact (div_le_self hr0 (by linarith [N.R0ge])).trans hr
  linarith

/-! ### The region -/

/-- The set in which the cut-off may be different from zero. -/
def Zs (C : Fin n → E3) (a K : ℝ) (p q : Fin n) : Set (Pos n) :=
  {x | mm a / 2 ≤ ‖x p - C q‖ ∧ mm a / 2 ≤ ‖x q - C p‖ ∧ exc (C p) (C q) a (x p) ≤ Lam a ∧
    exc (C q) (C p) a (x q) ≤ Lam a ∧ ti C a p x + ti C a q x ≤ a + 8 * K * Real.log a ∧
    ∀ i, i ≠ p → i ≠ q → ti C a i x ≤ 8 * K * Real.log a}

/-- The travel coordinate is continuous. -/
theorem cont_ti {a : ℝ} (hR : 5 ≤ R0 a) (C : Fin n → E3) (i : Fin n) : Continuous (ti C a i) :=
  continuous_iff_continuousAt.2 fun x => (lip_ti hR C i x).continuousAt

/-- The working region is closed. -/
theorem isClosed_Zs {a : ℝ} (hR : 5 ≤ R0 a) (C : Fin n → E3) (K : ℝ) (p q : Fin n) :
    IsClosed (Zs C a K p q) := by
  have ht := cont_ti hR C
  have h1 : Continuous fun x : Pos n => ‖x p - C q‖ := by fun_prop
  have h2 : Continuous fun x : Pos n => ‖x q - C p‖ := by fun_prop
  have h3 : Continuous fun x : Pos n => exc (C p) (C q) a (x p) := by unfold exc; fun_prop
  have h4 : Continuous fun x : Pos n => exc (C q) (C p) a (x q) := by unfold exc; fun_prop
  unfold Zs
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const h1).inter ((isClosed_le continuous_const h2).inter
    ((isClosed_le h3 continuous_const).inter ((isClosed_le h4 continuous_const).inter
    ((isClosed_le ((ht p).add (ht q)) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (ht i) continuous_const)))))

/-- What is known at a point of the region. -/
structure InZ (C : Fin n → E3) (a K : ℝ) (p q : Fin n) (x : Pos n) : Prop where
  rp : ‖x p - C p‖ ≤ a - mm a / 4
  rq : ‖x q - C q‖ ≤ a - mm a / 4
  rk : ∀ i, i ≠ p → i ≠ q → ‖x i - C i‖ ≤ 10 * K * Real.log a
  sum : ‖x p - C p‖ + ‖x q - C q‖ ≤ a + 10 * K * Real.log a
  dt : |ti C a p x - ti C a q x| < a - 1
  df : x ∈ Df C a K p q
  ra : ∀ i, ‖x i - C i‖ ≤ a

/-- Facts that hold on the working region. -/
theorem inZ {A K C5 a : ℝ} (B : Big A K C5 a) (hT : TauOK A) (hK : 5 ≤ K)
    {C : Fin n → E3} {p q : Fin n} {x : Pos n} (hx : x ∈ Zs C a K p q) : InZ C a K p q x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  have N := B.num
  have hL := N.lg
  have hL0 : 0 ≤ Real.log a := by linarith
  have hKL : 5 * Real.log a ≤ K * Real.log a := mul_le_mul_of_nonneg_right hK hL0
  have hKm : 100 * (K * Real.log a) ≤ mm a := by rw [← mul_assoc]; exact B.hK
  have hAL := B.hA
  have hR0 : R0 a = 3 * Real.log a := rfl
  have h48 := B.hL
  have hLm := N.Lm
  have hma := N.ma
  have rp : ‖x p - C p‖ ≤ a - mm a / 4 := by unfold exc at h3; linarith
  have rq : ‖x q - C q‖ ≤ a - mm a / 4 := by unfold exc at h4; linarith
  have hm0 : 0 ≤ mm a := by linarith [N.Lge]
  have tau0 : ∀ i, 0 ≤ ti C a i x := fun i =>
    (hT (R0 a) ‖x i - C i‖ (by linarith [N.R0ge]) (norm_nonneg _)).1
  have rk : ∀ i, i ≠ p → i ≠ q → ‖x i - C i‖ ≤ 10 * K * Real.log a := by
    intro i hip hiq
    have t := h6 i hip hiq
    have c := B.cR_le
    have h := (hT (R0 a) ‖x i - C i‖ (by linarith [N.R0ge]) (norm_nonneg _)).2.1
    have ha : 256 ≤ a := by linarith [N.Lge, N.Lm, N.ma]
    have c2 : cR (R0 a) ≤ 1 / 2 := by
      refine c.2.trans ?_
      rw [div_le_iff₀ (pow_pos B.pos 3)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 256) ha 3]
    have m0 : 0 ≤ max (‖x i - C i‖ - R0 a) 0 := le_max_right _ _
    have m1 := le_max_left (‖x i - C i‖ - R0 a) 0
    have := mul_le_mul_of_nonneg_right c2 m0
    unfold ti at t
    have big : ‖x i - C i‖ ≤ a := by linarith
    have := r_le_of_tau B hT (norm_nonneg _) big
    linarith
  have ra : ∀ i, ‖x i - C i‖ ≤ a := by
    intro i
    by_cases hip : i = p
    · subst hip; linarith
    by_cases hiq : i = q
    · subst hiq; linarith
    have := rk i hip hiq
    linarith
  have sum : ‖x p - C p‖ + ‖x q - C q‖ ≤ a + 10 * K * Real.log a := by
    have a1 := r_le_of_tau B hT (norm_nonneg _) (ra p)
    have a2 := r_le_of_tau B hT (norm_nonneg _) (ra q)
    unfold ti at h5
    linarith
  have dt : |ti C a p x - ti C a q x| < a - 1 := by
    have key : ∀ i, ‖x i - C i‖ ≤ a - mm a / 4 → ti C a i x ≤ a - mm a / 8 := by
      intro i hi
      have t := tau_le_r B hT (norm_nonneg _) (ra i)
      have : max (‖x i - C i‖ - R0 a) 0 ≤ a - mm a / 4 :=
        max_le (by linarith [N.R0ge]) (by linarith)
      unfold ti
      linarith
    have a1 := key p rp
    have a2 := key q rq
    have a3 := tau0 p
    have a4 := tau0 q
    have : 8 < mm a := by linarith [N.Lge]
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨rp, rq, rk, sum, dt, ⟨sum, h3, h4, h1, h2, rk⟩, ra⟩

end Results.Exchange.Up
