import Results.Exchange.MainResidual.Line
import Results.Exchange.Calculus
import Results.Exchange.Attraction
import Results.Exchange.Residence
import Results.Exchange.Repulsion

/-! The one-variable functions of the main function and the size of the parameters. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

/-! ### Large `a` -/

/-- The inequalities between the parameters that are used; `A` is the constant of `tau_size`. -/
structure Big (a A : ℝ) : Prop where
  lg : 5 ≤ Real.log a
  hA : A ≤ Real.log a
  hL : 48 * Real.log a ≤ Lam a
  hm : 16 * Lam a ≤ mm a
  am : 16 * mm a ≤ a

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

/-- All conditions hold for large `a`. -/
theorem ev_big (A : ℝ) : ∀ᶠ a in atTop, Big a A := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 5 A),
    ev_log (s := 1 / 100) (by norm_num) 48, ev_rpow (s := 3 / 100) (by norm_num) 16,
    ev_rpow (s := 96 / 100) (by norm_num) 16, eventually_gt_atTop (0 : ℝ)]
    with a h1 h2 h3 h4 h0
  refine ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2, ?_, ?_⟩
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

/-- The margin `A₀/50` for large `a`. -/
theorem ev_margin (C K : ℝ) :
    ∀ᶠ a in atTop, C * (K * Real.log a / a ^ 2) ≤ A0 a / 50 := by
  filter_upwards [ev_log (s := 5 / 6) (by norm_num) (50 * (C * K)), eventually_gt_atTop (0 : ℝ)]
    with a h h0
  have e : A0 a = a ^ (5 / 6 : ℝ) / a ^ 2 := by
    unfold A0
    rw [← Real.rpow_natCast a 2, ← Real.rpow_sub h0]; norm_num
  have h2 : 0 < a ^ 2 := by positivity
  rw [e, div_div, mul_div_assoc', div_le_div_iff₀ h2 (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h h2.le
  linear_combination h3

/-- Consequences of `Big` in the form used by linear arithmetic. -/
theorem Big.facts {a A : ℝ} (B : Big a A) :
    0 < a ∧ 15 ≤ R0 a ∧ 16 * R0 a ≤ Lam a ∧ 16 * Lam a ≤ mm a ∧ 16 * mm a ≤ a := by
  have h1 := B.lg
  have h2 := B.hL
  have h3 := B.hm
  have h4 := B.am
  refine ⟨?_, by unfold R0; linarith, by unfold R0; linarith, h3, h4⟩
  linarith

/-- `c_{R₀} ≤ 8 a⁻³`, in the weaker forms used. -/
theorem cR_small {a A : ℝ} (B : Big a A) :
    0 ≤ cR (R0 a) ∧ cR (R0 a) ≤ 8 * Real.log a / a ^ 2 ∧ cR (R0 a) ≤ 8 / a ^ 2 := by
  obtain ⟨ha, hR, _, _, ham⟩ := B.facts
  have hb := cR_bounds (R := R0 a) (by linarith)
  have e : Real.exp (-R0 a) = (a ^ 3)⁻¹ := by
    rw [Real.exp_neg, R0]
    congr 1
    rw [show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num, Real.exp_natCast_mul,
      Real.exp_log ha]
  have h1 : 1 ≤ a := by
    have := B.hm; have := B.hL; have := B.lg; linarith
  have h2 : cR (R0 a) ≤ 8 / a ^ 2 := by
    refine hb.2.trans ?_
    rw [e, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ h1 (by norm_num))
  refine ⟨hb.1.le, h2.trans ?_, h2⟩
  have := B.lg
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### `C²` from two derivatives -/

/-- Two derivatives with a continuous second one give `C²`. -/
theorem contDiffAt_two {f f1 f2 : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h1 : ∀ x ∈ s, HasDerivAt f (f1 x) x) (h2 : ∀ x ∈ s, HasDerivAt f1 (f2 x) x)
    (hc : ContinuousOn f2 s) {x : ℝ} (hx : x ∈ s) : ContDiffAt ℝ 2 f x := by
  have c1 : ContDiffOn ℝ 1 f1 s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun y hy => (h2 y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr fun y hy => (h2 y hy).deriv
  have c2 : ContDiffOn ℝ 2 f s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt, by simp,
      c1.congr fun y hy => (h1 y hy).deriv⟩
  exact c2.contDiffAt (hs.mem_nhds hx)

/-- Gluing two differentiable functions with equal value and slope. -/
theorem hasDerivAt_glue {f g f' g' : ℝ → ℝ} {c x : ℝ} (hf : x ≤ c → HasDerivAt f (f' x) x)
    (hg : c ≤ x → HasDerivAt g (g' x) x) (h0 : x = c → f c = g c) (h1 : x = c → f' c = g' c) :
    HasDerivAt (fun y => if y ≤ c then f y else g y) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with h | h | h
  · rw [ite_eq_left h.le]
    refine (hf h.le).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with y hy using ite_eq_left hy.le
  · subst h
    rw [ite_eq_left le_rfl]
    have e1 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Set.Iic x) x :=
      (hf le_rfl).hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have e2 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Set.Ici x) x := by
      rw [h1 rfl]
      refine (hg le_rfl).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.1 hy) with rfl | hlt
        · rw [ite_eq_left le_rfl]; exact h0 rfl
        · exact ite_eq_right (not_le.2 hlt)
      · rw [ite_eq_left le_rfl]; exact h0 rfl
    have := e1.union e2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [ite_eq_right (not_le.2 h)]
    refine (hg h.le).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with y hy using ite_eq_right (not_le.2 hy)

/-! ### The step `σ` -/

/-- `σ'`. -/
def sig1 (t : ℝ) : ℝ := if t ≤ 0 then 0 else if t ≤ 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0
/-- `σ''`. -/
def sig2 (t : ℝ) : ℝ := if t ≤ 0 then 0 else if t ≤ 1 then 60 * t * (1 - t) * (1 - 2 * t) else 0

/-- `σ` written as two gluings. -/
theorem sig_eq : sig = fun t => if t ≤ 0 then 0 else
    if t ≤ 1 then t ^ 3 * (10 - 15 * t + 6 * t ^ 2) else 1 := by
  funext t
  unfold sig
  split_ifs with h1 h2 h3 h3
  · rfl
  · have : t = 1 := le_antisymm h3 h2
    subst this; norm_num
  · rfl
  · rfl
  · exact absurd (not_le.1 h2) (not_lt.2 (le_of_not_ge h3))

/-- The derivative of `σ`. -/
theorem hasDerivAt_sig (t : ℝ) : HasDerivAt sig (sig1 t) t := by
  rw [sig_eq]
  unfold sig1
  refine hasDerivAt_glue (f' := fun _ => (0 : ℝ))
    (g' := fun t => if t ≤ 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0)
    (fun _ => hasDerivAt_const _ _) (fun _ => ?_) (fun _ => by norm_num) (fun _ => by norm_num)
  refine hasDerivAt_glue (f' := fun t => 30 * t ^ 2 * (1 - t) ^ 2) (g' := fun _ => (0 : ℝ))
    (fun _ => ?_) (fun _ => hasDerivAt_const _ _) (fun _ => by norm_num) (fun _ => by norm_num)
  have h := (hasDerivAt_pow 3 t).mul
    ((((hasDerivAt_id t).const_mul 15).const_sub 10).add ((hasDerivAt_pow 2 t).const_mul 6))
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.add_apply]
  push_cast
  ring

/-- The second derivative of `σ`. -/
theorem hasDerivAt_sig1 (t : ℝ) : HasDerivAt sig1 (sig2 t) t := by
  unfold sig2
  refine hasDerivAt_glue (f := fun _ => (0 : ℝ)) (f' := fun _ => (0 : ℝ))
    (g := fun t => if t ≤ 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0)
    (g' := fun t => if t ≤ 1 then 60 * t * (1 - t) * (1 - 2 * t) else 0)
    (fun _ => hasDerivAt_const _ _) (fun _ => ?_) (fun _ => by norm_num) (fun _ => by norm_num)
  refine hasDerivAt_glue (f' := fun t => 60 * t * (1 - t) * (1 - 2 * t)) (g' := fun _ => (0 : ℝ))
    (fun _ => ?_) (fun _ => hasDerivAt_const _ _) (fun _ => by norm_num) (fun _ => by norm_num)
  have h := ((hasDerivAt_pow 2 t).const_mul 30).mul (((hasDerivAt_id t).const_sub 1).pow 2)
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.pow_apply]
  push_cast
  ring

/-- `σ''` is continuous. -/
theorem continuous_sig2 : Continuous sig2 := by
  unfold sig2
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · exact Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      (fun x hx => by rw [hx]; norm_num)
  · intro x hx
    subst hx
    norm_num

/-- `σ` is `C²`. -/
theorem contDiff_sig : ContDiff ℝ 2 sig := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => contDiffAt_two isOpen_univ (fun t _ => hasDerivAt_sig t)
    (fun t _ => hasDerivAt_sig1 t) continuous_sig2.continuousOn (Set.mem_univ x)

/-- Sizes of `σ` and its derivatives. -/
theorem sig_bounds (t : ℝ) : 0 ≤ sig t ∧ sig t ≤ 1 ∧ |sig1 t| ≤ 2 ∧ |sig2 t| ≤ 15 := by
  have hs : 0 ≤ sig t ∧ sig t ≤ 1 := by
    have mono : Monotone sig := monotone_of_hasDerivAt_nonneg hasDerivAt_sig fun x => by
      show 0 ≤ sig1 x
      unfold sig1
      split_ifs <;> positivity
    have h0 : sig 0 = 0 := by norm_num [sig]
    have h1 : sig 1 = 1 := by norm_num [sig]
    constructor
    · rcases le_total t 0 with h | h
      · simp [sig, h]
      · exact h0 ▸ mono h
    · rcases le_total t 1 with h | h
      · exact h1 ▸ mono h
      · have : ¬ t ≤ 0 := by linarith
        simp [sig, this, h]
  refine ⟨hs.1, hs.2, ?_, ?_⟩
  · unfold sig1
    split_ifs with h1 h2
    · norm_num
    · have h : 0 ≤ t * (1 - t) := mul_nonneg (by linarith) (by linarith)
      have h' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have : (t * (1 - t)) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h h' 2
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · norm_num
  · unfold sig2
    split_ifs with h1 h2
    · norm_num
    · have h : 0 ≤ t * (1 - t) := mul_nonneg (by linarith) (by linarith)
      have h' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have h3 : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have e : 60 * t * (1 - t) * (1 - 2 * t) = 60 * (t * (1 - t)) * (1 - 2 * t) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 60 * (t * (1 - t)))]
      calc 60 * (t * (1 - t)) * |1 - 2 * t| ≤ 60 * (1 / 4) * 1 :=
            mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)
        _ = 15 := by norm_num
    · norm_num

/-- `σ` and its derivatives vanish for `t ≤ 0`, and `σ = 1`, flat, for `t > 1`. -/
theorem sig_low {t : ℝ} (h : t ≤ 0) : sig t = 0 ∧ sig1 t = 0 ∧ sig2 t = 0 := by
  simp [sig, sig1, sig2, h]

end Results.Exchange.MR
