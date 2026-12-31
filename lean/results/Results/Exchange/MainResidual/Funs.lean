import Results.Exchange.MainResidual.Basic

/-! The functions `F`, `τ_R` and `log f` with their derivatives. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

/-! ### The function `F` -/

/-- `G(q) = |q|/(2a) + ½ log(1 - |q|/a)`. -/
def Gq (a q : ℝ) : ℝ := |q| / (2 * a) + 1 / 2 * Real.log (1 - |q| / a)
/-- `G'`. -/
def Gq1 (a q : ℝ) : ℝ := -q / (2 * a * (a - |q|))
/-- `G''`. -/
def Gq2 (a q : ℝ) : ℝ := -1 / (2 * (a - |q|) ^ 2)

/-- The derivative of `G`. -/
theorem hasDerivAt_Gq {a q : ℝ} (ha : 0 < a) (hq : |q| < a) : HasDerivAt (Gq a) (Gq1 a q) q := by
  have e : Gq a = fun x => if x ≤ 0 then -x / (2 * a) + 1 / 2 * Real.log (1 + x / a)
      else x / (2 * a) + 1 / 2 * Real.log (1 - x / a) := by
    funext x
    unfold Gq
    split_ifs with h
    · rw [abs_of_nonpos h, neg_div, neg_div, sub_neg_eq_add]
    · rw [abs_of_pos (not_le.1 h)]
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have d1 : q ≤ 0 → HasDerivAt (fun x => -x / (2 * a) + 1 / 2 * Real.log (1 + x / a))
      (-q / (2 * a * (a + q))) q := by
    intro _
    have hp : 0 < 1 + q / a := by
      have : -1 < q / a := by rw [lt_div_iff₀ ha]; linarith
      linarith
    have := ((hasDerivAt_neg q).div_const (2 * a)).add
      ((((hasDerivAt_id q).div_const a).const_add 1).log hp.ne' |>.const_mul (1 / 2))
    refine this.congr_deriv ?_
    have : a + q ≠ 0 := by linarith
    simp only [id_eq]
    field_simp
    ring
  have d2 : 0 ≤ q → HasDerivAt (fun x => x / (2 * a) + 1 / 2 * Real.log (1 - x / a))
      (-q / (2 * a * (a - q))) q := by
    intro _
    have hp : 0 < 1 - q / a := by
      have : q / a < 1 := by rw [div_lt_one ha]; exact h2
      linarith
    have := ((hasDerivAt_id q).div_const (2 * a)).add
      ((((hasDerivAt_id q).div_const a).const_sub 1).log hp.ne' |>.const_mul (1 / 2))
    refine this.congr_deriv ?_
    have : a - q ≠ 0 := by linarith
    simp only [id_eq]
    field_simp
    ring
  have := hasDerivAt_glue (c := 0) (x := q) (f' := fun x => -x / (2 * a * (a + x)))
    (g' := fun x => -x / (2 * a * (a - x))) d1 d2 (fun h => by subst h; simp)
    (fun h => by subst h; simp)
  rw [e]
  refine this.congr_deriv ?_
  unfold Gq1
  split_ifs with h
  · rw [abs_of_nonpos h, sub_neg_eq_add]
  · rw [abs_of_pos (not_le.1 h)]

/-- The derivative of `G'`. -/
theorem hasDerivAt_Gq1 {a q : ℝ} (ha : 0 < a) (hq : |q| < a) : HasDerivAt (Gq1 a) (Gq2 a q) q := by
  have e : Gq1 a = fun x => if x ≤ 0 then -x / (2 * a * (a + x)) else -x / (2 * a * (a - x)) := by
    funext x
    unfold Gq1
    split_ifs with h
    · rw [abs_of_nonpos h, sub_neg_eq_add]
    · rw [abs_of_pos (not_le.1 h)]
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have d1 : q ≤ 0 → HasDerivAt (fun x => -x / (2 * a * (a + x)))
      (-1 / (2 * (a + q) ^ 2)) q := by
    intro _
    have h3 : a + q ≠ 0 := by linarith
    have := (hasDerivAt_neg q).div (((hasDerivAt_id q).const_add a).const_mul (2 * a))
      (by simpa using mul_ne_zero (by positivity : 2 * a ≠ 0) h3)
    refine this.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have d2 : 0 ≤ q → HasDerivAt (fun x => -x / (2 * a * (a - x)))
      (-1 / (2 * (a - q) ^ 2)) q := by
    intro _
    have h3 : a - q ≠ 0 := by linarith
    have := (hasDerivAt_neg q).div (((hasDerivAt_id q).const_sub a).const_mul (2 * a))
      (by simpa using mul_ne_zero (by positivity : 2 * a ≠ 0) h3)
    refine this.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have := hasDerivAt_glue (c := 0) (x := q) (f' := fun x => -1 / (2 * (a + x) ^ 2))
    (g' := fun x => -1 / (2 * (a - x) ^ 2)) d1 d2 (fun h => by subst h; simp)
    (fun h => by subst h; simp)
  rw [e]
  refine this.congr_deriv ?_
  unfold Gq2
  split_ifs with h
  · rw [abs_of_nonpos h, sub_neg_eq_add]
  · rw [abs_of_pos (not_le.1 h)]

/-- `∂F/∂τ₁`. -/
def k1 (a t x : ℝ) : ℝ := -1 / (2 * a) + Gq1 a (x - t)
/-- `∂²F/∂τ₁²`. -/
def k2 (a t x : ℝ) : ℝ := Gq2 a (x - t)

/-- `F` in terms of `G`. -/
theorem Fpq_eq (a t x : ℝ) : Fpq a x t = -(x + t) / (2 * a) + Gq a (x - t) := by
  unfold Fpq Gq; ring

/-- `F` is symmetric. -/
theorem Fpq_comm (a s t : ℝ) : Fpq a s t = Fpq a t s := by
  unfold Fpq; rw [abs_sub_comm, add_comm s t]

/-- The derivative of `F` in `τ₁`. -/
theorem hasDerivAt_Fpq {a t x : ℝ} (ha : 0 < a) (hq : |x - t| < a) :
    HasDerivAt (fun x => Fpq a x t) (k1 a t x) x := by
  simp only [Fpq_eq]
  have h1 := (((hasDerivAt_id x).add_const t).neg).div_const (2 * a)
  have h2 := (hasDerivAt_Gq ha hq).comp x ((hasDerivAt_id x).sub_const t)
  exact (h1.add h2).congr_deriv (by rw [mul_one]; rfl)

/-- The second derivative of `F` in `τ₁`. -/
theorem hasDerivAt_k1 {a t x : ℝ} (ha : 0 < a) (hq : |x - t| < a) :
    HasDerivAt (k1 a t) (k2 a t x) x := by
  have h2 := (hasDerivAt_Gq1 ha hq).comp x ((hasDerivAt_id x).sub_const t)
  exact (h2.const_add (-1 / (2 * a))).congr_deriv (mul_one _)

/-- `F` is `C²` in `τ₁`. -/
theorem contDiffAt_Fpq {a t x : ℝ} (ha : 0 < a) (hq : |x - t| < a) :
    ContDiffAt ℝ 2 (fun x => Fpq a x t) x := by
  have hs : IsOpen {x : ℝ | |x - t| < a} :=
    isOpen_lt (continuous_abs.comp (continuous_sub_right t)) continuous_const
  refine contDiffAt_two hs (f1 := k1 a t) (f2 := k2 a t) (fun y hy => hasDerivAt_Fpq ha hy)
    (fun y hy => hasDerivAt_k1 ha hy) ?_ hq
  unfold k2 Gq2
  have hc : Continuous fun y : ℝ => 2 * (a - |y - t|) ^ 2 :=
    continuous_const.mul
      ((continuous_const.sub (continuous_abs.comp (continuous_sub_right t))).pow 2)
  refine continuousOn_const.div hc.continuousOn fun y hy => ?_
  have : 0 < a - |y - t| := sub_pos.2 hy
  have h : (0 : ℝ) < 2 * (a - |y - t|) ^ 2 := mul_pos two_pos (pow_pos this 2)
  exact h.ne'

/-- Sizes of the two derivatives of `F`. -/
theorem k_bounds {a t x Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (hq : |x - t| ≤ a - Q) :
    |k1 a t x| ≤ 1 / (2 * Q) ∧ |k2 a t x| ≤ 1 / (2 * Q ^ 2) ∧
      |k2 a t x + k1 a t x ^ 2| ≤ 1 / Q ^ 2 := by
  set q := x - t with hqq
  have h1 : Q ≤ a - |q| := by linarith
  have h2 : 0 < a - |q| := hQ.trans_le h1
  have b1 : |k1 a t x| ≤ 1 / (2 * Q) := by
    have e : k1 a t x = -(a - |q| + q) / (2 * a * (a - |q|)) := by
      unfold k1 Gq1; rw [← hqq]; field_simp; ring
    have h3 : |a - |q| + q| ≤ a := by
      have := le_abs_self q
      have := neg_abs_le q
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : 0 < 2 * a * (a - |q|) := by positivity
    rw [e, neg_div, abs_neg, abs_div, abs_of_pos h4]
    calc |a - |q| + q| / (2 * a * (a - |q|)) ≤ a / (2 * a * (a - |q|)) :=
          div_le_div_of_nonneg_right h3 h4.le
      _ = 1 / (2 * (a - |q|)) := by field_simp
      _ ≤ 1 / (2 * Q) := by
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have b2 : |k2 a t x| ≤ 1 / (2 * Q ^ 2) := by
    unfold k2 Gq2
    rw [← hqq, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le h1 2) (by norm_num))
  refine ⟨b1, b2, (abs_add_le _ _).trans ?_⟩
  have b3 : |k1 a t x ^ 2| ≤ (1 / (2 * Q)) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have e : 1 / (2 * Q ^ 2) + (1 / (2 * Q)) ^ 2 = 3 / 4 * (1 / Q ^ 2) := by field_simp; ring
  have : 0 ≤ 1 / Q ^ 2 := by positivity
  linarith

/-- The two slopes of `F` add up to `-1/a`. -/
theorem k1_add (a s t : ℝ) : k1 a t s + k1 a s t = -1 / a := by
  unfold k1 Gq1
  rw [abs_sub_comm t s]; ring

/-- The slope of `F` for the larger `τ`. -/
theorem k1_of_le {a t x : ℝ} (ha : 0 < a) (h : t ≤ x) (hq : x - t < a) :
    k1 a t x = -1 / (2 * (a - (x - t))) := by
  unfold k1 Gq1
  rw [abs_of_nonneg (sub_nonneg.2 h)]
  have : a - (x - t) ≠ 0 := by linarith
  field_simp
  ring

/-! ### The residence function -/

/-- `τ_R` is `C²` away from `0`. -/
theorem contDiffAt_tau {R r : ℝ} (hR : 5 ≤ R) (hr : 0 < r) : ContDiffAt ℝ 2 (tau R) r := by
  refine contDiffAt_two (s := Set.Ioi (0 : ℝ)) isOpen_Ioi (f1 := tau1 R)
    (f2 := fun r => 2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R))
    (fun y hy => (tau_deriv hR hy).1) (fun y hy => (tau_deriv hR hy).2) ?_ hr
  have h1 : ContinuousOn (tau1 R) (Set.Ioi 0) := fun y hy =>
    (tau_deriv hR hy).2.continuousAt.continuousWithinAt
  have h2 : Continuous (wR R) := by unfold wR; fun_prop
  refine ((h1.const_mul 2).sub
    ((h1.const_mul 2).div continuousOn_id fun y hy => ne_of_gt hy)).sub ?_
  exact ((h2.sub continuous_const).const_smul (2 : ℝ)).continuousOn

/-- `τ_R` increases. -/
theorem tau_mono {R r s : ℝ} (hR : 5 ≤ R) (hr : 0 < r) (h : r ≤ s) : tau R r ≤ tau R s := by
  have : MonotoneOn (tau R) (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := tau1 R) (convex_Ioi 0)
      (fun y hy => (tau_deriv hR hy).1.continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ioi] at hy
      exact (tau_deriv hR hy).1.hasDerivWithinAt
    · rw [interior_Ioi] at hy
      exact (tau1_bounds hR hy).1
  exact this hr (hr.trans_le h) h

/-- `0 ≤ w_R ≤ 1`, and `w_R = 1` beyond `R`. -/
theorem wR_bounds (R r : ℝ) : 0 ≤ wR R r ∧ wR R r ≤ 1 ∧ (R ≤ r → wR R r = 1) :=
  ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _,
    fun h => min_eq_left (Real.one_le_exp (by linarith))⟩

/-! ### The function `log f` -/

/-- `(log f)'`. -/
def L1 (x : ℝ) : ℝ := frep1 x / frep x
/-- `(log f)''`. -/
def L2 (x : ℝ) : ℝ := deriv frep1 x / frep x - L1 x ^ 2

/-- `f' = f1`. -/
theorem hasDerivAt_frep (x : ℝ) : HasDerivAt frep (frep1 x) x := by
  rw [← (frep_ode x).1]
  exact (contDiff_frep.differentiable (by simp) x).hasDerivAt

/-- `f1` is differentiable. -/
theorem hasDerivAt_frep1 (x : ℝ) : HasDerivAt frep1 (deriv frep1 x) x := by
  have e : frep1 = deriv frep := funext fun x => (frep_ode x).1.symm
  have h : ContDiff ℝ ∞ (deriv frep) := (contDiff_infty_iff_deriv.1 contDiff_frep).2
  rw [← e] at h
  exact (h.differentiable (by simp) x).hasDerivAt

/-- `f ≥ 1` on the half line. -/
theorem one_le_frep {x : ℝ} (hx : 0 ≤ x) : 1 ≤ frep x := by
  unfold frep
  have : 0 ≤ ∫ t in (0 : ℝ)..x, frep1 t :=
    intervalIntegral.integral_nonneg hx fun t ht => (frep_bounds ht.1).1.le
  linarith

/-- The derivatives of `log f` near a point of the half line. -/
theorem hasDerivAt_logf {x : ℝ} (hx : 0 ≤ x) :
    (∀ᶠ t in 𝓝 x, HasDerivAt (fun t => Real.log (frep t)) (L1 t) t) ∧ HasDerivAt L1 (L2 x) x := by
  have h0 : frep x ≠ 0 := by have := one_le_frep hx; positivity
  refine ⟨?_, ?_⟩
  · filter_upwards [(hasDerivAt_frep x).continuousAt.eventually_ne h0] with t ht
    exact (hasDerivAt_frep t).log ht
  · refine ((hasDerivAt_frep1 x).div (hasDerivAt_frep x) h0).congr_deriv ?_
    unfold L2 L1
    field_simp

/-- Sizes of `(log f)'` and `(log f)''`. -/
theorem L_bounds {x B : ℝ} (hB : 1 ≤ B) (hx : B ≤ x) :
    0 ≤ L1 x ∧ L1 x ≤ 1 / B ∧ |L2 x| ≤ 2 / B ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hf : 0 < frep x := by have := one_le_frep hx0.le; linarith
  obtain ⟨p, q, r⟩ := frep_bounds hx0.le
  have l0 : 0 ≤ L1 x := (div_pos p hf).le
  have l1 : L1 x ≤ 1 / B := by
    refine q.trans ?_
    rw [div_le_div_iff₀ (by linarith) hB0]
    linarith
  refine ⟨l0, l1, ?_⟩
  have h2 : |deriv frep1 x / frep x| ≤ L1 x / x := by
    rw [abs_div, abs_of_pos hf, L1, le_div_iff₀ hx0, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hf.le
    rw [abs_mul, abs_of_pos hx0, mul_comm] at r
    exact r
  have h3 : L1 x / x ≤ 1 / B ^ 2 := by
    rw [show (1 : ℝ) / B ^ 2 = 1 / B / B by ring]
    exact div_le_div₀ (by positivity) l1 hB0 hx
  have h4 : |L1 x ^ 2| ≤ 1 / B ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), show (1 : ℝ) / B ^ 2 = (1 / B) ^ 2 by ring]
    exact pow_le_pow_left₀ l0 l1 2
  unfold L2
  refine (abs_sub _ _).trans ?_
  rw [show (2 : ℝ) / B ^ 2 = 1 / B ^ 2 + 1 / B ^ 2 by ring]
  exact add_le_add (h2.trans h3) h4

end Results.Exchange.MR
