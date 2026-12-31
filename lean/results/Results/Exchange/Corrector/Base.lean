import Results.Exchange.Defs

/-! Elementary derivatives for the corrector: the step `σ` and the function `F`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Cor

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

/-- `σ` and its derivatives vanish for `t ≤ 0`. -/
theorem sig_low {t : ℝ} (h : t ≤ 0) : sig t = 0 ∧ sig1 t = 0 ∧ sig2 t = 0 := by
  simp [sig, sig1, sig2, h]

/-- `σ = 1`, flat, for `t > 1`. -/
theorem sig_high {t : ℝ} (h : 1 < t) : sig t = 1 ∧ sig1 t = 0 ∧ sig2 t = 0 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [sig, sig1, sig2, h0, h.le, not_le.2 h]

/-- `σ > 0` for `t > 0`. -/
theorem sig_pos {t : ℝ} (h : 0 < t) : 0 < sig t := by
  unfold sig
  rw [ite_eq_right (not_le.2 h)]
  split_ifs with h1
  · exact one_pos
  · refine mul_pos (by positivity) ?_
    nlinarith [sq_nonneg (t - 5 / 4)]

/-! ### The function `F` -/

/-- `G(q) = |q|/(2a) + ½ log(1 - |q|/a)`. -/
def Gq (a q : ℝ) : ℝ := |q| / (2 * a) + 1 / 2 * Real.log (1 - |q| / a)
/-- `G'`. -/
def Gq1 (a q : ℝ) : ℝ := -q / (2 * a * (a - |q|))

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

/-- `∂F/∂τ₁`. -/
def k1 (a t x : ℝ) : ℝ := -1 / (2 * a) + Gq1 a (x - t)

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

/-- Size of the derivative of `F`. -/
theorem k1_bound {a t x Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (hq : |x - t| ≤ a - Q) :
    |k1 a t x| ≤ 1 / (2 * Q) := by
  set q := x - t with hqq
  have h1 : Q ≤ a - |q| := by linarith
  have h2 : 0 < a - |q| := hQ.trans_le h1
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

end Results.Exchange.Cor

namespace Results.Exchange.Cor

/-- `G''`. -/
def Gq2 (a q : ℝ) : ℝ := -1 / (2 * (a - |q|) ^ 2)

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

/-- `F` is `C²` in `τ₁`. -/
theorem contDiffAt_Fpq {a t x : ℝ} (ha : 0 < a) (hq : |x - t| < a) :
    ContDiffAt ℝ 2 (fun x => Fpq a x t) x := by
  have hs : IsOpen {x : ℝ | |x - t| < a} :=
    isOpen_lt (continuous_abs.comp (continuous_sub_right t)) continuous_const
  refine contDiffAt_two hs (f1 := k1 a t) (f2 := fun x => Gq2 a (x - t))
    (fun y hy => hasDerivAt_Fpq ha hy) (fun y hy => ?_) ?_ hq
  · have h2 := (hasDerivAt_Gq1 ha hy).comp y ((hasDerivAt_id y).sub_const t)
    exact (h2.const_add (-1 / (2 * a))).congr_deriv (mul_one _)
  · unfold Gq2
    have hc : Continuous fun y : ℝ => 2 * (a - |y - t|) ^ 2 :=
      continuous_const.mul
        ((continuous_const.sub (continuous_abs.comp (continuous_sub_right t))).pow 2)
    refine continuousOn_const.div hc.continuousOn fun y hy => ?_
    have : 0 < a - |y - t| := sub_pos.2 hy
    exact (mul_pos two_pos (pow_pos this 2)).ne'

end Results.Exchange.Cor
