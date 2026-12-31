import Results.Exchange.Defs
import Results.Exchange.Imports

/-! Package B9, helpers: the integrals `∫₀^π e^(-ξ sin²(t/2)) g(t) dt` and their identities. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Real intervalIntegral
open scoped ContDiff

namespace Results.Exchange.Repulsion

/-- The moment of `g` against the weight `e^(-ξ sin²(t/2))`. -/
def mom (g : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ t in (0 : ℝ)..π, exp (-ξ * sin (t / 2) ^ 2) * g t

/-- `sin²(t/2)`. -/
def sq (t : ℝ) : ℝ := sin (t / 2) ^ 2
/-- `cos²(t/2)`. -/
def cq (t : ℝ) : ℝ := cos (t / 2) ^ 2

/-- `sq` is continuous. -/
@[fun_prop] theorem continuous_sq : Continuous sq := by unfold sq; fun_prop
/-- `cq` is continuous. -/
@[fun_prop] theorem continuous_cq : Continuous cq := by unfold cq; fun_prop

/-- Differentiation under the integral sign. -/
theorem hasDerivAt_mom {g : ℝ → ℝ} (hg : Continuous g) (ξ : ℝ) :
    HasDerivAt (mom g) (-(mom (fun t => sq t * g t) ξ)) ξ := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := π) (x₀ := ξ) (s := Metric.ball ξ 1)
    (F := fun x t => exp (-x * sin (t / 2) ^ 2) * g t)
    (F' := fun x t => -(exp (-x * sin (t / 2) ^ 2) * (sq t * g t)))
    (bound := fun t => exp (|ξ| + 1) * |g t|)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun x => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t _ x hx => by
      have hs0 : 0 ≤ sin (t / 2) ^ 2 := sq_nonneg _
      have hs1 : sin (t / 2) ^ 2 ≤ 1 := sin_sq_le_one _
      have hx' : |x| ≤ |ξ| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have := abs_sub_abs_le_abs_sub x ξ
        linarith
      have hexp : -x * sin (t / 2) ^ 2 ≤ |ξ| + 1 := by
        have h1 : -x * sin (t / 2) ^ 2 ≤ |x| * sin (t / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (neg_le_abs x) hs0
        have h2 : |x| * sin (t / 2) ^ 2 ≤ |x| := mul_le_of_le_one_right (abs_nonneg _) hs1
        linarith
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_exp, abs_mul]
      refine mul_le_mul (exp_le_exp.2 hexp) ?_ (by positivity) (exp_pos _).le
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [show sq t = sin (t / 2) ^ 2 from rfl, abs_of_nonneg hs0]
      exact hs1)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Eventually.of_forall fun t _ x _ => by
      have h1 : HasDerivAt (fun x : ℝ => -x * sin (t / 2) ^ 2) (-1 * sin (t / 2) ^ 2) x :=
        (hasDerivAt_neg x).mul_const _
      refine (h1.exp.mul_const (g t)).congr_deriv ?_
      unfold sq
      ring)).2
  rw [intervalIntegral.integral_neg] at h
  exact h

/-- Every moment of a continuous function is smooth. -/
theorem contDiff_mom {g : ℝ → ℝ} (hg : Continuous g) : ContDiff ℝ ∞ (mom g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun ξ =>
      (hasDerivAt_mom hg ξ).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun ξ => (hasDerivAt_mom hg ξ).differentiableAt, by simp, ?_⟩
    have h : deriv (mom g) = fun ξ => -(mom (fun t => sq t * g t) ξ) :=
      funext fun ξ => (hasDerivAt_mom hg ξ).deriv
    rw [h]
    exact (ih (g := fun t => sq t * g t) (by fun_prop)).neg

/-- The moment `A = ∫ e^(-ξ s) c`. -/
def mA (ξ : ℝ) : ℝ := mom cq ξ
/-- The moment `B = ∫ e^(-ξ s) s c`. -/
def mB (ξ : ℝ) : ℝ := mom (fun t => sq t * cq t) ξ
/-- The moment `C = ∫ e^(-ξ s) s² c`. -/
def mC (ξ : ℝ) : ℝ := mom (fun t => sq t * (sq t * cq t)) ξ
/-- The moment `S = ∫ e^(-ξ s) s`. -/
def mS (ξ : ℝ) : ℝ := mom sq ξ

/-- `A' = -B`. -/
theorem hasDerivAt_mA (ξ : ℝ) : HasDerivAt mA (-mB ξ) ξ := hasDerivAt_mom continuous_cq ξ

/-- `B' = -C`. -/
theorem hasDerivAt_mB (ξ : ℝ) : HasDerivAt mB (-mC ξ) ξ :=
  hasDerivAt_mom (g := fun t => sq t * cq t) (by fun_prop) ξ

/-- `sin(t/2)` has derivative `cos(t/2)/2`. -/
theorem hasDerivAt_sin_half (t : ℝ) : HasDerivAt (fun t => sin (t / 2)) (cos (t / 2) / 2) t := by
  refine (((hasDerivAt_id t).div_const 2).sin).congr_deriv ?_
  simp only [id]; ring

/-- `cos(t/2)` has derivative `-sin(t/2)/2`. -/
theorem hasDerivAt_cos_half (t : ℝ) :
    HasDerivAt (fun t => cos (t / 2)) (-sin (t / 2) / 2) t := by
  refine (((hasDerivAt_id t).div_const 2).cos).congr_deriv ?_
  simp only [id]; ring

/-- The weight and its derivative. -/
theorem hasDerivAt_weight (ξ t : ℝ) :
    HasDerivAt (fun t => exp (-ξ * sin (t / 2) ^ 2))
      (exp (-ξ * sin (t / 2) ^ 2) * (-ξ * (sin (t / 2) * cos (t / 2)))) t := by
  refine ((((hasDerivAt_sin_half t).pow 2).const_mul (-ξ)).exp).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]; ring

/-- Integration by parts: `ξ B = (A - S) / 2`. -/
theorem ibp_B (ξ : ℝ) : ξ * mB ξ = (mA ξ - mS ξ) / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t => exp (-ξ * sin (t / 2) ^ 2) * (sin (t / 2) * cos (t / 2)))
      (exp (-ξ * sin (t / 2) ^ 2) * cq t / 2 - exp (-ξ * sin (t / 2) ^ 2) * sq t / 2
        - ξ * (exp (-ξ * sin (t / 2) ^ 2) * (sq t * cq t))) t := by
    intro t
    refine ((hasDerivAt_weight ξ t).mul
      ((hasDerivAt_sin_half t).mul (hasDerivAt_cos_half t))).congr_deriv ?_
    unfold sq cq; simp only [Pi.mul_apply]; ring
  have i1 : IntervalIntegrable (fun t => exp (-ξ * sin (t / 2) ^ 2) * cq t / 2) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => exp (-ξ * sin (t / 2) ^ 2) * sq t / 2) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun t => ξ * (exp (-ξ * sin (t / 2) ^ 2) * (sq t * cq t)))
      volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun t _ => hd t) ((i1.sub i2).sub i3)
  rw [intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul] at h
  simp only [zero_div, sin_zero, cos_pi_div_two, zero_mul, mul_zero, sub_zero] at h
  unfold mA mB mS mom
  linarith

/-- Integration by parts: the equation for the moments. -/
theorem ibp_C (ξ : ℝ) : ξ * mC ξ - (2 + ξ) * mB ξ + mA ξ / 2 = 0 := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t => exp (-ξ * sin (t / 2) ^ 2) * (sin (t / 2) * cos (t / 2) ^ 3))
      (ξ * (exp (-ξ * sin (t / 2) ^ 2) * (sq t * (sq t * cq t)))
        - (2 + ξ) * (exp (-ξ * sin (t / 2) ^ 2) * (sq t * cq t))
        + exp (-ξ * sin (t / 2) ^ 2) * cq t / 2) t := by
    intro t
    refine ((hasDerivAt_weight ξ t).mul
      ((hasDerivAt_sin_half t).mul ((hasDerivAt_cos_half t).pow 3))).congr_deriv ?_
    have hp : sin (t / 2) ^ 2 = 1 - cos (t / 2) ^ 2 := sin_sq _
    unfold sq cq; simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    linear_combination (exp (-ξ * sin (t / 2) ^ 2) * cos (t / 2) ^ 2
      * (1 / 2 - ξ * sin (t / 2) ^ 2)) * hp
  have i1 : IntervalIntegrable
      (fun t => ξ * (exp (-ξ * sin (t / 2) ^ 2) * (sq t * (sq t * cq t)))) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable
      (fun t => (2 + ξ) * (exp (-ξ * sin (t / 2) ^ 2) * (sq t * cq t))) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun t => exp (-ξ * sin (t / 2) ^ 2) * cq t / 2) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun t _ => hd t) ((i1.sub i2).add i3)
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [zero_div, sin_zero, cos_pi_div_two, zero_mul, mul_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  unfold mA mB mC mom
  linarith

/-- `A(0) = π / 2`. -/
theorem mA_zero : mA 0 = π / 2 := by
  unfold mA mom
  have h : (fun t : ℝ => exp (-0 * sin (t / 2) ^ 2) * cq t) = fun t => 1 / 2 + cos t / 2 := by
    funext t
    unfold cq
    rw [cos_sq, mul_div_cancel₀ t two_ne_zero]
    simp
  rw [h, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos]
  simp

/-- `A > 0`. -/
theorem mA_pos (ξ : ℝ) : 0 < mA ξ := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht => ?_) pi_pos
  have h : 0 < cos (t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  unfold cq
  positivity

/-- `B ≥ 0`. -/
theorem mB_nonneg (ξ : ℝ) : 0 ≤ mB ξ := by
  refine intervalIntegral.integral_nonneg pi_pos.le fun t _ => ?_
  unfold sq cq
  positivity

/-- `S ≥ 0`. -/
theorem mS_nonneg (ξ : ℝ) : 0 ≤ mS ξ := by
  refine intervalIntegral.integral_nonneg pi_pos.le fun t _ => ?_
  unfold sq
  positivity

/-- `S ≥ e^(-ξ) A` for `ξ ≥ 0`, by the reflection `t ↦ π - t`. -/
theorem exp_mA_le_mS {ξ : ℝ} (hξ : 0 ≤ ξ) : exp (-ξ) * mA ξ ≤ mS ξ := by
  have hr : mS ξ = ∫ t in (0 : ℝ)..π, exp (-ξ * cq t) * cq t := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun t => exp (-ξ * sin (t / 2) ^ 2) * sq t) π
    rw [sub_self, sub_zero] at h
    unfold mS mom
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hs : sin ((π - t) / 2) = cos (t / 2) := by
      rw [sub_div, sin_pi_div_two_sub]
    simp only [sq, cq, hs]
  rw [hr]
  unfold mA mom
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
  rw [← mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (sq_nonneg _)
  have h1 : cq t = 1 - sin (t / 2) ^ 2 := cos_sq' _
  have h2 : 0 ≤ ξ * sin (t / 2) ^ 2 := mul_nonneg hξ (sq_nonneg _)
  rw [h1]
  nlinarith

end Results.Exchange.Repulsion
