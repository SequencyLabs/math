/-
The two tests without translations: the potential energy of the error, and a high moment.
-/
module

public import Determinant.RoundStep.Form
public import Determinant.Rounding.Test
public import Determinant.Slack.States

/-!
# The static tests

* `testA`: the integral of `κ ρ^(2/d) ρ e² / φ`, where `e` is the relative error of the density and
  `φ = rph` is the relative slack plus `N^(-2/3)`.
* `testB`: the integral of `c ρ e^12`.

Both tests have finite moments, and the right sides of the rounding lemma are bounded by the
potential energy and by the moment `slackMoment` of the slack.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix
open Kinetic.Textbook

namespace Determinant.RoundStep

open Rounding

variable {d n m N : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-! ## The allowed error -/

/-- The gradient term is not negative. -/
theorem grad_nonneg (G : Fin d → Rd d → ℝ) : 0 ≤ ∑ j, ∫ x, G j x ^ 2 :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The semiclassical energy of a density of positive mass is positive. -/
theorem integral_rpow_pos (hd : 2 ≤ d) (hN : 1 ≤ N) (h : IsData N ρ G) :
    0 < ∫ x, ρ x ^ (1 + (2 : ℝ) / d) := by
  have h0 := h.admissible.nonneg
  have h1 : 0 ≤ ∫ x, ρ x ^ (1 + (2 : ℝ) / d) :=
    integral_nonneg fun x => Real.rpow_nonneg (h0 x) _
  refine h1.lt_of_ne' fun h2 => ?_
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (h0 x) _)
    ((mainTheorem d hd).1 ρ G h.admissible)).1 h2
  have h4 : ρ =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h3] with x hx
    exact (Real.rpow_eq_zero (h0 x) (by positivity)).1 hx
  have h5 := h.mass
  rw [integral_congr_ae h4, integral_zero] at h5
  have h6 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- The allowed error is positive. -/
theorem errJ_pos (hd : 2 ≤ d) (hN : 1 ≤ N) (h : IsData N ρ G) : 0 < errJ N ρ G :=
  add_pos_of_nonneg_of_pos (grad_nonneg G) (mul_pos (PosState.rpow_pos hN)
    (mul_pos (tfConst_one_pos hd) (integral_rpow_pos hd hN h)))

/-- The gradient term is at most the allowed error. -/
theorem grad_le_errJ (hd : 2 ≤ d) (hN : 1 ≤ N) (h : IsData N ρ G) :
    ∑ j, ∫ x, G j x ^ 2 ≤ errJ N ρ G :=
  le_add_of_nonneg_right (mul_pos (PosState.rpow_pos hN)
    (mul_pos (tfConst_one_pos hd) (integral_rpow_pos hd hN h))).le

/-- `N^(-2/3) ∫ ρ^(1+2/d)` is at most a multiple of the allowed error. -/
theorem rpow_mul_integral_le_errJ (hd : 2 ≤ d) :
    (N : ℝ) ^ (-(2 : ℝ) / 3) * ∫ x, ρ x ^ (1 + (2 : ℝ) / d) ≤ (tfConst d 1)⁻¹ * errJ N ρ G := by
  have h1 := tfConst_one_pos hd
  rw [le_inv_mul_iff₀ h1, errJ, B]
  have h2 := grad_nonneg G
  linarith

/-! ## The test for the potential energy of the error -/

/-- The test with the value `κ ρ^(2/d) ρ e² / φ`. -/
def testA (N : ℕ) (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (κ : ℝ) :
    Test (Rd d) n where
  c x := κ * (ρ x ^ ((2 : ℝ) / d) * (ρ x / rph N ρ lam W x))
  y := nv ρ lam W
  y' := nv ρ lam W
  r := 1

/-- `ρ/φ ≤ N^(2/3) ρ`. -/
theorem div_rph_le (h : PosState ρ W lam) (hN : 1 ≤ N) (x : Rd d) :
    ρ x / rph N ρ lam W x ≤ ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ * ρ x := by
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (PosState.rpow_pos hN) (h.rpow_le_rph N x)) (h.nonneg x)

/-- `ρ^(2/d) (ρ/φ) f` is integrable for bounded `f`. -/
theorem integrable_weight (hd : 2 ≤ d) (hN : 1 ≤ N) (hρ : Admissible ρ G) (h : PosState ρ W lam)
    {f : Rd d → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    Integrable fun x => ρ x ^ ((2 : ℝ) / d) * (ρ x / rph N ρ lam W x * f x) := by
  refine integrable_rpow_mul hd h.measurable hρ
    ((h.measurable.div (h.measurable_rph N)).mul hf)
    (c := ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ * c) fun x => ?_
  have h1 : 0 ≤ ρ x / rph N ρ lam W x := div_nonneg (h.nonneg x) (h.rph_pos hN x).le
  rw [abs_mul, abs_of_nonneg h1]
  calc _ ≤ ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ * ρ x * c :=
        mul_le_mul (div_rph_le h hN x) (hc x) (abs_nonneg _) (h1.trans (div_rph_le h hN x))
    _ = _ := by ring

/-- The test for the potential energy satisfies the conditions of the rounding lemma. -/
theorem testA_adm (hd : 2 ≤ d) (hN : 1 ≤ N) (hρ : Admissible ρ G) (h : PosState ρ W lam) {κ : ℝ}
    (hκ : 0 ≤ κ) : (testA N ρ lam W κ).Adm volume where
  c_meas := ((h.measurable.pow_const _).mul
    (h.measurable.div (h.measurable_rph N))).const_mul κ
  y_meas := h.measurable_nv
  y'_meas := h.measurable_nv
  c_nonneg x := mul_nonneg hκ (mul_nonneg (Real.rpow_nonneg (h.nonneg x) _)
    (div_nonneg (h.nonneg x) (h.rph_pos hN x).le))
  one_le := le_rfl
  le_six := by simp [testA]
  moment := by
    have hm := PosState.measurable_dot h.measurable_nv h.measurable_nv
    have h1 := (integrable_weight hd hN hρ h (hm.mul hm)
      (c := (∑ i, (lam i)⁻¹) * ∑ i, (lam i)⁻¹) fun x => by
        have h2 := PosState.nv_dot_nonneg ρ lam W x
        rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg h2 h2)]
        exact mul_le_mul (h.nv_dot_le x) (h.nv_dot_le x) h2 (h2.trans (h.nv_dot_le x))).const_mul κ
    refine h1.congr (.of_forall fun x => ?_)
    simp only [testA, pow_one, Pi.mul_apply]
    ring

/-- The value of the test. -/
theorem testA_val (κ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, (testA N ρ lam W κ).c x * ((testA N ρ lam W κ).val M x ^ 2) ^ (testA N ρ lam W κ).r =
      κ * ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x / rph N ρ lam W x * qf ρ lam W M x ^ 2) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [testA, pow_one, Test.val, qf]
  ring

/-- The right side of the rounding lemma for the test. -/
theorem testA_slack (hd : 2 ≤ d) (hN : 1 ≤ N) (hρ : Admissible ρ G) (h : PosState ρ W lam)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x, (testA N ρ lam W κ).c x * ((testA N ρ lam W κ).slackVal (Matrix.diagonal lam) x /
        ∑ i, lam i * (1 - lam i)) ^ (testA N ρ lam W κ).r ≤
      κ * (kp lam * ∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) := by
  have hs : Integrable fun x => ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2 :=
    integrable_rpow_mul hd h.measurable hρ (h.measurable_slack.norm.pow_const 2) (c := 1)
      fun x => by
        rw [one_mul, abs_of_nonneg (sq_nonneg _)]
        exact h.norm_slack_sq_le x
  rw [← integral_const_mul, ← integral_const_mul]
  have hp (x : Rd d) : 0 ≤ (testA N ρ lam W κ).c x := (testA_adm hd hN hρ h hκ).c_nonneg x
  have he (x : Rd d) : (testA N ρ lam W κ).slackVal (Matrix.diagonal lam) x /
      ∑ i, lam i * (1 - lam i) = rk ρ lam W x ^ 2 := by
    have h1 : ∑ i, lam i * (1 - lam i) = frac lam := rfl
    rw [h1, div_eq_mul_inv, ← h.kp_sq, PosState.rk_eq, mul_pow]
    simp only [testA, Test.slackVal, h.nv_dot_slack]
    ring
  refine integral_mono_of_nonneg (.of_forall fun x => ?_) ((hs.const_mul _).const_mul _)
    (.of_forall fun x => ?_)
  · refine mul_nonneg (hp x) (pow_nonneg ?_ _)
    rw [he]
    exact sq_nonneg _
  · simp only [he]
    simp only [testA, pow_one]
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    rw [mul_left_comm (kp lam)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (h.nonneg x) _)
    have h1 := h.rph_pos hN x
    have h2 := h.rk_nonneg x
    have h3 : ρ x * rk ρ lam W x ≤ kp lam * ‖slack lam W x‖ ^ 2 := by
      rw [PosState.rk_eq, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ h.kp_pos.le
      rcases eq_or_ne (ρ x) 0 with h4 | h4
      · rw [h4, zero_mul]
        exact sq_nonneg _
      · rw [mul_div_cancel₀ _ h4]
    refine le_trans ?_ h3
    rw [div_mul_eq_mul_div, div_le_iff₀ h1, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (PosState.rk_le_rph hN x) (mul_nonneg (h.nonneg x) h2)

/-! ## The test for the high moment -/

/-- The test with the value `c ρ e^12`. -/
def testB (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (c : ℝ) : Test (Rd d) n where
  c x := c * ρ x
  y := nv ρ lam W
  y' := nv ρ lam W
  r := 6

/-- The test for the high moment satisfies the conditions of the rounding lemma. -/
theorem testB_adm (hi : Integrable ρ) (h : PosState ρ W lam) {c : ℝ} (hc : 0 ≤ c) :
    (testB ρ lam W c).Adm volume where
  c_meas := h.measurable.const_mul c
  y_meas := h.measurable_nv
  y'_meas := h.measurable_nv
  c_nonneg x := mul_nonneg hc (h.nonneg x)
  one_le := by simp [testB]
  le_six := le_rfl
  moment := by
    have hm := PosState.measurable_dot h.measurable_nv h.measurable_nv
    refine ((hi.const_mul c).mul_const (((∑ i, (lam i)⁻¹) * ∑ i, (lam i)⁻¹) ^ 6)).mono'
      (((h.measurable.const_mul c).mul ((hm.mul hm).pow_const 6)).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    have h2 := PosState.nv_dot_nonneg ρ lam W x
    have h3 := mul_nonneg h2 h2
    have h4 := mul_nonneg hc (h.nonneg x)
    rw [Real.norm_eq_abs]
    change |c * ρ x * (nv ρ lam W x ⬝ᵥ nv ρ lam W x * nv ρ lam W x ⬝ᵥ nv ρ lam W x) ^ 6| ≤ _
    rw [abs_of_nonneg (mul_nonneg h4 (pow_nonneg h3 _))]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 ?_ 6) h4
    exact mul_le_mul (h.nv_dot_le x) (h.nv_dot_le x) h2 (h2.trans (h.nv_dot_le x))

/-- The value of the test. -/
theorem testB_val (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, (testB ρ lam W c).c x * ((testB ρ lam W c).val M x ^ 2) ^ (testB ρ lam W c).r =
      c * ∫ x, ρ x * qf ρ lam W M x ^ 12 := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [testB, Test.val, qf]
  ring

/-- The right side of the rounding lemma for the test. -/
theorem testB_slack (h : PosState ρ W lam) (c : ℝ) :
    ∫ x, (testB ρ lam W c).c x * ((testB ρ lam W c).slackVal (Matrix.diagonal lam) x /
        ∑ i, lam i * (1 - lam i)) ^ (testB ρ lam W c).r = c * slackMoment ρ lam W := by
  rw [slackMoment, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 : ∑ i, lam i * (1 - lam i) = frac lam := rfl
  simp only [h1, testB, Test.slackVal, h.nv_dot_slack]
  rw [div_eq_mul_inv]
  ring

/-! ## The moment of the slack -/

/-- The integrand of `slackMoment` is integrable. -/
theorem integrable_slack_pow (hi : Integrable ρ) (h : PosState ρ W lam) :
    Integrable fun x => ρ x * (‖slack lam W x‖ ^ 2 / ρ x) ^ 12 := by
  refine hi.mono' (h.measurable.mul (((h.measurable_slack.norm.pow_const 2).div
    h.measurable).pow_const 12)).aestronglyMeasurable (.of_forall fun x => ?_)
  have h1 := pow_nonneg (h.div_nonneg x) 12
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg x) h1)]
  exact mul_le_of_le_one_right (h.nonneg x) (pow_le_one₀ (h.div_nonneg x) (h.div_le_one x))

/-- The moment of the slack is positive. -/
theorem slackMoment_pos (hi : Integrable ρ) (h : PosState ρ W lam) : 0 < slackMoment ρ lam W := by
  refine mul_pos (pow_pos (inv_pos.2 h.frac_pos) 6) ?_
  have h0 (x : Rd d) : 0 ≤ ρ x * (‖slack lam W x‖ ^ 2 / ρ x) ^ 12 :=
    mul_nonneg (h.nonneg x) (pow_nonneg (h.div_nonneg x) 12)
  refine (integral_nonneg h0).lt_of_ne' fun h1 => ?_
  have h2 := (integral_eq_zero_iff_of_nonneg h0 (integrable_slack_pow hi h)).1 h1
  have h3 : ∀ᵐ x, slack lam W x = 0 := by
    filter_upwards [h2] with x hx
    have h4 := h.norm_slack_sq_le x
    rcases mul_eq_zero.1 hx with h5 | h5
    · rw [h5] at h4
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
    · rcases div_eq_zero_iff.1 (pow_eq_zero_iff (by norm_num) |>.1 h5) with h6 | h6
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
      · rw [h6] at h4
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
  have h4 (i : Fin n) : lam i * (1 - lam i) = 0 := by
    have h5 : ∫ x, slack lam W x i * slack lam W x i = lam i * (1 - lam i) := by
      have h6 : (fun x => slack lam W x i * slack lam W x i) =
          fun x => (1 - lam i) * (W x i * W x i) := by
        funext x
        rw [slack_apply]
        linear_combination W x i ^ 2 * Real.mul_self_sqrt (sub_nonneg.2 (h.state.le_one i))
      rw [h6, integral_const_mul, h.state.gram, ite_eq_left rfl, mul_comm]
    rw [← h5, integral_congr_ae (g := fun _ => (0 : ℝ)) (h3.mono fun x hx => by simp [hx]),
      integral_zero]
  have h5 : frac lam = 0 := Finset.sum_eq_zero fun i _ => h4 i
  have h6 := h.one_le
  linarith

end Determinant.RoundStep
