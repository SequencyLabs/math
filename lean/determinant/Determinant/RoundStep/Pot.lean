/-
Potential energy and high moment of the error and of the slack.
-/
module

public import Determinant.RoundStep.Static

/-!
# Bounds for the relative error

If the integral of `ρ^(2/d) ρ e²/φ` and the integral of `ρ e^12` are bounded, then the potential
energy of `ρ (|e| + k)` and the integral of `ρ (|e| + k)^12` are bounded, where `k = rk` is the
relative slack and `φ = rph = k + N^(-2/3)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix
open Kinetic.Textbook

namespace Determinant.RoundStep

variable {d n m N : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- `ρ φ = kp |slack|² + N^(-2/3) ρ`. -/
theorem mul_rph (h : PosState ρ W lam) (N : ℕ) (x : Rd d) :
    ρ x * rph N ρ lam W x =
      kp lam * ‖slack lam W x‖ ^ 2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * ρ x := by
  rw [rph, mul_add, mul_comm (ρ x) (_ ^ _), PosState.rk_eq, mul_left_comm]
  congr 2
  rcases eq_or_ne (ρ x) 0 with h0 | h0
  · have h1 := h.norm_slack_sq_le x
    rw [h0] at h1
    rw [h0, zero_mul]
    exact le_antisymm (sq_nonneg _) h1
  · rw [mul_div_cancel₀ _ h0]

/-- The potential energy density of the slack is integrable. -/
theorem integrable_slack_pot (hd : 2 ≤ d) (hρ : Admissible ρ G) (h : PosState ρ W lam) :
    Integrable fun x => ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2 :=
  integrable_rpow_mul hd h.measurable hρ (h.measurable_slack.norm.pow_const 2) (c := 1)
    fun x => by
      rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      exact h.norm_slack_sq_le x

/-- `ρ^(2/d) ρ φ` is integrable. -/
theorem integrable_rph (hd : 2 ≤ d) (hρ : Admissible ρ G) (h : PosState ρ W lam) (N : ℕ) :
    Integrable fun x => ρ x ^ ((2 : ℝ) / d) * (ρ x * rph N ρ lam W x) := by
  refine (((integrable_slack_pot hd hρ h).const_mul (kp lam)).add
    (((mainTheorem d hd).1 ρ G hρ).const_mul ((N : ℝ) ^ (-(2 : ℝ) / 3)))).congr
      (.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [mul_rph h, ← rpow_mul_self hd hρ]
  ring

/-- **The potential energy of `ρ φ`** is at most a multiple of the allowed error. -/
theorem integral_rph_le (hd : 2 ≤ d) (hD : IsData N ρ G) (h : PosState ρ W lam)
    {A : ℝ} (hS : kp lam * ((∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
      (energy (slack lam W)).toReal) ≤ A * errJ N ρ G) :
    ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * rph N ρ lam W x) ≤
      (A + (tfConst d 1)⁻¹) * errJ N ρ G := by
  have hρ := hD.admissible
  have h1 : ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * rph N ρ lam W x) =
      kp lam * (∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
        (N : ℝ) ^ (-(2 : ℝ) / 3) * ∫ x, ρ x ^ (1 + (2 : ℝ) / d) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_slack_pot hd hρ h).const_mul _)
        (((mainTheorem d hd).1 ρ G hρ).const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [mul_rph h, ← rpow_mul_self hd hρ]
    ring
  have h2 := rpow_mul_integral_le_errJ (N := N) (ρ := ρ) (G := G) hd
  have h3 := mul_nonneg h.kp_pos.le (ENNReal.toReal_nonneg (a := energy (slack lam W)))
  rw [h1]
  linarith

section Error

variable {e : Rd d → ℝ} {c : ℝ}

/-- `ρ (|e| + k) ≤ ρ e²/φ + 2 ρ φ`. -/
theorem mul_abs_add_le (hN : 1 ≤ N) (h : PosState ρ W lam) (x : Rd d) :
    ρ x * (|e x| + rk ρ lam W x) ≤
      ρ x / rph N ρ lam W x * e x ^ 2 + 2 * (ρ x * rph N ρ lam W x) := by
  have h1 := h.rph_pos hN x
  have h2 : rk ρ lam W x ≤ rph N ρ lam W x := PosState.rk_le_rph hN x
  have h3 : |e x| ≤ e x ^ 2 / rph N ρ lam W x + rph N ρ lam W x := by
    rw [div_add' _ _ _ h1.ne', le_div_iff₀ h1, ← sq_abs (e x)]
    nlinarith [sq_nonneg (|e x| - rph N ρ lam W x), abs_nonneg (e x),
      mul_nonneg (abs_nonneg (e x)) h1.le]
  calc _ ≤ ρ x * (e x ^ 2 / rph N ρ lam W x + rph N ρ lam W x + rph N ρ lam W x) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h2) (h.nonneg x)
    _ = _ := by ring

/-- The potential energy density of a bounded relative error is integrable. -/
theorem integrable_pot (hd : 2 ≤ d) (hρ : Admissible ρ G) (h : PosState ρ W lam)
    (he : Measurable e) (hc : ∀ x, |e x| ≤ c) :
    Integrable fun x => ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + rk ρ lam W x)) :=
  integrable_rpow_mul hd h.measurable hρ (h.measurable.mul (he.norm.add h.measurable_rk))
    (c := c + 1) fun x => by
      have h1 : 0 ≤ |e x| + rk ρ lam W x := add_nonneg (abs_nonneg _) (h.rk_nonneg x)
      rw [abs_mul, abs_of_nonneg (h.nonneg x), abs_of_nonneg h1,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (add_le_add (hc x) (h.rk_le_one x)) (h.nonneg x)

/-- **The potential energy of the error.** -/
theorem integral_pot_le (hd : 2 ≤ d) (hN : 1 ≤ N) (hρ : Admissible ρ G) (h : PosState ρ W lam)
    (he : Measurable e) (hc : ∀ x, |e x| ≤ c) :
    ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + rk ρ lam W x)) ≤
      (∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x / rph N ρ lam W x * e x ^ 2)) +
        2 * ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * rph N ρ lam W x) := by
  have h1 := integrable_weight hd hN hρ h (he.pow_const 2) (c := c ^ 2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc x) 2
  have h2 := (integrable_rph hd hρ h N).const_mul 2
  rw [← integral_const_mul, ← integral_add h1 h2]
  refine integral_mono (integrable_pot hd hρ h he hc) (h1.add h2) fun x => ?_
  have h3 := mul_le_mul_of_nonneg_left (mul_abs_add_le (e := e) hN h x)
    (Real.rpow_nonneg (h.nonneg x) ((2 : ℝ) / d))
  simp only
  linarith

/-- The missing density is part of the error. -/
theorem integral_missing_le (hd : 2 ≤ d) (hρ : Admissible ρ G) (h : PosState ρ W lam)
    (he : Measurable e) (hc : ∀ x, |e x| ≤ c) {S : Rd d → Vec m}
    (hS : ∀ x, ‖S x‖ ^ 2 = ρ x * (1 + e x)) :
    ∫ x, ρ x ^ ((2 : ℝ) / d) * max (ρ x - ‖S x‖ ^ 2) 0 ≤
      ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + rk ρ lam W x)) := by
  have h0 (x : Rd d) := Real.rpow_nonneg (h.nonneg x) ((2 : ℝ) / d)
  refine integral_mono_of_nonneg
    (.of_forall fun x => mul_nonneg (h0 x) (le_max_right _ _)) (integrable_pot hd hρ h he hc)
    (.of_forall fun x => mul_le_mul_of_nonneg_left ?_ (h0 x))
  have h1 := h.nonneg x
  have h2 := h.rk_nonneg x
  refine max_le ?_ (mul_nonneg h1 (add_nonneg (abs_nonneg _) h2))
  have h3 := mul_le_mul_of_nonneg_left (show -e x ≤ |e x| + rk ρ lam W x by
    linarith [neg_abs_le (e x)]) h1
  rw [hS]
  linarith

/-- Moments of a bounded function with the weight `ρ` are finite. -/
theorem integrable_mul_pow (hi : Integrable ρ) (h : PosState ρ W lam) (he : Measurable e)
    (hc : ∀ x, |e x| ≤ c) (k : ℕ) : Integrable fun x => ρ x * e x ^ k := by
  refine (hi.mul_const (c ^ k)).mono' (h.measurable.mul (he.pow_const k)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg x), abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hc x) k) (h.nonneg x)

/-- **The high moment of the error.** -/
theorem moment_le (hi : Integrable ρ) (h : PosState ρ W lam) (he : Measurable e)
    (hc : ∀ x, |e x| ≤ c) :
    (Integrable fun x => ρ x * (|e x| + rk ρ lam W x) ^ 12) ∧
      ∫ x, ρ x * (|e x| + rk ρ lam W x) ^ 12 ≤
        2 ^ 11 * ((∫ x, ρ x * e x ^ 12) + slackMoment ρ lam W) := by
  have h1 : Integrable fun x => ρ x * (|e x| + rk ρ lam W x) ^ 12 :=
    integrable_mul_pow hi h (he.norm.add h.measurable_rk) (c := c + 1) (fun x => by
      change |(|e x| + rk ρ lam W x)| ≤ c + 1
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (h.rk_nonneg x))]
      exact add_le_add (hc x) (h.rk_le_one x)) 12
  have h2 := integrable_mul_pow hi h he hc 12
  have h3 : slackMoment ρ lam W = ∫ x, ρ x * rk ρ lam W x ^ 12 := by
    rw [slackMoment, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [PosState.rk_eq, mul_pow, show 12 = 2 * 6 from rfl, pow_mul (kp lam), h.kp_sq]
    ring
  have h4 := integrable_mul_pow hi h h.measurable_rk (c := 1) (fun x => by
    rw [abs_of_nonneg (h.rk_nonneg x)]
    exact h.rk_le_one x) 12
  refine ⟨h1, ?_⟩
  rw [h3, ← integral_add h2 h4, ← integral_const_mul]
  refine integral_mono h1 ((h2.add h4).const_mul _) fun x => ?_
  have h5 := add_pow_le (abs_nonneg (e x)) (h.rk_nonneg x) 12
  have h6 := mul_le_mul_of_nonneg_left h5 (h.nonneg x)
  have h7 : |e x| ^ 12 = e x ^ 12 := (even_two_mul 6).pow_abs (e x)
  rw [h7] at h6
  refine h6.trans_eq ?_
  norm_num
  ring

end Error

end Determinant.RoundStep
