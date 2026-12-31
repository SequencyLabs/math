import Results.Exchange.Defs
import Results.Exchange.Imports
import D69N.Route.Newton

/-! The transverse integral (9.4) (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff

namespace Results.Exchange

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace Slab

/-- `e^(-β|w|) |w|^k` is integrable on the plane. -/
theorem integrable_expn {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Integrable (fun w : E2 => Real.exp (-β * ‖w‖) * ‖w‖ ^ k) := by
  refine (integrable_fun_norm_addHaar (volume : Measure E2)
    (f := fun r => Real.exp (-β * r) * r ^ k)).2 ?_
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k + 1 : ℕ)) (b := β)
    (by have := Nat.cast_nonneg (α := ℝ) (k + 1); linarith) one_pos hβ
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [finrank_euclideanSpace_fin, Real.rpow_natCast, Real.rpow_one, smul_eq_mul,
    Nat.add_one_sub_one, pow_one]
  ring

/-- The Gaussian integral of the plane. -/
theorem gauss0 {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : E2 => Real.exp (-c * ‖w‖ ^ 2)) ∧
      ∫ w : E2, Real.exp (-c * ‖w‖ ^ 2) = Real.pi / c := by
  have h : ∫ w : E2, Real.exp (-c * ‖w‖ ^ 2) = Real.pi / c := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
    simp
  refine ⟨?_, h⟩
  refine Integrable.of_integral_ne_zero ?_
  rw [h]
  have := Real.pi_pos
  positivity

/-- The first moment of the Gaussian of the plane. -/
theorem gauss1 {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : E2 => Real.exp (-c * ‖w‖ ^ 2) * ‖w‖) ∧
      ∫ w : E2, Real.exp (-c * ‖w‖ ^ 2) * ‖w‖
        = 2 * Real.pi * (c ^ (-(3 / 2) : ℝ) * (1 / 2) * Real.Gamma (3 / 2)) := by
  have h : ∫ w : E2, Real.exp (-c * ‖w‖ ^ 2) * ‖w‖
      = 2 * Real.pi * (c ^ (-(3 / 2) : ℝ) * (1 / 2) * Real.Gamma (3 / 2)) := by
    rw [D69N.K8.integral_comp_norm_E2 (fun r => Real.exp (-c * r ^ 2) * r)]
    congr 1
    have e := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := c) two_pos
      (by norm_num) hc
    have e1 : (-(2 + 1) / 2 : ℝ) = -(3 / 2) := by norm_num
    have e2 : ((2 + 1) / 2 : ℝ) = 3 / 2 := by norm_num
    rw [e1, e2] at e
    rw [← e]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    simp only [Real.rpow_two]
    ring
  refine ⟨?_, h⟩
  refine Integrable.of_integral_ne_zero ?_
  rw [h]
  have := Real.pi_pos
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have := Real.rpow_pos_of_pos hc (-(3 / 2) : ℝ)
  positivity

/-- The pointwise bound behind (9.4). -/
theorem chi_split {b h r : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    Real.exp (-b * (√(h ^ 2 + r ^ 2) - h))
      ≤ Real.exp (-(b / 3 / (h + 1)) * r ^ 2) + Real.exp (-(b / 3) * r) := by
  have s0 := Real.sqrt_nonneg (h ^ 2 + r ^ 2)
  have s1 : √(h ^ 2 + r ^ 2) ^ 2 = h ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have s2 : h ≤ √(h ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  set s := √(h ^ 2 + r ^ 2) with hs
  have key : (s - h) * (s + h) = r ^ 2 := by nlinarith
  rcases le_total r (h + 1) with hle | hle
  · have h1 : s ≤ 2 * h + 1 := by
      rw [hs, Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith
    have h2 : r ^ 2 ≤ (s - h) * (3 * (h + 1)) := by
      rw [← key]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : r ^ 2 / (3 * (h + 1)) ≤ s - h := by
      rw [div_le_iff₀ (by positivity)]
      exact h2
    refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_left h3 hb.le
    have h5 : b / 3 / (h + 1) * r ^ 2 = b * (r ^ 2 / (3 * (h + 1))) := by
      field_simp
    linarith
  · have h1 : s ≤ h + r := by
      rw [hs, Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith [mul_nonneg hh hr]⟩
    have h2 : r * r ≤ (s - h) * (3 * r) := by
      rw [← sq, ← key]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : r ≤ (s - h) * 3 := by
      have r0 : 0 < r := by linarith
      nlinarith
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left h3 hb.le]

end Slab

open Slab

/-- (9.4), the transverse integral; `h` is the longitudinal distance from the nearer nucleus. -/
theorem transverse {b : ℝ} (hb : 0 < b) : ∃ A : ℝ, ∀ h : ℝ, 0 ≤ h →
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) =>
      Real.exp (-b * (√(h ^ 2 + ‖w‖ ^ 2) - h)) * (1 + ‖w‖)) ∧
    ∫ w : EuclideanSpace ℝ (Fin 2), Real.exp (-b * (√(h ^ 2 + ‖w‖ ^ 2) - h)) ≤ A * (1 + h) ∧
    ∫ w : EuclideanSpace ℝ (Fin 2), Real.exp (-b * (√(h ^ 2 + ‖w‖ ^ 2) - h)) * (1 + ‖w‖)
      ≤ A * (1 + h) ^ (3 / 2 : ℝ) := by
  set β := b / 3 with hβ
  have β0 : 0 < β := by positivity
  set G := Real.Gamma (3 / 2) with hG
  have G0 : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  set J0 := ∫ w : E2, Real.exp (-β * ‖w‖) * ‖w‖ ^ 0 with hJ0
  set J1 := ∫ w : E2, Real.exp (-β * ‖w‖) * ‖w‖ ^ 1 with hJ1
  have J00 : 0 ≤ J0 := integral_nonneg fun w => by positivity
  have J10 : 0 ≤ J1 := integral_nonneg fun w => by positivity
  set K1 := Real.pi / β with hK1
  set K2 := 2 * Real.pi * (β ^ (-(3 / 2) : ℝ) * (1 / 2) * G) with hK2
  have K10 : 0 ≤ K1 := by positivity
  have K20 : 0 ≤ K2 := by
    have := Real.rpow_pos_of_pos β0 (-(3 / 2) : ℝ)
    have := Real.pi_pos
    positivity
  refine ⟨K1 + K2 + J0 + J1, fun h hh => ?_⟩
  set H := 1 + h with hH
  have H0 : 0 < H := by linarith
  have H1 : 1 ≤ H := by linarith
  have H32 : H ≤ H ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one H]
    exact Real.rpow_le_rpow_of_exponent_le H1 (by norm_num)
  set c := β / H with hc
  have c0' : 0 < c := by positivity
  obtain ⟨g0i, g0⟩ := gauss0 c0'
  obtain ⟨g1i, g1⟩ := gauss1 c0'
  have e0 : Real.pi / c = K1 * H := by
    rw [hc, hK1]; field_simp
  have e1 : 2 * Real.pi * (c ^ (-(3 / 2) : ℝ) * (1 / 2) * G) = K2 * H ^ (3 / 2 : ℝ) := by
    have : c ^ (-(3 / 2) : ℝ) = β ^ (-(3 / 2) : ℝ) * H ^ (3 / 2 : ℝ) := by
      rw [hc, Real.div_rpow β0.le H0.le, Real.rpow_neg H0.le, div_inv_eq_mul]
    rw [this, hK2]; ring
  have i0 := integrable_expn β0 0
  have i1 := integrable_expn β0 1
  set f := fun w : E2 => Real.exp (-b * (√(h ^ 2 + ‖w‖ ^ 2) - h)) with hf
  have fc : Continuous f := by
    rw [hf]; fun_prop
  have hle : ∀ w : E2, f w ≤ Real.exp (-c * ‖w‖ ^ 2) + Real.exp (-β * ‖w‖) := by
    intro w
    have := chi_split hb hh (norm_nonneg w)
    rwa [add_comm h 1, ← hH] at this
  have le0 : ∀ w : E2, f w ≤ Real.exp (-c * ‖w‖ ^ 2) + Real.exp (-β * ‖w‖) * ‖w‖ ^ 0 := by
    intro w; simpa using hle w
  have le1 : ∀ w : E2, f w * (1 + ‖w‖) ≤ (Real.exp (-c * ‖w‖ ^ 2)
      + Real.exp (-c * ‖w‖ ^ 2) * ‖w‖) + (Real.exp (-β * ‖w‖) * ‖w‖ ^ 0
      + Real.exp (-β * ‖w‖) * ‖w‖ ^ 1) := by
    intro w
    have := mul_le_mul_of_nonneg_right (hle w)
      (show (0 : ℝ) ≤ 1 + ‖w‖ by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  have s0 : Integrable (fun w : E2 => Real.exp (-c * ‖w‖ ^ 2)
      + Real.exp (-c * ‖w‖ ^ 2) * ‖w‖) := g0i.add g1i
  have s1 : Integrable (fun w : E2 => Real.exp (-β * ‖w‖) * ‖w‖ ^ 0
      + Real.exp (-β * ‖w‖) * ‖w‖ ^ 1) := i0.add i1
  have hint : Integrable (fun w : E2 => f w * (1 + ‖w‖)) := by
    refine (s0.add s1).mono' (by fun_prop) (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))]
    exact le1 w
  refine ⟨hint, ?_, ?_⟩
  · have h1 : ∫ w, f w ≤ ∫ w : E2, (Real.exp (-c * ‖w‖ ^ 2)
        + Real.exp (-β * ‖w‖) * ‖w‖ ^ 0) :=
      integral_mono_of_nonneg (.of_forall fun w => (Real.exp_pos _).le) (g0i.add i0)
        (.of_forall le0)
    rw [integral_add g0i i0, g0, e0, ← hJ0] at h1
    refine h1.trans ?_
    have : J0 ≤ J0 * H := le_mul_of_one_le_right J00 H1
    nlinarith [mul_nonneg (add_nonneg K20 J10) H0.le]
  · have h1 : ∫ w, f w * (1 + ‖w‖) ≤ ∫ w : E2, ((Real.exp (-c * ‖w‖ ^ 2)
        + Real.exp (-c * ‖w‖ ^ 2) * ‖w‖) + (Real.exp (-β * ‖w‖) * ‖w‖ ^ 0
        + Real.exp (-β * ‖w‖) * ‖w‖ ^ 1)) :=
      integral_mono_of_nonneg
        (.of_forall fun w => mul_nonneg (Real.exp_pos _).le (by positivity)) (s0.add s1)
        (.of_forall le1)
    rw [integral_add s0 s1, integral_add g0i g1i, integral_add i0 i1, g0, g1, e0, e1,
      ← hJ0, ← hJ1] at h1
    refine h1.trans ?_
    have a1 : K1 * H ≤ K1 * H ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left H32 K10
    have a2 : J0 + J1 ≤ (J0 + J1) * H ^ (3 / 2 : ℝ) :=
      le_mul_of_one_le_right (add_nonneg J00 J10) (H1.trans H32)
    nlinarith

end Results.Exchange
