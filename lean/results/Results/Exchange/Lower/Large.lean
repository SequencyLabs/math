import Results.Exchange.Defs
import Results.Exchange.Imports

/-! Package B17, "Lower": everything that "`a` large" is used for. -/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Results.Exchange.Low

/-- `a` is large, compared with the constant `A` of the estimates and with `K`. -/
structure Lg (a A K : ℝ) : Prop where
  ha : 1000 ≤ a
  hlog : 300 ≤ Real.log a
  hA : 10 ≤ A
  hAl : 10 * A ≤ Real.log a
  hLam : 1000000 * Real.log a ≤ Lam a
  hm : 100 * mm a ≤ a
  hK : 40000 ≤ K
  hKa : 1000 * K * Real.log a ≤ a
  hT : 16 * (a + 8 * K * Real.log a + 2 * A) * a ^ (-(3 : ℝ)) ≤ 1
  hd : 1000 * A * a ^ (-(4 / 3) : ℝ) ≤ A0 a

/-- A logarithm is below every power. -/
theorem ev_log {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∀ᶠ a : ℝ in atTop, C * Real.log a ≤ a ^ s := by
  have h := (isLittleO_log_rpow_atTop hs).def (c := (|C| + 1)⁻¹) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with a ha h1
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at ha
  nlinarith [le_abs_self C, Real.log_nonneg h1]

/-- All large `a` are large. -/
theorem eventually_Lg {A K : ℝ} (hA : 10 ≤ A) (hK : 40000 ≤ K) : ∀ᶠ a in atTop, Lg a A K := by
  have hlog : ∀ C : ℝ, ∀ᶠ a : ℝ in atTop, C ≤ Real.log a := fun C =>
    Real.tendsto_log_atTop.eventually_ge_atTop C
  have hrp : ∀ s : ℝ, 0 < s → ∀ C : ℝ, ∀ᶠ a : ℝ in atTop, C ≤ a ^ s := fun s hs C =>
    (tendsto_rpow_atTop hs).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1000 : ℝ), hlog 300, hlog (10 * A),
    ev_log (s := 1 / 100) (by norm_num) 1000000, hrp (24 / 25) (by norm_num) 100,
    ev_log (s := 1) one_pos (1000 * K), eventually_ge_atTop (16 * (2 + 2 * A)),
    ev_log (s := 1) one_pos (8 * K), hrp (1 / 6) (by norm_num) (1000 * A)]
    with a ha h300 hAl hLam h24 hKa hbig h8 h6
  have a0 : 0 < a := by linarith
  refine ⟨ha, h300, hA, hAl, hLam, ?_, hK, ?_, ?_, ?_⟩
  · have e : a = a ^ (24 / 25 : ℝ) * a ^ (1 / 25 : ℝ) := by
      rw [← Real.rpow_add a0]; norm_num
    calc 100 * mm a ≤ a ^ (24 / 25 : ℝ) * a ^ (1 / 25 : ℝ) :=
          mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg a0.le _)
      _ = a := e.symm
  · rwa [Real.rpow_one] at hKa
  · rw [Real.rpow_one] at h8
    have h3 : a ^ (-(3 : ℝ)) = (a ^ 3)⁻¹ := by
      rw [Real.rpow_neg a0.le]; norm_num
    rw [h3, ← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : 16 * (a + 8 * K * Real.log a + 2 * A) ≤ a * a := by
      have : a + 8 * K * Real.log a + 2 * A ≤ (2 + 2 * A) * a := by
        have h9 : 2 * A * 1 ≤ 2 * A * a := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e : (2 + 2 * A) * a = a + a + 2 * A * a := by ring
        linarith only [h8, h9, e]
      nlinarith [mul_le_mul_of_nonneg_right hbig a0.le]
    calc _ ≤ a * a * 1 := by rw [mul_one]; exact h1
      _ ≤ a * a * a := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = a ^ 3 := by ring
  · unfold A0
    have e : a ^ (-(7 / 6) : ℝ) = a ^ (1 / 6 : ℝ) * a ^ (-(4 / 3) : ℝ) := by
      rw [← Real.rpow_add a0]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg a0.le _)

namespace Lg

variable {a A K : ℝ} (L : Lg a A K)
include L

/-- `a > 0`. -/
theorem a0 : 0 < a := by have := L.ha; linarith

omit L in
/-- `R_0 = 3 log a`. -/
theorem R0_eq : R0 a = 3 * Real.log a := rfl

/-- `R_0 ≥ 5`. -/
theorem R0_ge : 5 ≤ R0 a := by have := L.hlog; unfold R0; linarith

/-- `R_s ≥ 5`. -/
theorem Rs_ge : 5 ≤ Rs a := by have := L.hlog; unfold Rs; linarith

/-- `Λ` is large. -/
theorem Lam_ge : 300000000 ≤ Lam a := by
  have := L.hlog
  have := L.hLam
  linarith

/-- `m = Λ⁴`. -/
theorem mm_eq : mm a = Lam a ^ 4 := by
  unfold mm Lam
  rw [← Real.rpow_natCast, ← Real.rpow_mul L.a0.le]
  norm_num

/-- `Λ` is small against `m`. -/
theorem Lam_mm : 1000000 * Lam a ≤ mm a := by
  have h := L.Lam_ge
  have h3 : (1000000 : ℝ) ≤ Lam a ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 3)
  rw [L.mm_eq, pow_succ (Lam a) 3]
  exact mul_le_mul_of_nonneg_right h3 (by linarith)

/-- `m` is large. -/
theorem mm_ge : 1000000 ≤ mm a := by
  have := L.Lam_mm
  have := L.Lam_ge
  linarith

/-- `a^(-1/2)` is small. -/
theorem sqrt_inv : (√a)⁻¹ ≤ 1 / 30 := by
  have h : 30 ≤ √a := Real.le_sqrt_of_sq_le (by have := L.ha; linarith)
  rw [one_div]
  exact inv_anti₀ (by norm_num) h

/-- `A_0 > 0`. -/
theorem A0_pos : 0 < A0 a := Real.rpow_pos_of_pos L.a0 _

/-- `A_0` is small. -/
theorem A0_le : A0 a ≤ 1 / 1000 := by
  have h1 : A0 a ≤ a ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by have := L.ha; linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  rw [one_div]
  exact h1.trans (inv_anti₀ (by norm_num) L.ha)

end Lg

end Results.Exchange.Low
