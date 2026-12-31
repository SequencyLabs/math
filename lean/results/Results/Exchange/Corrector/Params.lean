import Results.Exchange.Defs

/-! The parameters for large `a`, written with `u = √Λ`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Cor

/-- `u = √Λ`; then `Λ = u²` and `m = u⁸`. -/
def uu (a : ℝ) : ℝ := √(Lam a)

/-- What "`a` large" means here: `U` bounds `u` from below and `A` is the constant of `tau_size`. -/
structure Big (a U A : ℝ) : Prop where
  pos : 0 < a
  lg : 10000 ≤ Real.log a
  hA : A ≤ Real.log a
  hL : 48 * Real.log a ≤ Lam a
  hu : U ≤ uu a
  am : 16 * mm a ≤ a
  hA0 : A0 a * a ≤ 1 / U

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
theorem ev_big (U A : ℝ) (hU : 0 < U) : ∀ᶠ a in atTop, Big a U A := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 10000 A),
    ev_log (s := 1 / 100) (by norm_num) 48, ev_rpow (s := 1 / 100) (by norm_num) (U ^ 2),
    ev_rpow (s := 96 / 100) (by norm_num) 16, ev_rpow (s := 1 / 6) (by norm_num) U,
    eventually_gt_atTop (0 : ℝ)] with a h1 h2 h3 h4 h5 h0
  refine ⟨h0, le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2, ?_, ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le h3
  · have : a = a ^ (96 / 100 : ℝ) * mm a := by
      unfold mm
      rw [← Real.rpow_add h0]; norm_num
    conv_rhs => rw [this]
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h0.le _)
  · have e : A0 a * a = (a ^ (1 / 6 : ℝ))⁻¹ := by
      unfold A0
      conv_lhs => arg 2; rw [← Real.rpow_one a]
      rw [← Real.rpow_add h0, ← Real.rpow_neg h0.le]
      norm_num
    rw [e]
    simpa only [one_div] using inv_anti₀ hU h5

variable {a U A : ℝ}

/-- `Λ = u²`. -/
theorem Lam_eq (ha : 0 < a) : Lam a = uu a ^ 2 := by
  unfold uu
  rw [Real.sq_sqrt]
  exact (Real.rpow_pos_of_pos ha _).le

/-- `m = u⁸`. -/
theorem mm_eq (ha : 0 < a) : mm a = uu a ^ 8 := by
  have : mm a = Lam a ^ 4 := by
    unfold mm Lam
    rw [← Real.rpow_natCast (a ^ (1 / 100 : ℝ)) 4, ← Real.rpow_mul ha.le]
    norm_num
  rw [this, Lam_eq ha, ← pow_mul]

/-- `Λ^(-1/2) = u⁻¹`. -/
theorem Lam_half (ha : 0 < a) : Lam a ^ (-(1 / 2) : ℝ) = (uu a)⁻¹ := by
  have h : 0 ≤ Lam a := (Real.rpow_pos_of_pos ha _).le
  rw [Real.rpow_neg h, ← Real.sqrt_eq_rpow]
  rfl

/-- `Λ^(-3/2) = u⁻³`. -/
theorem Lam_three (ha : 0 < a) : Lam a ^ (-(3 / 2) : ℝ) = (uu a ^ 3)⁻¹ := by
  have h : 0 < Lam a := Real.rpow_pos_of_pos ha _
  have e : (-(3 / 2) : ℝ) = -(1 / 2) + -1 := by norm_num
  rw [e, Real.rpow_add h, Lam_half ha, Real.rpow_neg_one, Lam_eq ha, ← mul_inv]
  ring_nf

/-- The basic consequences of `Big`. -/
theorem Big.facts (B : Big a U A) (hU : 100 ≤ U) :
    100 ≤ uu a ∧ 30000 ≤ R0 a ∧ 48 * Real.log a ≤ uu a ^ 2 ∧ 16 * uu a ^ 8 ≤ a := by
  refine ⟨hU.trans B.hu, ?_, ?_, ?_⟩
  · have := B.lg; unfold R0; linarith
  · rw [← Lam_eq B.pos]; exact B.hL
  · rw [← mm_eq B.pos]; exact B.am

end Results.Exchange.Cor
