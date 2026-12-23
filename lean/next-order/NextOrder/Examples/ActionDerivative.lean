module

public import NextOrder.Examples.Curve

/-!
# Radial potentials: the derivative of the action

`d/dL (radAction L - L turn L) = -turn L` (EXAMPLES, X23).  With `R² = Lm² - L²` one has
`radAction L - L turn L = ∫ R² cos² a u(R sin a) da = R ∫ sin a U(R sin a) da`, and the last
expression has the derivative `R ∫ u(R sin a) da` in `R`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open Kinetic (Pos)

namespace NextOrder.Ex

variable {d : ℕ} {W : Pos d → ℝ} {Lm : ℝ} {U u Z : ℝ → ℝ}

namespace Orbit

/-- Integration by parts over a period: `∫ sin a U(R sin a) da = R ∫ cos² a u(R sin a) da`. -/
theorem integral_sin_mul_U (h : RadialProfile W Lm U u Z) {R : ℝ} (h0 : 0 ≤ R) (hR : R < Lm) :
    ∫ a in (0 : ℝ)..2 * Real.pi, Real.sin a * U (R * Real.sin a) =
      R * ∫ a in (0 : ℝ)..2 * Real.pi, Real.cos a ^ 2 * u (R * Real.sin a) := by
  have hu := continuous_u_sin h h0 hR
  have hU := continuous_U_sin h h0 hR
  have hd (a : ℝ) : HasDerivAt (fun a => Real.cos a * U (R * Real.sin a))
      (R * (Real.cos a ^ 2 * u (R * Real.sin a)) - Real.sin a * U (R * Real.sin a)) a := by
    have h1 := (Real.hasDerivAt_cos a).mul
      ((h.hasDeriv _ (mul_sin_mem h0 hR a)).comp a ((Real.hasDerivAt_sin a).const_mul R))
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have c1 : Continuous fun a => R * (Real.cos a ^ 2 * u (R * Real.sin a)) :=
    continuous_const.mul ((Real.continuous_cos.pow 2).mul hu)
  have c2 : Continuous fun a => Real.sin a * U (R * Real.sin a) := Real.continuous_sin.mul hU
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun a _ => hd a) ((c1.sub c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h2
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, sub_self] at h2
  linarith

/-- Differentiation under the integral: `d/dR ∫ sin a U(R sin a) da = ∫ sin² a u(R sin a) da`. -/
theorem hasDerivAt_integral_U (h : RadialProfile W Lm U u Z) {R : ℝ} (h0 : 0 < R) (hR : R < Lm) :
    HasDerivAt (fun R => ∫ a in (0 : ℝ)..2 * Real.pi, Real.sin a * U (R * Real.sin a))
      (∫ a in (0 : ℝ)..2 * Real.pi, Real.sin a ^ 2 * u (R * Real.sin a)) R := by
  obtain ⟨R', h1, h2⟩ := exists_between hR
  have hsub : Icc (-R') R' ⊆ Ioo (-Lm) Lm := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.u_cont.mono hsub)
  have hcU {r : ℝ} (hr : r ∈ Ioo 0 R') : Continuous fun a => Real.sin a * U (r * Real.sin a) :=
    Real.continuous_sin.mul (continuous_U_sin h hr.1.le (hr.2.trans h2))
  have hnhds : Ioo 0 R' ∈ 𝓝 R := Ioo_mem_nhds h0 h1
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun r a => Real.sin a ^ 2 * u (r * Real.sin a)) (bound := fun _ => C) hnhds
    ?_ ((hcU ⟨h0, h1⟩).intervalIntegrable _ _) ?_ ?_ (intervalIntegrable_const) ?_).2
  · filter_upwards [hnhds] with r hr
    exact (hcU hr).aestronglyMeasurable
  · exact ((Real.continuous_sin.pow 2).mul (continuous_u_sin h h0.le hR)).aestronglyMeasurable
  · refine .of_forall fun a _ r hr => ?_
    have h3 : r * Real.sin a ∈ Icc (-R') R' := by
      have := Real.sin_le_one a; have := Real.neg_one_le_sin a
      constructor <;> nlinarith [hr.1, hr.2]
    have h4 := hC _ h3
    have h5 := Real.sin_sq_le_one a
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (u (r * Real.sin a)), sq_nonneg (Real.sin a)]
  · refine .of_forall fun a _ r hr => ?_
    have h3 := ((h.hasDeriv _ (mul_sin_mem hr.1.le (hr.2.trans h2) a)).comp r
      ((hasDerivAt_id r).mul_const (Real.sin a))).const_mul (Real.sin a)
    refine h3.congr_deriv ?_
    ring

/-- `d/dR (R ∫ sin a U(R sin a) da) = R ∫ u(R sin a) da`. -/
theorem hasDerivAt_mul_integral_U (h : RadialProfile W Lm U u Z) {R : ℝ} (h0 : 0 < R)
    (hR : R < Lm) :
    HasDerivAt (fun R => R * ∫ a in (0 : ℝ)..2 * Real.pi, Real.sin a * U (R * Real.sin a))
      (R * ∫ a in (0 : ℝ)..2 * Real.pi, u (R * Real.sin a)) R := by
  have hu := continuous_u_sin h h0.le hR
  refine ((hasDerivAt_id R).mul (hasDerivAt_integral_U h h0 hR)).congr_deriv ?_
  have c1 : Continuous fun a => Real.cos a ^ 2 * u (R * Real.sin a) :=
    (Real.continuous_cos.pow 2).mul hu
  have c2 : Continuous fun a => Real.sin a ^ 2 * u (R * Real.sin a) :=
    (Real.continuous_sin.pow 2).mul hu
  simp only [id, one_mul]
  rw [integral_sin_mul_U h h0.le hR, ← mul_add,
    ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun a _ => ?_
  simp only [← add_mul, Real.cos_sq_add_sin_sq, one_mul]

/-- `radAction L - L turn L = R ∫ sin a U(R sin a) da`. -/
theorem radAction_sub (h : RadialProfile W Lm U u Z) {L : ℝ} (hL : L ∈ Ioo 0 Lm) :
    radAction Lm u L - L * turn Lm u L =
      rad Lm L * ∫ a in (0 : ℝ)..2 * Real.pi, Real.sin a * U (rad Lm L * Real.sin a) := by
  have hu := continuous_u_sin h (rad_pos hL).le (rad_lt hL)
  rw [integral_sin_mul_U h (rad_pos hL).le (rad_lt hL), radAction, turn,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun a _ => ?_
    linear_combination -u (rad Lm L * Real.sin a) * rad_sq hL -
      rad Lm L ^ 2 * u (rad Lm L * Real.sin a) * Real.sin_sq_add_cos_sq a
  · exact Continuous.intervalIntegrable (Continuous.mul (by fun_prop) hu) _ _
  · exact (continuous_const.mul (continuous_const.mul hu)).intervalIntegrable _ _

/-- `dR/dL = -L/R`. -/
theorem hasDerivAt_rad {L : ℝ} (hL : L ∈ Ioo 0 Lm) :
    HasDerivAt (rad Lm) (-L / rad Lm L) L := by
  have h1 : Lm ^ 2 - L ^ 2 ≠ 0 := by rw [← rad_sq hL]; exact (pow_pos (rad_pos hL) 2).ne'
  have h2 := ((hasDerivAt_pow 2 L).const_sub (Lm ^ 2)).sqrt h1
  refine h2.congr_deriv ?_
  have h3 : √(Lm ^ 2 - L ^ 2) ≠ 0 := (rad_pos hL).ne'
  rw [rad]
  push_cast
  field_simp

end Orbit

open Orbit

/-- **X23.**  `d/dL (radAction L - L turn L) = -turn L` for `0 < L < Lm`. -/
theorem radAction_deriv (h : RadialProfile W Lm U u Z) {L : ℝ} (hL : L ∈ Ioo 0 Lm) :
    HasDerivAt (fun L => radAction Lm u L - L * turn Lm u L) (-turn Lm u L) L := by
  have h1 := (hasDerivAt_mul_integral_U h (rad_pos hL) (rad_lt hL)).comp L (hasDerivAt_rad hL)
  have h2 : (fun L => radAction Lm u L - L * turn Lm u L) =ᶠ[𝓝 L]
      (fun R => R * ∫ a in (0 : ℝ)..2 * Real.pi, Real.sin a * U (R * Real.sin a)) ∘ rad Lm := by
    filter_upwards [Ioo_mem_nhds hL.1 hL.2] with l hl using radAction_sub h hl
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  have h3 := (rad_pos hL).ne'
  rw [turn, intervalIntegral.integral_const_mul]
  field_simp

end NextOrder.Ex
