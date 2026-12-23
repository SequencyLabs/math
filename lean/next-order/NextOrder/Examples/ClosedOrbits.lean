module

public import NextOrder.Examples.Curve

/-!
# Radial potentials: closed orbits, period and action

`W` is radial with a profile, `z` a point of the energy surface with angular momentum `L` in
`(0, Lm)` (EXAMPLES, X22).  The radial motion has the period `radPeriod L`, and in this time the
position turns by the angle `turn L`.

* `Orbit.flow_eq_self_iff_turn`: `Φ^t z = z` if and only if `t = j radPeriod L` for an integer `j`
  with `j turn L ∈ 2πℤ`.
* `radial_not_closed`: the orbit is not closed if `turn L ∉ 2πℚ`.
* `radial_closed`: if `turn L = 2π m/n` in lowest terms, then the orbit is closed, with the period
  `n radPeriod L` and the action `n radAction L`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open Kinetic (Pos)
open scoped InnerProductSpace ContDiff

namespace NextOrder.Ex

variable {d : ℕ} {W : Pos d → ℝ} {Lm : ℝ} {U u Z : ℝ → ℝ}

namespace Orbit

/-! ### Integrals of functions of `sin` over periods -/

theorem periodic_sin_comp {E : Type*} (F : ℝ → E) :
    Function.Periodic (fun a => F (Real.sin a)) (2 * Real.pi) := fun a => by
  simp only [Real.sin_add_two_pi]

/-- The integral over `j` periods. -/
theorem integral_periods {F : ℝ → ℝ} (hF : Continuous fun a => F (Real.sin a)) (α₀ : ℝ) (j : ℤ) :
    ∫ a in α₀..α₀ + 2 * Real.pi * j, F (Real.sin a) =
      j * ∫ a in (0 : ℝ)..2 * Real.pi, F (Real.sin a) := by
  have h1 := (periodic_sin_comp F).intervalIntegral_add_zsmul_eq j α₀
    fun _ _ => hF.intervalIntegrable _ _
  rw [(periodic_sin_comp F).intervalIntegral_add_eq α₀ 0, zero_add, zsmul_eq_mul,
    zsmul_eq_mul] at h1
  rw [← h1, mul_comm (2 * Real.pi)]

/-- The primitive of a positive continuous periodic function takes every value. -/
theorem surjective_primitive {F : ℝ → ℝ} (hF : Continuous fun a => F (Real.sin a))
    (hp : ∀ a, 0 < F (Real.sin a)) (α₀ t : ℝ) : ∃ α, ∫ a in α₀..α, F (Real.sin a) = t := by
  set P := ∫ a in (0 : ℝ)..2 * Real.pi, F (Real.sin a) with hP
  have hP0 : 0 < P := intervalIntegral.intervalIntegral_pos_of_pos (hF.intervalIntegrable _ _) hp
    Real.two_pi_pos
  have hc : Continuous fun α => ∫ a in α₀..α, F (Real.sin a) :=
    intervalIntegral.continuous_primitive (fun _ _ => hF.intervalIntegrable _ _) α₀
  obtain ⟨j, hj⟩ := exists_int_gt (t / P)
  obtain ⟨k, hk⟩ := exists_int_lt (t / P)
  rw [div_lt_iff₀ hP0] at hj
  rw [lt_div_iff₀ hP0] at hk
  refine mem_range_of_exists_le_of_exists_ge hc ⟨α₀ + 2 * Real.pi * k, ?_⟩
    ⟨α₀ + 2 * Real.pi * j, ?_⟩
  · rw [integral_periods hF]; exact hk.le
  · rw [integral_periods hF]; exact hj.le

/-! ### The profile functions along a radial oscillation -/

section

variable {L : ℝ}

theorem speed_pos (h : RadialProfile W Lm U u Z) (hL : L ∈ Ioo 0 Lm) (a : ℝ) :
    0 < 1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin a)) * u (rad Lm L * Real.sin a) := by
  have := h.u_pos _ (mul_sin_mem (rad_pos hL).le (rad_lt hL) a)
  positivity

theorem radPeriod_pos (h : RadialProfile W Lm U u Z) (hL : L ∈ Ioo 0 Lm) :
    0 < radPeriod Lm U u L :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_speed h (rad_pos hL).le (rad_lt hL)).intervalIntegrable _ _) (speed_pos h hL)
    Real.two_pi_pos

/-- The time of `j` radial oscillations. -/
theorem time_periods (h : RadialProfile W Lm U u Z) (hL : L ∈ Ioo 0 Lm) (α₀ : ℝ) (j : ℤ) :
    ∫ a in α₀..α₀ + 2 * Real.pi * j,
      1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin a)) * u (rad Lm L * Real.sin a) =
        j * radPeriod Lm U u L :=
  integral_periods (F := fun s => 1 / 2 * Real.exp (2 * U (rad Lm L * s)) * u (rad Lm L * s))
    (continuous_speed h (rad_pos hL).le (rad_lt hL)) α₀ j

/-- The angle of `j` radial oscillations. -/
theorem angle_periods (h : RadialProfile W Lm U u Z) (hL : L ∈ Ioo 0 Lm) (α₀ : ℝ) (j : ℤ) :
    ∫ a in α₀..α₀ + 2 * Real.pi * j, L * u (rad Lm L * Real.sin a) = j * turn Lm u L :=
  integral_periods (F := fun s => L * u (rad Lm L * s))
    (continuous_const.mul (continuous_u_sin h (rad_pos hL).le (rad_lt hL))) α₀ j

theorem surjective_time (h : RadialProfile W Lm U u Z) (hL : L ∈ Ioo 0 Lm) (α₀ t : ℝ) :
    ∃ α, ∫ a in α₀..α,
      1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin a)) * u (rad Lm L * Real.sin a) = t :=
  surjective_primitive (F := fun s => 1 / 2 * Real.exp (2 * U (rad Lm L * s)) * u (rad Lm L * s))
    (continuous_speed h (rad_pos hL).le (rad_lt hL)) (speed_pos h hL) α₀ t

/-- The curve returns to its initial point exactly after `j` radial oscillations with
`j turn L ∈ 2πℤ`. -/
theorem curve_eq_iff (h : RadialProfile W Lm U u Z) (hL : L ∈ Ioo 0 Lm) {e f : Pos d}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (α₀ α : ℝ) :
    curve U u L (rad Lm L) α₀ e f α = curve U u L (rad Lm L) α₀ e f α₀ ↔
      ∃ j : ℤ, α = α₀ + 2 * Real.pi * j ∧ ∃ k : ℤ, j * turn Lm u L = 2 * Real.pi * k := by
  have hR := rad_pos hL
  have hmem := mul_sin_mem hR.le (rad_lt hL)
  constructor
  · intro heq
    have h1 := norm_curve_fst (U := U) (u := u) he hf hef L (rad Lm L) α₀ α
    have h2 := inner_curve (U := U) (u := u) he hf hef L (rad Lm L) α₀ α
    rw [heq, norm_curve_fst he hf hef] at h1
    rw [heq, inner_curve he hf hef] at h2
    have h3 : Real.sin α = Real.sin α₀ := mul_left_cancel₀ hR.ne'
      ((strictMonoOn h).injOn (hmem α) (hmem α₀) (Real.exp_injective h1.symm))
    have h4 : Real.cos α = Real.cos α₀ := mul_left_cancel₀ hR.ne' h2.symm
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h4 h3)
    have hα : α = α₀ + 2 * Real.pi * j := by linarith
    refine ⟨j, hα, ?_⟩
    have h5 := congrArg Prod.fst heq
    rw [curve_self] at h5
    simp only [curve, h3] at h5
    have h6 := smul_right_injective (Pos d) (Real.exp_pos (U (rad Lm L * Real.sin α₀))).ne' h5
    rw [hα, angle_periods h hL] at h6
    have h7 := congrArg (fun x => ⟪e, x⟫_ℝ) h6
    simp only [inner_add_right, inner_smul_right, hef, real_inner_self_eq_norm_sq, he] at h7
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 (by linarith : Real.cos (j * turn Lm u L) = 1)
    exact ⟨k, by rw [← hk]; ring⟩
  · rintro ⟨j, rfl, k, hk⟩
    have h1 : Real.sin (α₀ + 2 * Real.pi * j) = Real.sin α₀ := by
      rw [mul_comm]; exact Real.sin_add_int_mul_two_pi _ _
    have h2 : Real.cos (α₀ + 2 * Real.pi * j) = Real.cos α₀ := by
      rw [mul_comm]; exact Real.cos_add_int_mul_two_pi _ _
    have h3 : Real.sin (j * turn Lm u L) = 0 := by
      rw [hk, mul_comm]; simpa using Real.sin_add_int_mul_two_pi 0 k
    have h4 : Real.cos (j * turn Lm u L) = 1 := by
      rw [hk, mul_comm]; exact Real.cos_int_mul_two_pi k
    rw [curve_self]
    simp only [curve, angle_periods h hL, h1, h2, h3, h4]
    simp

end

/-- **X22.**  The return times: `Φ^t z = z` if and only if `t = j radPeriod L` with `j ∈ ℤ` and
`j turn L ∈ 2πℤ`. -/
theorem flow_eq_self_iff_turn (hW : IsPotential W) (h : RadialProfile W Lm U u Z) {z : Phase d}
    (hz : z ∈ shell W) (hL : angMom z ∈ Ioo 0 Lm) (t : ℝ) : flow W t z = z ↔
      ∃ j : ℤ, t = j * radPeriod Lm U u (angMom z) ∧
        ∃ k : ℤ, j * turn Lm u (angMom z) = 2 * Real.pi * k := by
  obtain ⟨α₀, e, f, he, hf, hef, h0⟩ := exists_curve_eq h hz hL
  have h1 := flow_curve hW h hL he hf hef α₀
  rw [h0] at h1
  constructor
  · intro ht
    obtain ⟨α, rfl⟩ := surjective_time h hL α₀ t
    rw [h1] at ht
    obtain ⟨j, rfl, k, hk⟩ := (curve_eq_iff h hL he hf hef α₀ α).1 (ht.trans h0.symm)
    exact ⟨j, time_periods h hL α₀ j, k, hk⟩
  · rintro ⟨j, rfl, k, hk⟩
    rw [← time_periods h hL α₀ j, h1,
      (curve_eq_iff h hL he hf hef α₀ _).2 ⟨j, rfl, k, hk⟩, h0]

/-- The integral `∫ 2W dt` over `j` radial oscillations. -/
theorem integral_potential_flow (hW : IsPotential W) (h : RadialProfile W Lm U u Z) {z : Phase d}
    (hz : z ∈ shell W) (hL : angMom z ∈ Ioo 0 Lm) (j : ℤ) :
    ∫ t in (0 : ℝ)..j * radPeriod Lm U u (angMom z), 2 * W (flow W t z).1 =
      j * radAction Lm u (angMom z) := by
  obtain ⟨α₀, e, f, he, hf, hef, h0⟩ := exists_curve_eq h hz hL
  have h1 := flow_curve hW h hL he hf hef α₀
  rw [h0] at h1
  set L := angMom z with hLdef
  have hs := continuous_speed h (rad_pos hL).le (rad_lt hL)
  have hu := continuous_u_sin h (rad_pos hL).le (rad_lt hL)
  set T : ℝ → ℝ := fun α => ∫ a in α₀..α,
    1 / 2 * Real.exp (2 * U (rad Lm L * Real.sin a)) * u (rad Lm L * Real.sin a) with hT
  have hcont : Continuous fun t => 2 * W (flow W t z).1 := by
    have h2 := (toDyn hW).continuous
    have h3 := Dyn.continuous_flow_left (toDyn hW) z
    fun_prop
  have h2 := intervalIntegral.integral_comp_mul_deriv (a := α₀) (b := α₀ + 2 * Real.pi * j)
    (f := T) (fun α _ => intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable _ _)
      hs.stronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt) hs.continuousOn hcont
  have h3 : T α₀ = 0 := intervalIntegral.integral_same
  have h4 : T (α₀ + 2 * Real.pi * j) = j * radPeriod Lm U u L := time_periods h hL α₀ j
  rw [h3, h4] at h2
  rw [← h2]
  have h5 : Continuous fun a =>
      (Lm ^ 2 - (rad Lm L * Real.sin a) ^ 2) * u (rad Lm L * Real.sin a) :=
    Continuous.mul (by fun_prop) hu
  have h6 := integral_periods
    (F := fun s => (Lm ^ 2 - (rad Lm L * s) ^ 2) * u (rad Lm L * s)) h5 α₀ j
  rw [radAction, ← h6]
  refine intervalIntegral.integral_congr fun α _ => ?_
  have h7 := potential_curve h hL he hf hef α₀ α
  rw [← h1 α] at h7
  simp only [Function.comp_apply, ← h7]
  ring

end Orbit

open Orbit

/-- **X22 (1).**  If the angle of a radial oscillation is not a rational multiple of `2π`, then the
orbit is not closed. -/
theorem radial_not_closed (hW : IsPotential W) (h : RadialProfile W Lm U u Z) {z : Phase d}
    (hz : z ∈ shell W) (hL : angMom z ∈ Ioo 0 Lm)
    (hq : ∀ q : ℚ, turn Lm u (angMom z) ≠ 2 * Real.pi * q) : z ∉ closedPts W := by
  rintro ⟨-, t, ht, h1⟩
  obtain ⟨j, rfl, k, hk⟩ := (flow_eq_self_iff_turn hW h hz hL t).1 h1
  have hj : (j : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at ht
    exact lt_irrefl _ ht
  refine hq (k / j) ?_
  push_cast
  field_simp
  linarith

/-- **X22 (2).**  If the angle of a radial oscillation is `2π m/n` in lowest terms, then the orbit
is closed after `n` radial oscillations. -/
theorem radial_closed (hW : IsPotential W) (h : RadialProfile W Lm U u Z) {z : Phase d}
    (hz : z ∈ shell W) (hL : angMom z ∈ Ioo 0 Lm) {m n : ℕ} (hn : 0 < n) (hmn : m.Coprime n)
    (hq : turn Lm u (angMom z) = 2 * Real.pi * m / n) : z ∈ closedPts W ∧
      period W z = n * radPeriod Lm U u (angMom z) ∧
        action W z = n * radAction Lm u (angMom z) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := radPeriod_pos h hL
  have h1 : flow W (n * radPeriod Lm U u (angMom z)) z = z := by
    refine (flow_eq_self_iff_turn hW h hz hL _).2 ⟨n, by push_cast; rfl, m, ?_⟩
    rw [hq]; push_cast; field_simp
  have h2 : period W z = n * radPeriod Lm U u (angMom z) := by
    refine IsLeast.csInf_eq ⟨⟨by positivity, h1⟩, ?_⟩
    rintro t ⟨ht, h3⟩
    obtain ⟨j, rfl, k, hk⟩ := (flow_eq_self_iff_turn hW h hz hL t).1 h3
    have hj : 0 < j := by
      have := pos_of_mul_pos_left ht hP.le
      exact_mod_cast this
    have h4 : j * (m : ℤ) = k * n := by
      have : (j : ℝ) * m = k * n := by
        rw [hq] at hk
        field_simp at hk
        linarith
      exact_mod_cast this
    have h5 : (n : ℤ) ∣ j :=
      (Nat.isCoprime_iff_coprime.2 hmn).symm.dvd_of_dvd_mul_right ⟨k, by rw [h4, mul_comm]⟩
    have h6 : (n : ℝ) ≤ j := by exact_mod_cast Int.le_of_dvd hj h5
    gcongr
  refine ⟨⟨hz, _, by positivity, h1⟩, h2, ?_⟩
  rw [action, h2]
  exact_mod_cast integral_potential_flow hW h hz hL n

end NextOrder.Ex
