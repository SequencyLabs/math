module

public import NextOrder.Stub.X8
public import NextOrder.Stub.X9

/-!
# The circles of the fish-eye: period, action and weight (node X31)

`W` has a profile with `Lm = 1` that agrees with the profile `U = artanh`, `u = 1/(1-ζ²)` of the
fish-eye for `-1 < ζ < y₁`, `0 < y₁ ≤ 1`.  Then an orbit on the energy surface with angular momentum
`(1-y₁²)^{1/2} < L < 1` sees only this part of the profile.

* `radial_circles`: the orbit is closed, with the period `π/L³` and the action `2π`.
* `orbitWeight_circles`: if almost no orbit with a smaller angular momentum is closed, then
  `𝒜 = (2π)^{-d} |S^{d-1}||S^{d-2}| (4π/(d+2)) (1 - (1-y₁²)^{(d+2)/2})`.

The three integrals over a radial oscillation are computed with primitives on the whole interval
`[0,2π]`.  With `R² + L² = 1`:

* `∫₀^{2π} da/(1-R² sin²a) = 2π/L`, the primitive is `a - arctan(tan a (1-L)/(1 + L tan² a))`,
  divided by `L`;
* `∫₀^{2π} da/(1-R sin a)² = 2π/L³`, because `L²/(1-R sin a)²` and `1/(1-R sin a)` differ by the
  derivative of `R cos a/(1-R sin a)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open Kinetic (Pos)
open scoped InnerProductSpace ContDiff ENNReal

namespace NextOrder.Ex

variable {d : ℕ} {W : Pos d → ℝ} {U u Z : ℝ → ℝ} {y₁ : ℝ}

namespace Circ

/-! ### Three integrals -/

section integrals

variable {R L : ℝ}

theorem one_sub_mul_sin_pos (hR : |R| < 1) (a : ℝ) : 0 < 1 - R * Real.sin a := by
  have h1 : |R * Real.sin a| ≤ |R| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one a)
  linarith [(abs_le.1 h1).2]

/-- The primitive of `L/(1-R² sin²a)`: it is `arctan(L tan a)`, written without poles. -/
def primAngle (L a : ℝ) : ℝ :=
  a - Real.arctan ((1 - L) * (Real.sin a * Real.cos a) /
    (Real.cos a ^ 2 + L * Real.sin a ^ 2))

theorem one_sub_sq_eq (hRL : R ^ 2 + L ^ 2 = 1) (a : ℝ) :
    1 - (R * Real.sin a) ^ 2 = Real.cos a ^ 2 + L ^ 2 * Real.sin a ^ 2 := by
  linear_combination -Real.sin_sq_add_cos_sq a - Real.sin a ^ 2 * hRL

theorem cos_sq_add_pos {c : ℝ} (hc : 0 < c) (a : ℝ) :
    0 < Real.cos a ^ 2 + c * Real.sin a ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq a
  rcases eq_or_ne (Real.sin a) 0 with h | h
  · rw [h] at hsc ⊢; nlinarith
  · positivity

theorem hasDerivAt_primAngle (hL : 0 < L) (hRL : R ^ 2 + L ^ 2 = 1) (a : ℝ) :
    HasDerivAt (primAngle L) (L * (1 / (1 - (R * Real.sin a) ^ 2))) a := by
  have hsc := Real.sin_sq_add_cos_sq a
  have hD := cos_sq_add_pos hL a
  have hE := cos_sq_add_pos (pow_pos hL 2) a
  have h1 := Real.hasDerivAt_sin a
  have h2 := Real.hasDerivAt_cos a
  have h3 := ((h1.mul h2).const_mul (1 - L)).div
    ((h2.pow 2).add ((h1.pow 2).const_mul L)) hD.ne'
  refine ((hasDerivAt_id a).sub h3.arctan).congr_deriv ?_
  rw [one_sub_sq_eq hRL]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.div_apply]
  set s := Real.sin a with hs
  set c := Real.cos a with hc
  have key : 1 + ((1 - L) * (s * c) / (c ^ 2 + L * s ^ 2)) ^ 2 =
      (c ^ 2 + L ^ 2 * s ^ 2) / (c ^ 2 + L * s ^ 2) ^ 2 := by
    field_simp
    linear_combination (c ^ 2 + L ^ 2 * s ^ 2) * hsc
  rw [key]
  field_simp
  push_cast
  linear_combination (L * (s ^ 2 + c ^ 2 + 1) - c ^ 2 - L ^ 2 * s ^ 2) * hsc

theorem primAngle_two_pi : primAngle L (2 * Real.pi) - primAngle L 0 = 2 * Real.pi := by
  simp [primAngle]

theorem continuous_div_sq (hR : |R| < 1) :
    Continuous fun a => 1 / (1 - (R * Real.sin a) ^ 2) := by
  refine continuous_const.div (by fun_prop) fun a => ?_
  have h1 := one_sub_mul_sin_pos hR a
  have h2 := one_sub_mul_sin_pos (R := -R) (by rwa [abs_neg]) a
  rw [show 1 - (R * Real.sin a) ^ 2 = (1 - R * Real.sin a) * (1 - -R * Real.sin a) by ring]
  exact (mul_pos h1 h2).ne'

/-- `∫₀^{2π} L da/(1-R² sin²a) = 2π`. -/
theorem integral_angle (hR : |R| < 1) (hL : 0 < L) (hRL : R ^ 2 + L ^ 2 = 1) :
    ∫ a in (0 : ℝ)..2 * Real.pi, L * (1 / (1 - (R * Real.sin a) ^ 2)) = 2 * Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hasDerivAt_primAngle hL hRL a)
    ((continuous_const.mul (continuous_div_sq hR)).intervalIntegrable _ _), primAngle_two_pi]

/-- The primitive of `L³/(1-R sin a)²`. -/
theorem hasDerivAt_primTime (hR : |R| < 1) (hL : 0 < L) (hRL : R ^ 2 + L ^ 2 = 1) (a : ℝ) :
    HasDerivAt (fun a => primAngle L a - Real.arctan (R * Real.cos a / L) -
      L * (R * Real.cos a / (1 - R * Real.sin a)))
      (L ^ 3 * (1 / (1 - R * Real.sin a) ^ 2)) a := by
  have hsc := Real.sin_sq_add_cos_sq a
  have h0 := one_sub_mul_sin_pos hR a
  have h0' := one_sub_mul_sin_pos (R := -R) (by rwa [abs_neg]) a
  have h1 := Real.hasDerivAt_sin a
  have h2 := Real.hasDerivAt_cos a
  have h3 := (h2.const_mul R).div_const L
  have h4 := (h2.const_mul R).div ((h1.const_mul R).const_sub 1) h0.ne'
  refine (((hasDerivAt_primAngle hL hRL a).sub h3.arctan).sub (h4.const_mul L)).congr_deriv ?_
  set s := Real.sin a with hs
  set c := Real.cos a with hc
  have e1 : 1 - (R * s) ^ 2 = (1 - R * s) * (1 - -R * s) := by ring
  have key : 1 + (R * c / L) ^ 2 = (1 - R * s) * (1 - -R * s) / L ^ 2 := by
    field_simp
    linear_combination R ^ 2 * hsc + hRL
  rw [key, e1]
  have h5 : 1 - -(R * s) ≠ 0 := by
    have : 0 < 1 - -(R * s) := by linarith
    exact this.ne'
  field_simp
  linear_combination -R ^ 2 * hsc - hRL

/-- `∫₀^{2π} L³ da/(1-R sin a)² = 2π`. -/
theorem integral_time (hR : |R| < 1) (hL : 0 < L) (hRL : R ^ 2 + L ^ 2 = 1) :
    ∫ a in (0 : ℝ)..2 * Real.pi, L ^ 3 * (1 / (1 - R * Real.sin a) ^ 2) = 2 * Real.pi := by
  have h1 : Continuous fun a => L ^ 3 * (1 / (1 - R * Real.sin a) ^ 2) :=
    continuous_const.mul (continuous_const.div (by fun_prop) fun a =>
      (pow_pos (one_sub_mul_sin_pos hR a) 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hasDerivAt_primTime hR hL hRL a)
    (h1.intervalIntegrable _ _)]
  simp [primAngle]

end integrals

/-! ### The angle, the time and the action of one radial oscillation -/

section profile

variable {L : ℝ}

theorem mem_Ioo_zero (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) : L ∈ Ioo 0 1 :=
  ⟨(Real.sqrt_nonneg _).trans_lt hL.1, hL.2⟩

/-- `L > (1-y₁²)^{1/2}` implies `R < y₁`. -/
theorem rad_lt (hy : 0 < y₁) (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) : rad 1 L < y₁ := by
  have h1 := (Real.sqrt_lt' (mem_Ioo_zero hL).1).1 hL.1
  rw [rad, Real.sqrt_lt' hy]
  linarith

/-- `R sin a` stays in the part of the profile that is known. -/
theorem mul_sin_mem (hy : y₁ ∈ Ioc 0 1) (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) (a : ℝ) :
    rad 1 L * Real.sin a ∈ Ioo (-1) y₁ := by
  have h0 := Orbit.rad_pos (mem_Ioo_zero hL)
  have h1 := rad_lt hy.1 hL
  have h2 := hy.2
  have := Real.sin_le_one a; have := Real.neg_one_le_sin a
  constructor <;> nlinarith

theorem abs_rad_lt (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) : |rad 1 L| < 1 := by
  rw [abs_of_pos (Orbit.rad_pos (mem_Ioo_zero hL))]
  exact Orbit.rad_lt (mem_Ioo_zero hL)

theorem rad_sq_add (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) : rad 1 L ^ 2 + L ^ 2 = 1 := by
  rw [Orbit.rad_sq (mem_Ioo_zero hL)]; ring

/-- The angle of a radial oscillation is `2π`. -/
theorem turn_eq (hy : y₁ ∈ Ioc 0 1) (hu : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2))
    (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) : turn 1 u L = 2 * Real.pi := by
  rw [← integral_angle (abs_rad_lt hL) (mem_Ioo_zero hL).1 (rad_sq_add hL)]
  exact intervalIntegral.integral_congr fun a _ => by
    simp only [hu _ (mul_sin_mem hy hL a)]

/-- The action of a radial oscillation is `2π`. -/
theorem radAction_eq (hy : y₁ ∈ Ioc 0 1) (hu : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2))
    (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) : radAction 1 u L = 2 * Real.pi := by
  have h1 : radAction 1 u L = ∫ _a in (0 : ℝ)..2 * Real.pi, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun a _ => ?_
    have h2 := mul_sin_mem hy hL a
    have h3 : 0 < 1 - (rad 1 L * Real.sin a) ^ 2 := by nlinarith [h2.1, h2.2, hy.2]
    simp only [hu _ h2, one_pow]
    rw [mul_one_div, div_self h3.ne']
  rw [h1]; simp

theorem exp_two_mul_artanh {ζ : ℝ} (hζ : ζ ∈ Ioo (-1) 1) :
    Real.exp (2 * Real.artanh ζ) = (1 + ζ) / (1 - ζ) := by
  have h1 : 0 ≤ (1 + ζ) / (1 - ζ) := div_nonneg (by linarith [hζ.1]) (by linarith [hζ.2])
  rw [two_mul, Real.exp_add, Real.exp_artanh hζ, Real.mul_self_sqrt h1]

/-- The time of a radial oscillation is `π/L³`. -/
theorem radPeriod_eq (hy : y₁ ∈ Ioc 0 1)
    (hu : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2) ∧ U ζ = Real.artanh ζ)
    (hL : L ∈ Ioo √(1 - y₁ ^ 2) 1) : radPeriod 1 U u L = Real.pi / L ^ 3 := by
  have hL0 := (mem_Ioo_zero hL).1
  have h1 := integral_time (abs_rad_lt hL) hL0 (rad_sq_add hL)
  have h2 : radPeriod 1 U u L = ∫ a in (0 : ℝ)..2 * Real.pi,
      (1 / (2 * L ^ 3)) * (L ^ 3 * (1 / (1 - rad 1 L * Real.sin a) ^ 2)) := by
    refine intervalIntegral.integral_congr fun a _ => ?_
    have h2 := mul_sin_mem hy hL a
    have h3 : 0 < 1 - rad 1 L * Real.sin a := by linarith [h2.2, hy.2]
    have h4 : 0 < 1 + rad 1 L * Real.sin a := by linarith [h2.1]
    simp only [hu _ h2]
    rw [exp_two_mul_artanh ⟨h2.1, h2.2.trans_le hy.2⟩, show 1 - (rad 1 L * Real.sin a) ^ 2 =
      (1 - rad 1 L * Real.sin a) * (1 + rad 1 L * Real.sin a) by ring]
    field_simp
  rw [h2, intervalIntegral.integral_const_mul, h1]
  field_simp

end profile

end Circ

open Circ

/-- **X31 (1).**  The orbits that see only the profile of the fish-eye are closed, with the period
`π/L³` and the action `2π`. -/
theorem radial_circles (hW : IsPotential W) (h : RadialProfile W 1 U u Z) (hy : y₁ ∈ Ioc 0 1)
    (hu : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2) ∧ U ζ = Real.artanh ζ) {z : Phase d}
    (hz : z ∈ shell W) (hL : angMom z ∈ Ioo √(1 - y₁ ^ 2) 1) : z ∈ closedPts W ∧
      period W z = Real.pi / angMom z ^ 3 ∧ action W z = 2 * Real.pi := by
  have hu' : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2) := fun ζ hζ => (hu ζ hζ).1
  have h1 := radial_closed hW h hz (mem_Ioo_zero hL) one_pos (Nat.coprime_one_left 1)
    (by rw [turn_eq hy hu' hL]; simp)
  rwa [Nat.cast_one, one_mul, one_mul, radPeriod_eq hy hu hL, radAction_eq hy hu' hL] at h1

/-- **X31 (2).**  The weight of the closed orbits, if only the circles with
`L > (1-y₁²)^{1/2}` are closed. -/
theorem orbitWeight_circles (hd : 2 ≤ d) (hW : IsPotential W) (h : RadialProfile W 1 U u Z)
    (hy : y₁ ∈ Ioc 0 1)
    (hu : ∀ ζ ∈ Ioo (-1) y₁, u ζ = 1 / (1 - ζ ^ 2) ∧ U ζ = Real.artanh ζ)
    (hn : ∀ᵐ z ∂liouvilleOn W univ, angMom z < √(1 - y₁ ^ 2) → z ∉ closedPts W) :
    orbitWeight .whole W = cPi d * sphC d * (4 * Real.pi / (d + 2)) *
      (1 - √(1 - y₁ ^ 2) ^ (d + 2)) := by
  set L₁ := √(1 - y₁ ^ 2) with hL₁
  have hL₁0 : 0 ≤ L₁ := Real.sqrt_nonneg _
  have hL₁1 : L₁ < 1 := by
    rw [hL₁, Real.sqrt_lt' one_pos]; nlinarith [pow_pos hy.1 2]
  let f : ℝ → ℝ≥0∞ := (Ioo L₁ 1).indicator fun L => ENNReal.ofReal (4 * L ^ 6)
  have hf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioo
  -- the integrand as a function of the angular momentum
  have h1 : ∫⁻ z in closedPts W, ENNReal.ofReal (frequency W z ^ 2) ∂liouville .whole W =
      ∫⁻ z, f (angMom z) ∂liouvilleOn W univ := by
    rw [← lintegral_indicator (Dyn.measurableSet_closedPts hW)]
    refine lintegral_congr_ae ?_
    have h2 : ∀ᵐ L : ℝ, L ∈ Ioo 0 1 → L ≠ L₁ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) L₁)]
        with L hL _ h0
      exact hL h0
    filter_upwards [ae_angMom hd hW h h2, hn, Dyn.ae_mem_shell hW.smooth.continuous hW.pos univ]
      with z hz hz1 hz2
    rcases lt_or_gt_of_ne hz.2 with h3 | h3
    · have h4 : angMom z ∉ Ioo L₁ 1 := fun h4 => lt_asymm h3 h4.1
      rw [indicator_of_notMem (hz1 h3)]
      exact (indicator_of_notMem h4 _).symm
    · have h4 : angMom z ∈ Ioo L₁ 1 := ⟨h3, hz.1.2⟩
      obtain ⟨h5, h6, -⟩ := radial_circles hW h hy hu hz2 h4
      rw [indicator_of_mem h5]
      simp only [f]
      rw [indicator_of_mem h4, frequency, h6]
      have := hz.1.1
      congr 1
      field_simp
      ring
  -- the integral over `L`
  have h2 : ∫⁻ L in Ioo 0 1, f L * ENNReal.ofReal (L ^ (d - 2) * radPeriod 1 U u L) =
      ENNReal.ofReal (4 * Real.pi / (d + 2) * (1 - L₁ ^ (d + 2))) := by
    have h3 : ∫⁻ L in Ioo 0 1, f L * ENNReal.ofReal (L ^ (d - 2) * radPeriod 1 U u L) =
        ∫⁻ L in Ioo L₁ 1, ENNReal.ofReal (4 * Real.pi * L ^ (d + 1)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun L => ?_
      by_cases hL : L ∈ Ioo L₁ 1
      · have hL0 : L ∈ Ioo 0 1 := ⟨hL₁0.trans_lt hL.1, hL.2⟩
        have hL' := hL0.1
        rw [indicator_of_mem hL, indicator_of_mem hL0]
        simp only [f]
        rw [indicator_of_mem hL, radPeriod_eq hy hu hL, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
        rw [Nat.add_sub_cancel_left]
        field_simp
        ring
      · rw [indicator_of_notMem hL]
        by_cases hL0 : L ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hL0]
          simp only [f]
          rw [indicator_of_notMem hL, zero_mul]
        · rw [indicator_of_notMem hL0]
    rw [h3, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL₁1.le,
        intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      rw [one_pow]
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun L hL => ?_)
      have := hL₁0.trans_lt hL.1
      positivity
  have h3 : 0 ≤ cPi d := by unfold cPi; positivity
  have h4 : 0 ≤ sphC d := by unfold sphC; positivity
  have h5 : 0 ≤ 1 - L₁ ^ (d + 2) := sub_nonneg.2 (pow_le_one₀ hL₁0 hL₁1.le)
  rw [orbitWeight, orbitWeightE, h1, lintegral_angMom hd hW h hf, h2,
    ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul h3, ENNReal.toReal_ofReal (by positivity)]
  ring

end NextOrder.Ex
