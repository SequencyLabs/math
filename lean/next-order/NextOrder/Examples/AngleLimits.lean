module

public import NextOrder.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuity and limits of the angle (node X25)

For a radial potential with the profile `u` the angle of one radial oscillation is
`turn L = ∫₀^{2π} L u(R sin a) da`, `R = (Lm² - L²)^{1/2}`.

* `continuousOn_turn`, `tendsto_turn_max`: the function `R ↦ ∫₀^{2π} u(R sin a) da` is continuous on
  `(-Lm,Lm)` (`Angle.continuousOn_mean`).
* `tendsto_turn_zero`: with `q(ζ) = (Lm² - ζ²) u(ζ)/Lm` and the substitution `tan a = Lm t/L`,
  `∫_{-π/2}^{π/2} L u(R sin a) da = ∫ q(R sin a(L,t)) dt/(1+t²)` (`Angle.half_eq`).  For `L → 0`
  the argument of `q` tends to `Lm` for `t > 0` and to `-Lm` for `t < 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)

namespace NextOrder.Ex

variable {d : ℕ} {W : Pos d → ℝ} {Lm : ℝ} {U u Z : ℝ → ℝ}

namespace Angle

theorem abs_mul_sin_le (R a : ℝ) : |R * Real.sin a| ≤ |R| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one a)

theorem rad_lt {L : ℝ} (hLm : 0 < Lm) (hL : 0 < L) : rad Lm L < Lm := by
  unfold rad
  rw [Real.sqrt_lt' hLm]
  have := pow_pos hL 2
  linarith

theorem abs_rad_lt {L : ℝ} (hLm : 0 < Lm) (hL : 0 < L) : |rad Lm L| < Lm := by
  rw [abs_of_nonneg (show 0 ≤ rad Lm L from Real.sqrt_nonneg _)]
  exact rad_lt hLm hL

theorem mul_sin_mem {R : ℝ} (hR : |R| < Lm) (a : ℝ) : R * Real.sin a ∈ Ioo (-Lm) Lm :=
  abs_lt.1 ((abs_mul_sin_le R a).trans_lt hR)

/-- `R ↦ ∫₀^{2π} u(R sin a) da` is continuous on `(-Lm,Lm)`. -/
theorem continuousOn_mean (hu : ContinuousOn u (Ioo (-Lm) Lm)) :
    ContinuousOn (fun R => ∫ a in (0 : ℝ)..2 * Real.pi, u (R * Real.sin a)) (Ioo (-Lm) Lm) := by
  intro R₀ hR₀
  obtain ⟨c, hc, hcLm⟩ := exists_between (abs_lt.2 hR₀)
  have hc0 : -c ≤ c := by linarith [abs_nonneg R₀]
  have hsub : Icc (-c) c ⊆ Ioo (-Lm) Lm := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let g : ℝ → ℝ := IccExtend hc0 ((Icc (-c) c).domRestrict u)
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.1 (hu.mono hsub)).Icc_extend'
  have h1 : Continuous fun R => ∫ a in (0 : ℝ)..2 * Real.pi, g (R * Real.sin a) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  refine (h1.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [(continuous_abs.tendsto R₀).eventually (Iio_mem_nhds hc)] with R hR
  refine intervalIntegral.integral_congr fun a _ => ?_
  exact IccExtend_of_mem hc0 _ (abs_le.1 ((abs_mul_sin_le R a).trans (le_of_lt hR)))

theorem turn_eq (L : ℝ) :
    turn Lm u L = L * ∫ a in (0 : ℝ)..2 * Real.pi, u (rad Lm L * Real.sin a) :=
  intervalIntegral.integral_const_mul _ _

theorem continuous_rad : Continuous (rad Lm) := by unfold rad; fun_prop

theorem continuousOn_turn_Ioi (h : RadialProfile W Lm U u Z) :
    ContinuousOn (turn Lm u) (Ioi 0) := by
  have h1 : ContinuousOn (fun L => ∫ a in (0 : ℝ)..2 * Real.pi, u (rad Lm L * Real.sin a))
      (Ioi 0) :=
    (continuousOn_mean h.u_cont).comp continuous_rad.continuousOn
      fun L hL => abs_lt.1 (abs_rad_lt h.Lm_pos hL)
  exact (continuousOn_id.mul h1).congr fun L _ => turn_eq L

/-- `sin a = sin (π - a)`: the integral over a period is twice the integral over
`(-π/2,π/2)`. -/
theorem integral_sin_eq_two_mul {g : ℝ → ℝ} (hg : Continuous fun a => g (Real.sin a)) :
    ∫ a in (0 : ℝ)..2 * Real.pi, g (Real.sin a) =
      2 * ∫ a in -(Real.pi / 2)..Real.pi / 2, g (Real.sin a) := by
  have hp : Function.Periodic (fun a => g (Real.sin a)) (2 * Real.pi) := fun a => by
    simp only [Real.sin_add_two_pi]
  have h1 := hp.intervalIntegral_add_eq 0 (-(Real.pi / 2))
  rw [zero_add] at h1
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have h2 := intervalIntegral.integral_comp_sub_left (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun a => g (Real.sin a)) Real.pi
  simp only [Real.sin_pi_sub] at h2
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    show Real.pi - -(Real.pi / 2) = -(Real.pi / 2) + 2 * Real.pi by ring] at h2
  rw [← h2]
  ring

/-! ## The limit `L → 0` -/

/-- The substitution `tan a = Lm t / L`. -/
theorem half_eq {L : ℝ} (hLm : 0 < Lm) (hL : L ∈ Ioo 0 Lm) (u : ℝ → ℝ) :
    ∫ a in -(Real.pi / 2)..Real.pi / 2, L * u (rad Lm L * Real.sin a) =
      ∫ t : ℝ, (1 + t ^ 2)⁻¹ *
        ((Lm ^ 2 - (rad Lm L * Real.sin (Real.arctan (Lm / L * t))) ^ 2) *
          u (rad Lm L * Real.sin (Real.arctan (Lm / L * t))) / Lm) := by
  have hL0 := hL.1
  have hc : 0 < Lm / L := div_pos hLm hL0
  let f : ℝ → ℝ := fun t => Real.arctan (Lm / L * t)
  have hd (t : ℝ) : HasDerivAt f (1 / (1 + (Lm / L * t) ^ 2) * (Lm / L)) t := by
    have h1 : HasDerivAt (fun t => Lm / L * t) (Lm / L) t := by
      simpa using (hasDerivAt_id t).const_mul (Lm / L)
    exact (Real.hasDerivAt_arctan _).comp t h1
  have hinj : Function.Injective f := fun a b hab =>
    mul_left_cancel₀ hc.ne' (Real.arctan_injective hab)
  have himg : f '' univ = Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [image_univ, ← Real.range_arctan]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨L / Lm * x, by simp only [f]; congr 1; field_simp⟩
  have hsq : rad Lm L ^ 2 = Lm ^ 2 - L ^ 2 :=
    Real.sq_sqrt (by nlinarith [hL.1, hL.2])
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
    ← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ => (hd t).hasDerivWithinAt) hinj.injOn, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [f, smul_eq_mul]
  generalize u (rad Lm L * Real.sin (Real.arctan (Lm / L * t))) = y
  rw [abs_of_pos (by positivity), mul_pow (rad Lm L), hsq, Real.sin_arctan, div_pow (_ * t),
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- `q` is bounded if it is continuous on an open interval and has limits at the ends. -/
theorem exists_bound {q : ℝ → ℝ} {a b q₁ q₂ : ℝ} (hq : ContinuousOn q (Ioo a b))
    (h₁ : Tendsto q (𝓝[<] b) (𝓝 q₁)) (h₂ : Tendsto q (𝓝[>] a) (𝓝 q₂)) :
    ∃ C, ∀ x ∈ Ioo a b, ‖q x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_Icc_extendFrom_Ioo hq h₂ h₁)
  refine ⟨C, fun x hx => ?_⟩
  rw [← extendFrom_extends hq x hx]
  exact hC x (Ioo_subset_Icc_self hx)

theorem tendsto_sin_arctan_atTop :
    Tendsto (fun x => Real.sin (Real.arctan x)) atTop (𝓝 1) := by
  rw [← Real.sin_pi_div_two]
  exact (Real.continuous_sin.tendsto _).comp
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)

theorem tendsto_sin_arctan_atBot :
    Tendsto (fun x => Real.sin (Real.arctan x)) atBot (𝓝 (-1)) := by
  rw [← Real.sin_pi_div_two, ← Real.sin_neg]
  exact (Real.continuous_sin.tendsto _).comp
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot)

theorem tendsto_rad_zero (hLm : 0 < Lm) : Tendsto (rad Lm) (𝓝[>] 0) (𝓝 Lm) := by
  have h := (continuous_rad (Lm := Lm)).tendsto 0
  have h0 : rad Lm 0 = Lm := by
    unfold rad
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hLm.le]
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_half (h : RadialProfile W Lm U u Z) {q₁ q₂ : ℝ}
    (h₁ : Tendsto (fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ / Lm) (𝓝[<] Lm) (𝓝 q₁))
    (h₂ : Tendsto (fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ / Lm) (𝓝[>] (-Lm)) (𝓝 q₂)) :
    Tendsto (fun L => ∫ a in -(Real.pi / 2)..Real.pi / 2, L * u (rad Lm L * Real.sin a))
      (𝓝[>] 0) (𝓝 (Real.pi / 2 * (q₁ + q₂))) := by
  have hLm := h.Lm_pos
  set q : ℝ → ℝ := fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ / Lm with hqdef
  have hq : ContinuousOn q (Ioo (-Lm) Lm) :=
    ((by fun_prop : ContinuousOn (fun ζ : ℝ => Lm ^ 2 - ζ ^ 2) _).mul h.u_cont).div_const _
  obtain ⟨C, hC⟩ := exists_bound hq h₁ h₂
  let z : ℝ → ℝ → ℝ := fun L t => rad Lm L * Real.sin (Real.arctan (Lm / L * t))
  have hz : ∀ L, 0 < L → ∀ t, z L t ∈ Ioo (-Lm) Lm := fun L hL t =>
    mul_sin_mem (abs_rad_lt hLm hL) _
  have hzc : ∀ L, Continuous (z L) := fun L => by
    have := Real.continuous_arctan
    fun_prop
  -- the limit function
  let G : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹ * if 0 < t then q₁ else q₂
  have hG : ∫ t, G t = Real.pi / 2 * (q₁ + q₂) := by
    have i1 : ∫ t in Ioi (0 : ℝ), G t = Real.pi / 2 * q₁ := by
      rw [setIntegral_congr_fun (g := fun t => (1 + t ^ 2)⁻¹ * q₁) measurableSet_Ioi
        (fun t ht => by simp only [G, ite_eq_left (mem_Ioi.1 ht)]), integral_mul_const,
        integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    have i2 : ∫ t in Iic (0 : ℝ), G t = Real.pi / 2 * q₂ := by
      rw [setIntegral_congr_fun (g := fun t => (1 + t ^ 2)⁻¹ * q₂) measurableSet_Iic
        (fun t ht => by simp only [G, ite_eq_right (not_lt.2 (mem_Iic.1 ht))]), integral_mul_const,
        integral_Iic_inv_one_add_sq, Real.arctan_zero, zero_add]
    have i3 : Integrable G := by
      refine (integrable_inv_one_add_sq.const_mul (max |q₁| |q₂|)).mono' ?_ ?_
      · exact (Measurable.mul (by fun_prop)
          (Measurable.ite measurableSet_Ioi measurable_const measurable_const)).aestronglyMeasurable
      · refine Eventually.of_forall fun t => ?_
        have hp : 0 < (1 + t ^ 2)⁻¹ := by positivity
        simp only [G]
        rw [norm_mul, Real.norm_of_nonneg hp.le, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hp.le
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi i3.integrableOn
        i3.integrableOn, i1, i2]
    ring
  rw [← hG]
  have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ), L ∈ Ioo 0 Lm := Ioo_mem_nhdsGT hLm
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun L t => (1 + t ^ 2)⁻¹ * q (z L t)) (fun t => (1 + t ^ 2)⁻¹ * C) ?_ ?_ ?_ ?_).congr' ?_
  · filter_upwards [hev] with L hL
    refine (Continuous.mul ?_ (hq.comp_continuous (hzc L) (hz L hL.1))).aestronglyMeasurable
    exact Continuous.inv₀ (by fun_prop) fun t => by positivity
  · filter_upwards [hev] with L hL
    refine Eventually.of_forall fun t => ?_
    have hp : 0 < (1 + t ^ 2)⁻¹ := by positivity
    rw [norm_mul, Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left (hC _ (hz L hL.1 t)) hp.le
  · exact integrable_inv_one_add_sq.mul_const C
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
    refine Tendsto.const_mul _ ?_
    have hdiv : Tendsto (fun L : ℝ => Lm / L) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hLm
    rcases lt_or_gt_of_ne ht with ht | ht
    · rw [ite_eq_right (not_lt.2 ht.le)]
      refine h₂.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using (tendsto_rad_zero hLm).mul
          (tendsto_sin_arctan_atBot.comp (hdiv.atTop_mul_const_of_neg ht))
      · filter_upwards [hev] with L hL using (hz L hL.1 t).1
    · rw [ite_eq_left ht]
      refine h₁.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using (tendsto_rad_zero hLm).mul
          (tendsto_sin_arctan_atTop.comp (hdiv.atTop_mul_const ht))
      · filter_upwards [hev] with L hL using (hz L hL.1 t).2
  · filter_upwards [hev] with L hL using (half_eq hLm hL u).symm

end Angle

/-- X25.  The angle `turn` is continuous on `(0,Lm)`. -/
theorem continuousOn_turn (h : RadialProfile W Lm U u Z) : ContinuousOn (turn Lm u) (Ioo 0 Lm) :=
  (Angle.continuousOn_turn_Ioi h).mono fun _ hL => hL.1

/-- X25.  The limit of the angle for `L → 0`. -/
theorem tendsto_turn_zero (h : RadialProfile W Lm U u Z) {q₁ q₂ : ℝ}
    (h₁ : Tendsto (fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ / Lm) (𝓝[<] Lm) (𝓝 q₁))
    (h₂ : Tendsto (fun ζ => (Lm ^ 2 - ζ ^ 2) * u ζ / Lm) (𝓝[>] (-Lm)) (𝓝 q₂)) :
    Tendsto (turn Lm u) (𝓝[>] 0) (𝓝 (Real.pi * (q₁ + q₂))) := by
  have h3 := (Angle.tendsto_half h h₁ h₂).const_mul 2
  rw [show 2 * (Real.pi / 2 * (q₁ + q₂)) = Real.pi * (q₁ + q₂) by ring] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  refine (Angle.integral_sin_eq_two_mul (g := fun s => L * u (rad Lm L * s)) ?_).symm
  exact continuous_const.mul (h.u_cont.comp_continuous (by fun_prop)
    (Angle.mul_sin_mem (Angle.abs_rad_lt h.Lm_pos hL)))

/-- X25.  The limit of the angle for `L → Lm`. -/
theorem tendsto_turn_max (h : RadialProfile W Lm U u Z) :
    Tendsto (turn Lm u) (𝓝[<] Lm) (𝓝 (2 * Real.pi * Lm * u 0)) := by
  have h1 := ((Angle.continuousOn_turn_Ioi h).continuousAt (Ioi_mem_nhds h.Lm_pos)).tendsto
  have h2 : turn Lm u Lm = 2 * Real.pi * Lm * u 0 := by
    rw [Angle.turn_eq]
    simp [rad]
    ring
  rw [h2] at h1
  exact h1.mono_left nhdsWithin_le_nhds

end NextOrder.Ex
