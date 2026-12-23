module

public import NextOrder.Examples.AnalyticParam
public import NextOrder.Examples.AngleLimits
public import NextOrder.Stub.X8
public import NextOrder.Stub.X9

/-!
# Radial potentials: the angle is analytic, and the closed orbits are a null set (node X26)

Let `0 < L₁ ≤ Lm`, `y₀ = (Lm² - L₁²)^{1/2}`, and let the profile `u` be real analytic at every `ζ`
with `y₀ < |ζ| < Lm`.

* `analyticOnNhd_turn`: the angle `turn` is real analytic on `(0,L₁)`.  For `y₀ < c < R` and
  `v(ζ) = u(ζ) + u(-ζ)`,
  `∫₀^{π/2} v(R sin a) da = ∫₀^c v(ζ) (R²-ζ²)^{-1/2} dζ
    + (R²-c²)^{1/2} ∫₀¹ k((1-ν²) R² + c²ν²) dν`, `k(s) = v(√s)/√s` (`Angle.split`).
  Both integrals are analytic functions of `R² = Lm² - L²` by `analyticAt_param_integral`.
* `ae_not_closed`: if `turn` is not constant on `(0,L₁)`, then almost no point with angular momentum
  `< L₁` has a closed orbit.  Proof: such an orbit has `turn L ∈ 2πℚ` (`radial_not_closed`); for
  each of these countably many values the set of `L` is a null set (`ae_ne_of_analytic`), and the
  distribution of `L` is absolutely continuous (`ae_angMom`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)

namespace NextOrder.Ex

variable {d : ℕ} {W : Pos d → ℝ} {Lm : ℝ} {U u Z : ℝ → ℝ}

namespace Angle

theorem analyticAt_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x :=
  (Real.contDiffAt_sqrt hx.ne').analyticAt

/-- The two parts of the angle integral as functions of `X = R²`. -/
noncomputable def splitFun (v : ℝ → ℝ) (c X : ℝ) : ℝ :=
  (∫ ζ in Icc 0 c, (√(1 * X + -ζ ^ 2))⁻¹ * v ζ) +
    √(X - c ^ 2) * ∫ ν in Icc (0 : ℝ) 1,
      v √((1 - ν ^ 2) * X + c ^ 2 * ν ^ 2) * (√((1 - ν ^ 2) * X + c ^ 2 * ν ^ 2))⁻¹ * 1

/-- `∫₀^{π/2} v(R sin a) da`, split at `R sin a = c`, in the variables `ζ = R sin a` and
`ν = R cos a / (R²-c²)^{1/2}`. -/
theorem split {v : ℝ → ℝ} {c R : ℝ} (hc : 0 < c) (hcR : c < R) (hv : ContinuousOn v (Icc 0 R)) :
    ∫ a in (0 : ℝ)..Real.pi / 2, v (R * Real.sin a) = splitFun v c (R ^ 2) := by
  have hR : 0 < R := hc.trans hcR
  have hq0 : 0 < c / R := div_pos hc hR
  have hq1 : c / R < 1 := (div_lt_one hR).2 hcR
  set β := Real.arcsin (c / R) with hβ
  have hβ0 : 0 < β := Real.arcsin_pos.2 hq0
  have hβ1 : β < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hq1
  have hsin : R * Real.sin β = c := by
    rw [hβ, Real.sin_arcsin (by linarith) hq1.le]
    field_simp
  have hD0 : 0 < √(R ^ 2 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set D := √(R ^ 2 - c ^ 2) with hD
  have hcos0 : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  have hcos : R * Real.cos β = D := by
    rw [hD, ← hsin, ← Real.sqrt_sq (mul_pos hR hcos0).le]
    congr 1
    rw [mul_pow, mul_pow, Real.cos_sq']
    ring
  have hmem : ∀ a ∈ Icc 0 (Real.pi / 2), R * Real.sin a ∈ Icc 0 R := fun a ha =>
    ⟨mul_nonneg hR.le (Real.sin_nonneg_of_mem_Icc ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩),
      mul_le_of_le_one_right hR.le (Real.sin_le_one a)⟩
  have hcont : ContinuousOn (fun a => v (R * Real.sin a)) (Icc 0 (Real.pi / 2)) :=
    hv.comp (by fun_prop) hmem
  have hI : ∀ a b, a ∈ Icc 0 (Real.pi / 2) → b ∈ Icc 0 (Real.pi / 2) →
      IntervalIntegrable (fun a => v (R * Real.sin a)) volume a b := fun a b ha hb =>
    (hcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have m0 : (0 : ℝ) ∈ Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have m1 : β ∈ Icc 0 (Real.pi / 2) := ⟨hβ0.le, hβ1.le⟩
  have m2 : Real.pi / 2 ∈ Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 β m0 m1) (hI β _ m1 m2), splitFun]
  congr 1
  · -- `ζ = R sin a`
    let g : ℝ → ℝ := fun ζ => (√(1 * R ^ 2 + -ζ ^ 2))⁻¹ * v ζ
    have hf : ∀ a ∈ uIcc 0 β, HasDerivAt (fun a => R * Real.sin a) (R * Real.cos a) a :=
      fun a _ => (Real.hasDerivAt_sin a).const_mul R
    have himg : (fun a => R * Real.sin a) '' uIcc 0 β ⊆ Icc 0 c := by
      rintro _ ⟨a, ha, rfl⟩
      rw [uIcc_of_le hβ0.le] at ha
      refine ⟨(hmem a ⟨ha.1, ha.2.trans hβ1.le⟩).1, ?_⟩
      rw [← hsin]
      exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [ha.1]) hβ1.le ha.2) hR.le
    have hg : ContinuousOn g (Icc 0 c) := by
      refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun ζ hζ => ?_)
        (hv.mono (Icc_subset_Icc_right hcR.le))
      exact (Real.sqrt_pos.2 (by nlinarith [hζ.1, hζ.2])).ne'
    have h1 := intervalIntegral.integral_comp_mul_deriv' hf (by fun_prop) (hg.mono himg)
    rw [Real.sin_zero, mul_zero, hsin, intervalIntegral.integral_of_le hc.le,
      ← integral_Icc_eq_integral_Ioc] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [uIcc_of_le hβ0.le] at ha
    have hca : 0 < R * Real.cos a :=
      mul_pos hR (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    have hs : √(1 * R ^ 2 + -(R * Real.sin a) ^ 2) = R * Real.cos a := by
      rw [← Real.sqrt_sq hca.le]
      congr 1
      rw [mul_pow, mul_pow, Real.cos_sq']
      ring
    simp only [Function.comp_apply, g]
    rw [hs, mul_right_comm, inv_mul_cancel₀ hca.ne', one_mul]
  · -- `ν = R cos a / D`
    let g : ℝ → ℝ := fun ν => v √((1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2) *
      (√((1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2))⁻¹ * 1
    have hf : ∀ a ∈ uIcc β (Real.pi / 2),
        HasDerivAt (fun a => R * Real.cos a / D) (R * -Real.sin a / D) a :=
      fun a _ => ((Real.hasDerivAt_cos a).const_mul R).div_const D
    have himg : (fun a => R * Real.cos a / D) '' uIcc β (Real.pi / 2) ⊆ Icc 0 1 := by
      rintro _ ⟨a, ha, rfl⟩
      rw [uIcc_of_le hβ1.le] at ha
      have hca : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1], ha.2⟩
      refine ⟨by positivity, (div_le_one hD0).2 ?_⟩
      rw [← hcos]
      exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hβ0.le
        (by linarith [ha.2, Real.pi_pos]) ha.1) hR.le
    have hlow : ∀ ν ∈ Icc (0 : ℝ) 1, c ^ 2 ≤ (1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2 ∧
        (1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2 ≤ R ^ 2 := fun ν hν => by
      have h1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [hν.1, hν.2]
      have h2 : 0 ≤ R ^ 2 - c ^ 2 := by nlinarith
      constructor
      · nlinarith [mul_nonneg h1 h2]
      · nlinarith [mul_nonneg (sq_nonneg ν) h2]
    have hg : ContinuousOn g (Icc 0 1) := by
      have hsq : ContinuousOn (fun ν : ℝ => √((1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2)) (Icc 0 1) := by
        fun_prop
      refine ContinuousOn.mul (ContinuousOn.mul (hv.comp hsq fun ν hν => ?_)
        (hsq.inv₀ fun ν hν => ?_)) continuousOn_const
      · exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨hR.le, (hlow ν hν).2⟩⟩
      · exact (Real.sqrt_pos.2 ((pow_pos hc 2).trans_le (hlow ν hν).1)).ne'
    have h1 := intervalIntegral.integral_comp_mul_deriv' hf (by fun_prop) (hg.mono himg)
    rw [hcos, div_self hD0.ne', Real.cos_pi_div_two, mul_zero, zero_div,
      intervalIntegral.integral_symm 0 1, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at h1
    have h2 : D * ∫ ν in Icc (0 : ℝ) 1, g ν =
        ∫ a in β..Real.pi / 2, -D * ((g ∘ fun a => R * Real.cos a / D) a *
          (R * -Real.sin a / D)) := by
      rw [intervalIntegral.integral_const_mul, h1]
      ring
    refine Eq.trans ?_ h2.symm
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [uIcc_of_le hβ1.le] at ha
    have hsa : 0 < R * Real.sin a :=
      mul_pos hR (Real.sin_pos_of_mem_Ioo ⟨by linarith [ha.1], by linarith [ha.2, Real.pi_pos]⟩)
    have hD2 : D ^ 2 = R ^ 2 - c ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs : √((1 - (R * Real.cos a / D) ^ 2) * R ^ 2 + c ^ 2 * (R * Real.cos a / D) ^ 2) =
        R * Real.sin a := by
      rw [← Real.sqrt_sq hsa.le]
      congr 1
      have h3 : (R * Real.cos a / D) ^ 2 * D ^ 2 = (R * Real.cos a) ^ 2 := by
        rw [← mul_pow, div_mul_cancel₀ _ hD0.ne']
      rw [hD2] at h3
      rw [mul_pow, Real.sin_sq]
      linear_combination -h3
    simp only [Function.comp_apply, g]
    rw [hs]
    have hsa' : Real.sin a ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsa; exact lt_irrefl _ hsa
    field_simp

/-- `splitFun v c` is analytic at `X`, if `v` is analytic on `[c, √X]`. -/
theorem analyticAt_splitFun {v : ℝ → ℝ} {c R : ℝ} (hc : 0 < c) (hcR : c < R)
    (hv : ContinuousOn v (Icc 0 c)) (ha : ∀ ζ ∈ Icc c R, AnalyticAt ℝ v ζ) :
    AnalyticAt ℝ (splitFun v c) (R ^ 2) := by
  have hR : 0 < R := hc.trans hcR
  have h1 : AnalyticAt ℝ (fun X => ∫ ζ in Icc 0 c, (√(1 * X + -ζ ^ 2))⁻¹ * v ζ) (R ^ 2) := by
    refine analyticAt_param_integral (g := fun s => (√s)⁻¹) (a := fun _ => 1)
      (b := fun ζ => -ζ ^ 2) isCompact_Icc volume continuousOn_const (by fun_prop)
      (hv.integrableOn_compact isCompact_Icc) fun ζ hζ => ?_
    have hp : 0 < 1 * R ^ 2 + -ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
    exact (analyticAt_sqrt hp).inv (Real.sqrt_pos.2 hp).ne'
  have h2 : AnalyticAt ℝ (fun X => ∫ ν in Icc (0 : ℝ) 1,
      v √((1 - ν ^ 2) * X + c ^ 2 * ν ^ 2) * (√((1 - ν ^ 2) * X + c ^ 2 * ν ^ 2))⁻¹ * 1)
      (R ^ 2) := by
    refine analyticAt_param_integral (g := fun s => v √s * (√s)⁻¹) (a := fun ν => 1 - ν ^ 2)
      (b := fun ν => c ^ 2 * ν ^ 2) (w := fun _ => 1) isCompact_Icc volume (by fun_prop)
      (by fun_prop) (continuousOn_const.integrableOn_compact isCompact_Icc) fun ν hν => ?_
    have e1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [hν.1, hν.2]
    have e2 : 0 ≤ R ^ 2 - c ^ 2 := by nlinarith
    have hp1 : c ^ 2 ≤ (1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2 := by nlinarith [mul_nonneg e1 e2]
    have hp2 : (1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2 ≤ R ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg ν) e2]
    have hp : 0 < (1 - ν ^ 2) * R ^ 2 + c ^ 2 * ν ^ 2 := (pow_pos hc 2).trans_le hp1
    refine AnalyticAt.mul ?_ ((analyticAt_sqrt hp).inv (Real.sqrt_pos.2 hp).ne')
    exact AnalyticAt.comp (g := v)
      (ha _ ⟨Real.le_sqrt_of_sq_le hp1, Real.sqrt_le_iff.2 ⟨hR.le, hp2⟩⟩)
      (analyticAt_sqrt hp)
  have h3 : AnalyticAt ℝ (fun X => √(X - c ^ 2)) (R ^ 2) := by
    have h4 : AnalyticAt ℝ (fun X : ℝ => X - c ^ 2) (R ^ 2) := analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp (g := Real.sqrt) (analyticAt_sqrt (by nlinarith)) h4
  exact h1.add (h3.mul h2)

/-- The angle with the even part of `u`, on a quarter of the period. -/
theorem turn_eq_quarter (hLm : 0 < Lm) (hu : ContinuousOn u (Ioo (-Lm) Lm)) {L : ℝ} (hL : 0 < L) :
    turn Lm u L = 2 * L * ∫ a in (0 : ℝ)..Real.pi / 2,
      (u (rad Lm L * Real.sin a) + u (-(rad Lm L * Real.sin a))) := by
  have hR := abs_rad_lt hLm hL
  have hc : Continuous fun a => u (rad Lm L * Real.sin a) :=
    hu.comp_continuous (by fun_prop) (mul_sin_mem hR)
  have hc' : Continuous fun a => u (-(rad Lm L * Real.sin a)) :=
    hu.comp_continuous (by fun_prop) fun a => by
      have := mul_sin_mem hR a
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2)
    (fun a => u (rad Lm L * Real.sin a))
  simp only [Real.sin_neg, mul_neg, neg_zero] at h1
  rw [turn_eq, integral_sin_eq_two_mul (g := fun s => u (rad Lm L * s)) hc,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _), h1,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  ring

end Angle

/-- X26.  If the profile `u` is real analytic at every `ζ` with `(Lm² - L₁²)^{1/2} < |ζ| < Lm`, then
the angle `turn` is real analytic on `(0,L₁)`. -/
theorem analyticOnNhd_turn (h : RadialProfile W Lm U u Z) {L₁ : ℝ} (hL₁ : L₁ ∈ Ioc 0 Lm)
    (hu : ∀ ζ ∈ Ioo (-Lm) Lm, √(Lm ^ 2 - L₁ ^ 2) < |ζ| → AnalyticAt ℝ u ζ) :
    AnalyticOnNhd ℝ (turn Lm u) (Ioo 0 L₁) := by
  intro L hL
  have hLm := h.Lm_pos
  have hLlt : L < Lm := hL.2.trans_le hL₁.2
  have hy : √(Lm ^ 2 - L₁ ^ 2) < rad Lm L :=
    Real.sqrt_lt_sqrt (by nlinarith [hL₁.1, hL₁.2]) (by nlinarith [hL.1, hL.2])
  obtain ⟨c, hyc, hcR⟩ := exists_between hy
  have hc : 0 < c := (Real.sqrt_nonneg _).trans_lt hyc
  have hsq : ∀ L' ∈ Ioo 0 Lm, rad Lm L' ^ 2 = Lm ^ 2 - L' ^ 2 := fun L' hL' =>
    Real.sq_sqrt (by nlinarith [hL'.1, hL'.2])
  have hRlt : ∀ L', 0 < L' → rad Lm L' < Lm := fun L' hL' => Angle.rad_lt hLm hL'
  let v : ℝ → ℝ := fun ζ => u ζ + u (-ζ)
  have hv : ContinuousOn v (Ioo (-Lm) Lm) :=
    h.u_cont.add (h.u_cont.comp (by fun_prop) fun ζ hζ => ⟨by linarith [hζ.2], by linarith [hζ.1]⟩)
  have hva : ∀ ζ ∈ Icc c (rad Lm L), AnalyticAt ℝ v ζ := fun ζ hζ => by
    have h0 : 0 < ζ := hc.trans_le hζ.1
    have h1 : ζ < Lm := hζ.2.trans_lt (hRlt L hL.1)
    have a1 : AnalyticAt ℝ u ζ :=
      hu ζ ⟨by linarith, h1⟩ (by rw [abs_of_pos h0]; exact hyc.trans_le hζ.1)
    have a2 : AnalyticAt ℝ u (-ζ) :=
      hu (-ζ) ⟨by linarith, by linarith⟩
        (by rw [abs_neg, abs_of_pos h0]; exact hyc.trans_le hζ.1)
    exact a1.add (AnalyticAt.comp (g := u) a2 analyticAt_id.neg)
  have h1 : AnalyticAt ℝ (Angle.splitFun v c) (Lm ^ 2 - L ^ 2) := by
    rw [← hsq L ⟨hL.1, hLlt⟩]
    exact Angle.analyticAt_splitFun hc hcR
      (hv.mono fun ζ hζ => ⟨by linarith [hζ.1], by linarith [hζ.2, hRlt L hL.1]⟩) hva
  have h2 : AnalyticAt ℝ (fun L => Lm ^ 2 - L ^ 2) L := analyticAt_const.sub (analyticAt_id.pow 2)
  have h3 : AnalyticAt ℝ (fun L => 2 * L * Angle.splitFun v c (Lm ^ 2 - L ^ 2)) L :=
    (analyticAt_const.mul analyticAt_id).mul (AnalyticAt.comp (g := Angle.splitFun v c) h1 h2)
  refine h3.congr ?_
  filter_upwards [Ioo_mem_nhds hL.1 hLlt,
    (Angle.continuous_rad.tendsto L).eventually (Ioi_mem_nhds hcR)] with L' hL' hcL'
  rw [Angle.turn_eq_quarter hLm h.u_cont hL'.1, ← hsq L' hL', ← Angle.split hc hcL'
    (hv.mono fun ζ hζ => ⟨by linarith [hζ.1], by linarith [hζ.2, hRlt L' hL'.1]⟩)]

/-- X25, X26.  If the profile `u` is real analytic at every `ζ` with
`(Lm² - L₁²)^{1/2} < |ζ| < Lm`, and the angle `turn` is not constant on `(0,L₁)`, then almost no
point of the energy surface with angular momentum `< L₁` has a closed orbit. -/
theorem ae_not_closed (hd : 2 ≤ d) (hW : IsPotential W) (h : RadialProfile W Lm U u Z) {L₁ : ℝ}
    (hL₁ : L₁ ∈ Ioc 0 Lm)
    (hu : ∀ ζ ∈ Ioo (-Lm) Lm, √(Lm ^ 2 - L₁ ^ 2) < |ζ| → AnalyticAt ℝ u ζ) {a b : ℝ}
    (ha : a ∈ Ioo 0 L₁) (hb : b ∈ Ioo 0 L₁) (hab : turn Lm u a ≠ turn Lm u b) :
    ∀ᵐ z ∂liouvilleOn W univ, angMom z < L₁ → z ∉ closedPts W := by
  have h1 : ∀ᵐ L : ℝ, ∀ q : ℚ, L ∈ Ioo 0 L₁ → turn Lm u L ≠ 2 * Real.pi * q :=
    ae_all_iff.2 fun q => ae_ne_of_analytic (analyticOnNhd_turn h hL₁ hu) ha hb hab _
  have h2 : ∀ᵐ L : ℝ, L ∈ Ioo 0 Lm → L < L₁ → ∀ q : ℚ, turn Lm u L ≠ 2 * Real.pi * q := by
    filter_upwards [h1] with L hL hm hlt q using hL q ⟨hm.1, hlt⟩
  filter_upwards [ae_angMom hd hW h h2] with z hz hlt hcl
  exact radial_not_closed hW h hcl.1 hz.1 (hz.2 hlt) hcl

end NextOrder.Ex
