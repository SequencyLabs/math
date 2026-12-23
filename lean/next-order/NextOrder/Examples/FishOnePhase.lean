module

public import NextOrder.Examples.SignCircles
public import NextOrder.Locality.CutDensity
public import NextOrder.Stub.X4
public import NextOrder.Stub.X15

/-!
# The fish-eye and its cut-off versions have one phase (node X33)

For `W = 4/(1+|x|²)²`, the potential of `ρ_∞`, almost every orbit on the energy surface is a closed
circle with the action `2π`, and all of them have the same sign exponent (`fishW_circles`,
`fish_onePhase`).

For the potential `W_R` of `ρ_R`, `R > 1`, only the circles with angular momentum
`L > L_R = 2R/(1+R²)` are closed orbits, up to a null set (`fishR_onePhase`).  Indeed the profile
of `W_R` is the one of the fish-eye for `ζ < y₁ = (R²-1)/(R²+1) = (1-L_R²)^{1/2}`.  The angle `turn`
is `2π` for `L_R < L < 1`, hence also at `L_R`, and it tends to `π` for `L → 0`.  So it is not
constant on `(0,L_R)`, and `ae_not_closed` applies.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open Kinetic (Pos)
open scoped InnerProductSpace ContDiff ENNReal

namespace NextOrder.Ex

variable {d : ℕ}

/-! ### The potentials are smooth, positive and bounded -/

theorem Fish.fishW_pos (x : Pos d) : 0 < fishW d x := by unfold fishW; positivity

theorem Fish.fishW_le (x : Pos d) : fishW d x ≤ 4 := by
  unfold fishW
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]

theorem Fish.contDiff_fishW : ContDiff ℝ ∞ (fishW d) :=
  contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2) fun x => by positivity

theorem isPotential_fishW : IsPotential (fishW d) :=
  ⟨Fish.contDiff_fishW, Fish.fishW_pos, 4, Fish.fishW_le⟩

theorem isPotential_fishWR (R : ℝ) : IsPotential (fishWR d R) where
  smooth := Fish.contDiff_fishW.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_cutExponent.comp ((contDiff_norm_sq ℝ).div_const _))).neg)
  pos x := mul_pos (Fish.fishW_pos x) (Real.exp_pos _)
  bdd := ⟨4, fun x => by
    have h1 : 0 ≤ cutExponent (‖x‖ ^ 2 / R ^ 2) := Loc.cutExponent_nonneg (by positivity)
    have h2 : Real.exp (-(2 / d * cutExponent (‖x‖ ^ 2 / R ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    calc fishWR d R x ≤ fishW d x * 1 := mul_le_mul_of_nonneg_left h2 (Fish.fishW_pos x).le
      _ ≤ 4 := by rw [mul_one]; exact Fish.fishW_le x⟩

/-! ### The fish-eye -/

theorem Fish.sqrt_one_sub_one : √((1 : ℝ) - 1 ^ 2) = 0 := by simp

theorem Fish.fish_hu : ∀ ζ ∈ Ioo (-1 : ℝ) 1, (fun ζ : ℝ => 1 / (1 - ζ ^ 2)) ζ = 1 / (1 - ζ ^ 2) ∧
    Real.artanh ζ = Real.artanh ζ := fun _ _ => ⟨rfl, rfl⟩

/-- X30, X31. -/
theorem fishW_circles (_hd : 2 ≤ d) {z : Phase d} (hz : z ∈ shell (fishW d))
    (hL : angMom z ∈ Ioo 0 1) : z ∈ closedPts (fishW d) ∧
      period (fishW d) z = Real.pi / angMom z ^ 3 ∧ action (fishW d) z = 2 * Real.pi :=
  radial_circles isPotential_fishW profile_fish ⟨one_pos, le_rfl⟩ Fish.fish_hu hz
    (by rwa [Fish.sqrt_one_sub_one])

/-- X29–X33 for `ρ_∞`: one phase, and the weight `12 q_d P(ρ_∞)`. -/
theorem fish_onePhase (hd : 2 ≤ d) : (∃ μ₀ : ℕ, ∀ᵐ z ∂liouville .whole (fishW d),
      z ∈ closedPts (fishW d) → action (fishW d) z = 2 * Real.pi ∧ signExp (fishW d) z = μ₀) ∧
    orbitWeight .whole (fishW d) = 12 * qCoeff d * energyP .whole (fishEye d) := by
  have hy : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  constructor
  · obtain ⟨μ₀, hμ⟩ := signExp_circles hd isPotential_fishW profile_fish hy Fish.fish_hu
    rw [Fish.sqrt_one_sub_one] at hμ
    refine ⟨μ₀, ?_⟩
    change ∀ᵐ z ∂liouvilleOn (fishW d) univ, _
    filter_upwards [ae_angMom hd isPotential_fishW profile_fish (p := fun _ => True)
      (.of_forall fun _ _ => trivial)] with z hz hzc
    exact ⟨(fishW_circles hd hzc.1 hz.1).2.2, hμ z hzc.1 hz.1⟩
  · rw [orbitWeight_circles hd isPotential_fishW profile_fish hy Fish.fish_hu,
      Fish.sqrt_one_sub_one, zero_pow (by omega), sub_zero, mul_one, fish_const hd]
    refine .of_forall fun z hz => absurd hz (not_lt.2 ?_)
    rw [Fish.sqrt_one_sub_one]
    exact Real.sqrt_nonneg _

/-! ### The cut-off fish-eye -/

section cut

variable {R : ℝ}

/-- `L_R = 2R/(1+R²)`. -/
theorem Fish.sqrt_cut (hR : 1 < R) :
    √(1 - ((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2) = 2 * R / (1 + R ^ 2) := by
  have h1 : 1 - ((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2 = (2 * R / (1 + R ^ 2)) ^ 2 := by
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity)]

theorem Fish.cut_mem (hR : 1 < R) : (R ^ 2 - 1) / (R ^ 2 + 1) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 < R ^ 2 - 1 := by nlinarith
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

/-- Only the circles with `L > L_R` are closed. -/
theorem fishR_not_closed (hd : 2 ≤ d) (hR : 1 < R) {U u Z : ℝ → ℝ}
    (h : RadialProfile (fishWR d R) 1 U u Z)
    (hu : ∀ ζ ∈ Ioo (-1) ((R ^ 2 - 1) / (R ^ 2 + 1)), u ζ = 1 / (1 - ζ ^ 2))
    (ha : ∀ ζ ∈ Ioo ((R ^ 2 - 1) / (R ^ 2 + 1)) 1, AnalyticAt ℝ u ζ)
    (hl : Tendsto (fun ζ => (1 - ζ ^ 2) * u ζ) (𝓝[<] 1) (𝓝 0)) :
    ∀ᵐ z ∂liouvilleOn (fishWR d R) univ,
      angMom z < √(1 - ((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2) → z ∉ closedPts (fishWR d R) := by
  have hy := Fish.cut_mem hR
  set y₁ := (R ^ 2 - 1) / (R ^ 2 + 1) with hy₁
  set L₁ := √(1 - y₁ ^ 2) with hL₁
  have hsq : 0 < 1 - y₁ ^ 2 := by nlinarith [hy.1, hy.2]
  have hL0 : 0 < L₁ := Real.sqrt_pos.2 hsq
  have hL1 : L₁ < 1 := by rw [hL₁, Real.sqrt_lt' one_pos]; nlinarith [hy.1]
  have hy' : √(1 ^ 2 - L₁ ^ 2) = y₁ := by
    rw [hL₁, Real.sq_sqrt hsq.le, one_pow, sub_sub_cancel, Real.sqrt_sq hy.1.le]
  -- near `ζ < y₁` the function `u` is explicit
  have hev : ∀ ζ ∈ Ioo (-1) y₁, u =ᶠ[𝓝 ζ] fun ζ => 1 / (1 - ζ ^ 2) := fun ζ hζ => by
    filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with ζ' hζ' using hu ζ' hζ'
  -- the angle at `L₁` and near `0`
  have hc := (continuousOn_turn h).continuousAt (Ioo_mem_nhds hL0 hL1)
  have h1 : turn 1 u L₁ = 2 * Real.pi := by
    refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi L₁))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL1] with L hL
    exact (Circ.turn_eq ⟨hy.1, hy.2.le⟩ hu hL).symm
  have h2 : Tendsto (turn 1 u) (𝓝[>] 0) (𝓝 (Real.pi * (0 + 1))) := by
    refine tendsto_turn_zero h ?_ ?_
    · simpa using hl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < y₁ by linarith [hy.1])] with ζ hζ
      have : 0 < 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2, hy.2]
      rw [hu ζ hζ, one_pow, mul_one_div, div_self this.ne', div_one]
  have hpi := Real.pi_pos
  obtain ⟨a, ha1, ha2⟩ := ((h2.eventually (Iio_mem_nhds
    (show Real.pi * (0 + 1) < 3 / 2 * Real.pi by linarith))).and (Ioo_mem_nhdsGT hL0)).exists
  obtain ⟨b, hb1, hb2⟩ := (((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio L₁))).eventually
    (Ioi_mem_nhds (show 3 / 2 * Real.pi < turn 1 u L₁ by linarith))).and
      (Ioo_mem_nhdsLT hL0)).exists
  refine ae_not_closed hd (isPotential_fishWR R) h ⟨hL0, hL1.le⟩ (fun ζ hζ hζ' => ?_) ha2 hb2
    (ne_of_lt (lt_trans ha1 hb1))
  rw [hy'] at hζ'
  rcases lt_abs.1 hζ' with h3 | h3
  · exact ha ζ ⟨h3, hζ.2⟩
  · have h4 : 0 < 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
    refine AnalyticAt.congr ?_ (hev ζ ⟨hζ.1, by linarith [hy.1]⟩).symm
    exact analyticAt_const.div (analyticAt_const.sub (analyticAt_id.pow 2)) h4.ne'

/-- X26, X29–X33 for `ρ_R`: only the circles with `L > 2R/(1+R²)` are closed. -/
theorem fishR_onePhase (hd : 2 ≤ d) {R : ℝ} (hR : 1 < R) :
    (∃ μ₀ : ℕ, ∀ᵐ z ∂liouville .whole (fishWR d R), z ∈ closedPts (fishWR d R) →
      action (fishWR d R) z = 2 * Real.pi ∧ signExp (fishWR d R) z = μ₀) ∧
    orbitWeight .whole (fishWR d R) = 12 * qCoeff d * (1 - (2 * R / (1 + R ^ 2)) ^ (d + 2)) *
      energyP .whole (fishEye d) := by
  obtain ⟨U, u, Z, h, hu, ha, hl⟩ := profile_fishR hd hR
  have hW := isPotential_fishWR (d := d) R
  have hy : (R ^ 2 - 1) / (R ^ 2 + 1) ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self (Fish.cut_mem hR)
  have hu' : ∀ ζ ∈ Ioo (-1) ((R ^ 2 - 1) / (R ^ 2 + 1)),
      u ζ = 1 / (1 - ζ ^ 2) ∧ U ζ = Real.artanh ζ := fun ζ hζ => hu ζ (Ioo_subset_Ioc_self hζ)
  have hn := fishR_not_closed hd hR h (fun ζ hζ => (hu' ζ hζ).1) ha hl
  constructor
  · obtain ⟨μ₀, hμ⟩ := signExp_circles hd hW h hy hu'
    refine ⟨μ₀, ?_⟩
    change ∀ᵐ z ∂liouvilleOn (fishWR d R) univ, _
    have h2 : ∀ᵐ L : ℝ, L ∈ Ioo 0 1 → L ≠ √(1 - ((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume)
        √(1 - ((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2))] with L hL _ h0
      exact hL h0
    filter_upwards [ae_angMom hd hW h h2, hn] with z hz hz1 hzc
    have h3 := lt_of_le_of_ne (not_lt.1 fun h3 => hz1 h3 hzc) hz.2.symm
    exact ⟨(radial_circles hW h hy hu' hzc.1 ⟨h3, hz.1.2⟩).2.2, hμ z hzc.1 ⟨h3, hz.1.2⟩⟩
  · rw [orbitWeight_circles hd hW h hy hu' hn, fish_const hd, Fish.sqrt_cut hR]
    ring

end cut

end NextOrder.Ex
