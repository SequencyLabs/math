module

public import NextOrder.Returns.Input
public import NextOrder.Stub.R2
public import NextOrder.Stub.R3
public import NextOrder.Stub.R5
public import NextOrder.Stub.R6
public import NextOrder.Stub.R7a

/-!
# The density formula with the closed orbits (node MAIN of RETURNS)

`Ret.density_main`: the uniform bounds of `Dh` and `Dlim`, the measurability of `Dlim`, and
`Dh - Dlim → 0` for almost every `x`.  Dominated convergence, first in the distance `u` from the
energy surface (`Ret.dominate`, `Ret.pointwise`, `Ret.amp_total`), then in the direction `ζ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

namespace Ret

theorem cPi_eq (d : ℕ) : (cPi d : ℂ) = ((2 * Real.pi : ℂ) ^ d)⁻¹ := by
  unfold cPi; push_cast; rfl

theorem sq_int : Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine this.congr (.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity)]; norm_cast

theorem eventually_le_one : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ 1 :=
  mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)

theorem sch_bdd (f : 𝓢(Pos d, ℂ)) : ∃ C, 0 ≤ C ∧ ∀ p, ‖f p‖ ≤ C :=
  ⟨SchwartzMap.seminorm ℝ 0 0 f, apply_nonneg _ _, fun p => f.norm_le_seminorm ℝ p⟩

theorem main_bdd {W V : Pos d → ℝ} {v₀ B : ℝ} (hd : 2 ≤ d) (C₀ : Cut d B) (hW : Pots W V v₀ B)
    (f₁ f₂ : 𝓢(Pos d, ℂ))
    (hf₂ : HasCompactSupport f₂) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ A, ∀ h, 0 < h → h ≤ 1 → ∀ x, ‖Dh C₀.m W V f₁ f₂ w h x‖ ≤ A := by
  obtain ⟨A, hA⟩ := dominate C₀ hW f₁ f₂ hf₂ hw hwc
  set I₀ : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹
  refine ⟨‖((2 * Real.pi : ℂ) ^ (d + 1))⁻¹‖ * (|A| * I₀ * (sphMeas d).real univ),
    fun h hh h1 x => ?_⟩
  rw [frame hd C₀ hW f₁ f₂ hf₂ hw hwc hh x, norm_mul]
  gcongr
  refine norm_integral_le_of_norm_le_const (.of_forall fun ζ => ?_)
  calc _ ≤ ∫ u in Ioi (-(√(W x) / √h)), |A| * ((1 + |u|) ^ 2)⁻¹ := by
        refine norm_integral_le_of_norm_le (sq_int.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hs : 0 < √h := Real.sqrt_pos.2 hh
        have hu' : 0 < √(W x) + √h * u := by
          have : -(√(W x) / √h) < u := hu
          have := mul_lt_mul_of_pos_left this hs
          rw [mul_neg, mul_div_cancel₀ _ hs.ne'] at this
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (hA h hh h1 x ζ u hu').trans (by gcongr; exact le_abs_self A)
    _ ≤ ∫ u : ℝ, |A| * ((1 + |u|) ^ 2)⁻¹ :=
        setIntegral_le_integral (sq_int.const_mul _) (.of_forall fun u => by positivity)
    _ = |A| * I₀ := integral_const_mul _ _

/-- one direction `ζ` -/
theorem main_dir {W V : Pos d → ℝ} {v₀ B : ℝ} (hd : 2 ≤ d) (C₀ : Cut d B) (hW : Pots W V v₀ B)
    (f₁ f₂ : 𝓢(Pos d, ℂ))
    (hf₂ : HasCompactSupport f₂) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {x : Pos d} {ζ : Sph d} (hloop : ∀ t : ℝ, (flow W t (shellPoint W (x, ζ))).1 = x →
      flow W t (shellPoint W (x, ζ)) = (shellPoint W (x, ζ)))
    (hgood : (shellPoint W (x, ζ)) ∈ closedPts W → GoodReturn W (shellPoint W (x, ζ))) :
    Tendsto (fun h : ℝ => (∫ u in Ioi (-(√(W x) / √h)), (((√(W x) + √h * u) ^ (d - 1) : ℝ) : ℂ) *
        Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))) -
      (((√(W x)) ^ (d - 1) : ℝ) : ℂ) * (conj (f₁ (√(W x) • (ζ : Pos d))) *
        f₂ (√(W x) • (ζ : Pos d)) * orbSum W V w h (shellPoint W (x, ζ))) *
          ((Real.pi / √(W x) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hWx : 0 < W x := hW.v₀_pos.trans_le (hW.lower x)
  have hs0 : 0 < √(W x) := Real.sqrt_pos.2 hWx
  have hζ : ‖(ζ : Pos d)‖ = 1 := by simp
  have hp : √(W x) • (ζ : Pos d) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_smul, hζ, mul_one, Real.norm_of_nonneg hs0.le]; exact hs0.ne'
  have hpn : ‖√(W x) • (ζ : Pos d)‖ = √(W x) := by
    rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hs0.le]
  obtain ⟨hai, hat⟩ := amp_total (p := √(W x) • (ζ : Pos d)) (f := gradient W x) hp
  have hdir : ∀ u : ℝ, (u / ‖√(W x) • (ζ : Pos d)‖) • √(W x) • (ζ : Pos d) =
      u • (ζ : Pos d) := fun u => by
    rw [hpn, smul_smul, div_mul_cancel₀ _ hs0.ne']
  simp only [hdir] at hai hat
  rw [hpn] at hat
  set am : ℝ → ℂ := fun u =>
    amp (√(W x) • (ζ : Pos d)) (gradient W x) (gau 1 1 (I • 1) (u • (ζ : Pos d)))
  set c : ℝ → ℂ := fun h => conj (f₁ (√(W x) • (ζ : Pos d))) * f₂ (√(W x) • (ζ : Pos d)) *
        orbSum W V w h (shellPoint W (x, ζ)) with hc
  obtain ⟨C₃, hC₃⟩ := orbSum_bdd hW hw hwc
  obtain ⟨Cc, hCc⟩ : ∃ C, ∀ h, ‖c h‖ ≤ C := by
    refine ⟨‖conj (f₁ (√(W x) • (ζ : Pos d))) * f₂ (√(W x) • (ζ : Pos d))‖ * C₃, fun h => ?_⟩
    rw [hc]; simp only; rw [norm_mul]; gcongr; exact hC₃ _ _
  have hCc0 : 0 ≤ Cc := (norm_nonneg _).trans (hCc 0)
  obtain ⟨A, hA⟩ := dominate C₀ hW f₁ f₂ hf₂ hw hwc
  have hA' : ∀ h, 0 < h → h ≤ 1 → ∀ u, 0 < √(W x) + √h * u →
      ‖(((√(W x) + √h * u) ^ (d - 1) : ℝ) : ℂ) *
        Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))‖ ≤
        |A| * ((1 + |u|) ^ 2)⁻¹ := fun h hh h1 u hu => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (hA h hh h1 x ζ u hu).trans (by gcongr; exact le_abs_self A)
  -- the integrand on the whole line
  let g : ℝ → ℝ → ℂ := fun h => (Ioi (-(√(W x) / √h))).indicator fun u =>
    (((√(W x) + √h * u) ^ (d - 1) : ℝ) : ℂ) *
      Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))
  have hmemI : ∀ {h u : ℝ}, 0 < h → (u ∈ Ioi (-(√(W x) / √h)) ↔ 0 < √(W x) + √h * u) := by
    intro h u hh
    have hs : 0 < √h := Real.sqrt_pos.2 hh
    rw [mem_Ioi, neg_lt_iff_pos_add, ← mul_pos_iff_of_pos_left hs, mul_add,
      mul_div_cancel₀ _ hs.ne', add_comm]
  have hgm : ∀ h, 0 < h → AEStronglyMeasurable (g h) volume := fun h hh => by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioi
    have := continuous_Fh C₀ hW f₁ f₂ hw hwc hh x
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hgb : ∀ h, 0 < h → h ≤ 1 → ∀ u, ‖g h u‖ ≤ |A| * ((1 + |u|) ^ 2)⁻¹ := fun h hh h1 u => by
    by_cases hu : u ∈ Ioi (-(√(W x) / √h))
    · simp only [g, indicator_of_mem hu]; exact hA' h hh h1 u ((hmemI hh).1 hu)
    · simp only [g, indicator_of_notMem hu, norm_zero]; positivity
  have key : Tendsto (fun h : ℝ => ∫ u, (g h u - (((√(W x)) ^ (d - 1) : ℝ) : ℂ) * c h * am u))
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => |A| * ((1 + |u|) ^ 2)⁻¹ + (√(W x)) ^ (d - 1) * Cc * ‖am u‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hgm h hh).sub (hai.aestronglyMeasurable.const_mul _)
    · filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
      refine .of_forall fun u => (norm_sub_le _ _).trans (add_le_add (hgb h hh h1 u) ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr; exact hCc h
    · exact (sq_int.const_mul _).add (hai.norm.const_mul _)
    · refine .of_forall fun u => ?_
      have h3 := pointwise hd C₀ hW f₁ f₂ hf₂ hw hwc hloop hgood u
      have hr : Tendsto (fun h : ℝ => √(W x) + √h * u) (𝓝[>] 0) (𝓝 √(W x)) := by
        have : Continuous fun h : ℝ => √(W x) + √h * u := by fun_prop
        have := this.tendsto 0
        simp only [Real.sqrt_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hr1 : ∀ᶠ h : ℝ in 𝓝[>] 0, √(W x) / 2 < √(W x) + √h * u :=
        hr.eventually (lt_mem_nhds (by linarith))
      have hrc : Tendsto (fun h : ℝ => (((√(W x) + √h * u) ^ (d - 1) : ℝ) : ℂ) -
          (((√(W x)) ^ (d - 1) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto _).comp (hr.pow (d - 1))
        simpa using this.sub_const (((√(W x)) ^ (d - 1) : ℝ) : ℂ)
      have hFb : ∃ C, ∀ᶠ h : ℝ in 𝓝[>] 0,
          ‖Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))‖ ≤ C := by
        refine ⟨((√(W x) / 2) ^ (d - 1))⁻¹ * |A|, ?_⟩
        filter_upwards [self_mem_nhdsWithin, eventually_le_one, hr1] with h hh h1 h2
        have h4 := hA' h hh h1 u ((half_pos hs0).trans h2)
        have h5 : 0 ≤ (√(W x) + √h * u) ^ (d - 1) := by
          have := (half_pos hs0).trans h2; positivity
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h5] at h4
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
        calc _ ≤ (√(W x) + √h * u) ^ (d - 1) *
              ‖Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))‖ := by
              gcongr
          _ ≤ _ := h4
          _ ≤ |A| * 1 := by
              gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg u]))
          _ = _ := mul_one _
      obtain ⟨C, hC⟩ := hFb
      have h5 : Tendsto (fun h : ℝ =>
          ((((√(W x) + √h * u) ^ (d - 1) : ℝ) : ℂ) - (((√(W x)) ^ (d - 1) : ℝ) : ℂ)) *
            Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))) (𝓝[>] 0) (𝓝 0) :=
        hrc.zero_mul_isBoundedUnder_le ⟨C, by simpa [Filter.eventually_map] using hC⟩
      have h6 := h5.add (h3.const_mul (((√(W x)) ^ (d - 1) : ℝ) : ℂ))
      simp only [mul_zero, add_zero] at h6
      refine h6.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hr1] with h hh h2
      have : u ∈ Ioi (-(√(W x) / √h)) := (hmemI hh).2 ((half_pos hs0).trans h2)
      simp only [g, indicator_of_mem this, c, am]
      ring
  rw [integral_zero] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
  have hgi : Integrable (g h) := (sq_int.const_mul |A|).mono' (hgm h hh) (.of_forall (hgb h hh h1))
  rw [integral_sub hgi (hai.const_mul _), integral_const_mul, hat,
    integral_indicator measurableSet_Ioi]

/-- MAIN: the uniform bounds and the limit for almost every `x`. -/
theorem density_main {W V : Pos d → ℝ} {v₀ B : ℝ} (hd : 2 ≤ d) (C₀ : Cut d B) (hW : Pots W V v₀ B)
    (f₁ f₂ : 𝓢(Pos d, ℂ))
    (hf₂ : HasCompactSupport f₂) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    (∃ A, ∀ h, 0 < h → h ≤ 1 → ∀ x, ‖Dh C₀.m W V f₁ f₂ w h x‖ ≤ A) ∧
    (∃ A, ∀ h, 0 < h → ∀ x, ‖Dlim W V f₁ f₂ w h x‖ ≤ A) ∧
    (∀ h, 0 < h → AEStronglyMeasurable (Dlim W V f₁ f₂ w h) volume) ∧
    ∀ᵐ x, Tendsto (fun h => Dh C₀.m W V f₁ f₂ w h x - Dlim W V f₁ f₂ w h x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₃, hC₃⟩ := orbSum_bdd hW hw hwc
  obtain ⟨F₁, hF₁0, hF₁⟩ := sch_bdd f₁
  obtain ⟨F₂, hF₂0, hF₂⟩ := sch_bdd f₂
  have hC₃0 : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ 0 0)
  have hcb : ∀ h x (ζ : Sph d), ‖conj (f₁ (√(W x) • (ζ : Pos d))) * f₂ (√(W x) • (ζ : Pos d)) *
      orbSum W V w h (shellPoint W (x, ζ))‖ ≤ F₁ * F₂ * C₃ := fun h x ζ => by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    gcongr
    · exact hF₁ _
    · exact hF₂ _
    · exact hC₃ _ _
  refine ⟨main_bdd hd C₀ hW f₁ f₂ hf₂ hw hwc, ?_, fun h _ => ?_, ?_⟩
  · refine ⟨‖((2 * Real.pi : ℂ) ^ d)⁻¹‖ * (B ^ ((d : ℝ) / 2 - 1) / 2) *
      (F₁ * F₂ * C₃ * (sphMeas d).real univ), fun h _ x => ?_⟩
    have hWx : 0 < W x := hW.v₀_pos.trans_le (hW.lower x)
    have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [Dlim, cPi_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hB0 : 0 ≤ B := hWx.le.trans (hW.upper x)
    gcongr
    · exact hW.upper x
    · exact norm_integral_le_of_norm_le_const (.of_forall (hcb h x))
  · have hc : Continuous W := hW.W_smooth.continuous
    have h1 : Measurable fun x => W x ^ ((d : ℝ) / 2 - 1) / 2 := by fun_prop
    have h2 : Continuous fun y : Pos d × Sph d => conj (f₁ (√(W y.1) • (y.2 : Pos d))) *
        f₂ (√(W y.1) • (y.2 : Pos d)) := by fun_prop
    refine ((aestronglyMeasurable_const.mul
      (Complex.measurable_ofReal.comp h1).aestronglyMeasurable).mul ?_)
    exact (h2.aestronglyMeasurable.mul
      (aestronglyMeasurable_orbSum hd hW hw.continuous hwc h)).integral_prod_right'
  obtain ⟨A, hA⟩ := dominate C₀ hW f₁ f₂ hf₂ hw hwc
  filter_upwards [Measure.ae_ae_of_ae_prod (dyn_input hd hW.isPotential).1,
    Measure.ae_ae_of_ae_prod (dyn_input hd hW.isPotential).2, aestronglyMeasurable_section hd hW]
    with x hx1 hx2 hx3
  have hWx : 0 < W x := hW.v₀_pos.trans_le (hW.lower x)
  have hs0 : 0 < √(W x) := Real.sqrt_pos.2 hWx
  -- the two functions of `ζ`
  let H : ℝ → Sph d → ℂ := fun h ζ => ∫ u in Ioi (-(√(W x) / √h)),
      (((√(W x) + √h * u) ^ (d - 1) : ℝ) : ℂ) *
        Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))
  let L : ℝ → Sph d → ℂ := fun h ζ => (((√(W x)) ^ (d - 1) : ℝ) : ℂ) *
      (conj (f₁ (√(W x) • (ζ : Pos d))) * f₂ (√(W x) • (ζ : Pos d)) *
        orbSum W V w h (shellPoint W (x, ζ))) * ((Real.pi / √(W x) : ℝ) : ℂ)
  have hHm : ∀ h, 0 < h → AEStronglyMeasurable (H h) (sphMeas d) := fun h hh => by
    have hc := continuous_Fh C₀ hW f₁ f₂ hw hwc hh x
    have : Continuous fun y : Sph d × ℝ => (((√(W x) + √h * y.2) ^ (d - 1) : ℝ) : ℂ) *
        Fh C₀.m W V f₁ f₂ w h x ((√(W x) + √h * y.2) • (y.1 : Pos d)) := by fun_prop
    exact (this.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioi (-(√(W x) / √h))))).aestronglyMeasurable
  have hLm : ∀ h, AEStronglyMeasurable (L h) (sphMeas d) := fun h => by
    refine ((AEStronglyMeasurable.mul ?_ (hx3 w hw.continuous hwc h)).const_mul _).mul_const _
    exact (by fun_prop : Continuous fun ζ : Sph d =>
      conj (f₁ (√(W x) • (ζ : Pos d))) * f₂ (√(W x) • (ζ : Pos d))).aestronglyMeasurable
  have hHb : ∀ h, 0 < h → h ≤ 1 → ∀ ζ, ‖H h ζ‖ ≤ |A| * ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ := by
    intro h hh h1 ζ
    calc _ ≤ ∫ u in Ioi (-(√(W x) / √h)), |A| * ((1 + |u|) ^ 2)⁻¹ := by
          refine norm_integral_le_of_norm_le (sq_int.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hs : 0 < √h := Real.sqrt_pos.2 hh
          have hu' : 0 < √(W x) + √h * u := by
            have : -(√(W x) / √h) < u := hu
            have := mul_lt_mul_of_pos_left this hs
            rw [mul_neg, mul_div_cancel₀ _ hs.ne'] at this
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (hA h hh h1 x ζ u hu').trans (by gcongr; exact le_abs_self A)
      _ ≤ ∫ u : ℝ, |A| * ((1 + |u|) ^ 2)⁻¹ :=
          setIntegral_le_integral (sq_int.const_mul _) (.of_forall fun u => by positivity)
      _ = _ := integral_const_mul _ _
  have hLb : ∀ h ζ, ‖L h ζ‖ ≤ √(W x) ^ (d - 1) * (F₁ * F₂ * C₃) * (Real.pi / √(W x)) := by
    intro h ζ
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr; exact hcb h x ζ
  have key : Tendsto (fun h : ℝ => ∫ ζ, (H h ζ - L h ζ) ∂sphMeas d) (𝓝[>] 0)
      (𝓝 (∫ _ : Sph d, (0 : ℂ) ∂sphMeas d)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => |A| * (∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹) +
        √(W x) ^ (d - 1) * (F₁ * F₂ * C₃) * (Real.pi / √(W x))) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh using (hHm h hh).sub (hLm h)
    · filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
      exact .of_forall fun ζ => (norm_sub_le _ _).trans (add_le_add (hHb h hh h1 ζ) (hLb h ζ))
    · exact integrable_const _
    · filter_upwards [hx1, hx2] with ζ h1 h2
      exact main_dir hd C₀ hW f₁ f₂ hf₂ hw hwc h1 h2
  rw [integral_zero] at key
  have key2 := key.const_mul (((2 * Real.pi : ℂ) ^ (d + 1))⁻¹)
  rw [mul_zero] at key2
  refine key2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
  have hHi : Integrable (H h) (sphMeas d) :=
    (integrable_const _).mono' (hHm h hh) (.of_forall (hHb h hh h1))
  have hLi : Integrable (L h) (sphMeas d) :=
    (integrable_const _).mono' (hLm h) (.of_forall (hLb h))
  rw [integral_sub hHi hLi, mul_sub, ← frame hd C₀ hW f₁ f₂ hf₂ hw hwc hh x]
  congr 1
  simp only [L]
  rw [integral_mul_const, integral_const_mul, Dlim, cPi_eq]
  have e1 : √(W x) ^ (d - 1) * (Real.pi / √(W x)) = Real.pi * W x ^ ((d : ℝ) / 2 - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    have : W x ^ (((n + 2 : ℕ) : ℝ) / 2 - 1) = √(W x) ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hWx.le]
      congr 1; push_cast; ring
    rw [this, show n + 2 - 1 = n + 1 from rfl, pow_succ]
    field_simp
  have e2 : (((√(W x)) ^ (d - 1) : ℝ) : ℂ) * ((Real.pi / √(W x) : ℝ) : ℂ) =
      (Real.pi : ℂ) * ((W x ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, e1, Complex.ofReal_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [mul_right_comm (((√(W x)) ^ (d - 1) : ℝ) : ℂ), e2, pow_succ]
  push_cast
  field_simp

end Ret

end NextOrder
