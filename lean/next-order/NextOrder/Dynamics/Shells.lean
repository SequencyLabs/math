module

public import NextOrder.Dynamics.Sigma
public import NextOrder.Dynamics.WellPosed

/-!
# `σ` as the limit of thin energy shells

`tendsto_shell_integral`: for `F` continuous with compact support,
`∫ F dσ = lim_{ε → 0} (2ε)⁻¹ ∫_{|H| < ε} F dx dp`.  In polar coordinates `p = rζ` the shell is
`√(W-ε) < r < √(W+ε)`, so for fixed `(x,ζ)` the limit is a derivative; dominated convergence in `ζ`
and in `x` gives the claim.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- The limit of thin shells in one variable. -/
theorem tendsto_radial {f : ℝ → ℝ} (hf : Continuous f) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun ε : ℝ => (2 * ε)⁻¹ * ∫ r in √(w - ε)..√(w + ε), f r) (𝓝[>] 0)
      (𝓝 (f √w / (2 * √w))) := by
  have hG : ∀ u, HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, f r) (f u) u := fun u =>
    hf.integral_hasStrictDerivAt 0 u |>.hasDerivAt
  have h1 : HasDerivAt (fun ε : ℝ => ∫ r in (0 : ℝ)..√(w + ε), f r) (f √w / (2 * √w)) 0 := by
    have h2 : HasDerivAt (fun ε : ℝ => √(w + ε)) (1 / (2 * √w)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add w).sqrt (by simpa using hw.ne')
      simpa using this
    have h3 := (hG √(w + 0)).comp (0 : ℝ) h2
    simpa [Function.comp_def, div_eq_mul_inv] using h3
  have h1' : HasDerivAt (fun ε : ℝ => ∫ r in (0 : ℝ)..√(w + ε), f r) (f √w / (2 * √w)) (-0) := by
    simpa using h1
  have h4 := h1.sub (h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)))
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun x hx => ne_of_gt hx
  have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 h4).mono_left (nhdsWithin_mono _ hsub)
  have h6 := h5.const_mul (2⁻¹ : ℝ)
  have e1 : (2⁻¹ : ℝ) * (f √w / (2 * √w) - f √w / (2 * √w) * -1) = f √w / (2 * √w) := by ring
  rw [e1] at h6
  refine h6.congr fun ε => ?_
  have h7 : ∫ r in √(w - ε)..√(w + ε), f r =
      (∫ r in (0 : ℝ)..√(w + ε), f r) - ∫ r in (0 : ℝ)..√(w - ε), f r :=
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  rw [h7]
  simp [← sub_eq_add_neg]
  ring

/-- A bound for thin shells in one variable. -/
theorem abs_radial_le {f : ℝ → ℝ} {w M ε : ℝ} (hε : 0 < ε) (hεw : ε < w)
    (hM : ∀ r ∈ Icc 0 √(2 * w), |f r| ≤ M) :
    |(2 * ε)⁻¹ * ∫ r in √(w - ε)..√(w + ε), f r| ≤ M / √w := by
  have hw : 0 < w := hε.trans hεw
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, Real.sqrt_nonneg _⟩)
  have hab : √(w - ε) ≤ √(w + ε) := Real.sqrt_le_sqrt (by linarith)
  have h1 : ‖∫ r in √(w - ε)..√(w + ε), f r‖ ≤ M * |√(w + ε) - √(w - ε)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [uIoc_of_le hab] at hr
    exact hM r ⟨(Real.sqrt_nonneg _).trans hr.1.le, hr.2.trans (Real.sqrt_le_sqrt (by linarith))⟩
  have h2 : √(w + ε) - √(w - ε) ≤ 2 * ε / √w := by
    rw [le_div_iff₀ hs]
    have a1 := Real.sq_sqrt (show 0 ≤ w + ε by linarith)
    have a2 := Real.sq_sqrt (show 0 ≤ w - ε by linarith)
    have a3 : √w ≤ √(w + ε) := Real.sqrt_le_sqrt (by linarith)
    have a4 := Real.sqrt_nonneg (w - ε)
    nlinarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * ε)⁻¹), inv_mul_le_iff₀ (by positivity)]
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [abs_of_nonneg (by linarith)]
  calc M * (√(w + ε) - √(w - ε)) ≤ M * (2 * ε / √w) := by gcongr
    _ = 2 * ε * (M / √w) := by ring

theorem measurableSet_annulus (w ε : ℝ) : MeasurableSet {p : Pos d | |‖p‖ ^ 2 - w| < ε} :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

theorem integrableOn_annulus {f : Pos d → ℝ} (hf : Continuous f) (w ε : ℝ) :
    IntegrableOn f {p : Pos d | |‖p‖ ^ 2 - w| < ε} := by
  refine (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Pos d) √(w + ε))).mono_set
    fun p hp => ?_
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  have := (abs_lt.1 (show |‖p‖ ^ 2 - w| < ε from hp)).2
  linarith

/-- The integral over a spherical shell in polar coordinates. -/
theorem integral_annulus (hd : 0 < d) {f : Pos d → ℝ} (hf : Continuous f) {w ε : ℝ}
    (hε : 0 < ε) : ∫ p in {p : Pos d | |‖p‖ ^ 2 - w| < ε}, f p =
      ∫ ζ : Sph d, (∫ r in √(w - ε)..√(w + ε), r ^ (d - 1) * f (r • (ζ : Pos d))) ∂sphMeas d := by
  have hm := measurableSet_annulus (d := d) w ε
  rw [← integral_indicator hm, integral_polar hd ((integrable_indicator_iff hm).2
    (integrableOn_annulus hf w ε))]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  have hab : √(w - ε) ≤ √(w + ε) := Real.sqrt_le_sqrt (by linarith)
  have h1 : ‖(ζ : Pos d)‖ = 1 := by simp
  simp only
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    have h2 : (r • (ζ : Pos d) ∈ {p : Pos d | |‖p‖ ^ 2 - w| < ε}) ↔
        r ∈ Ioo √(w - ε) √(w + ε) := by
      rw [mem_ofPred_eq, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, abs_lt, mem_Ioo,
        Real.sqrt_lt' hr, Real.lt_sqrt hr.le]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    by_cases h3 : r ∈ Ioo √(w - ε) √(w + ε)
    · rw [indicator_of_mem h3, indicator_of_mem (h2.2 h3)]
    · rw [indicator_of_notMem h3, indicator_of_notMem fun h => h3 (h2.1 h), mul_zero]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
      indicator_of_notMem (show r ∉ Ioo √(w - ε) √(w + ε) from
        fun h => hr ((Real.sqrt_nonneg _).trans_lt h.1))]

theorem sqrt_pow_div (hd : 0 < d) {w : ℝ} (hw : 0 < w) :
    √w ^ (d - 1) / (2 * √w) = w ^ ((d : ℝ) / 2 - 1) / 2 := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 : √w ^ d = w ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]; congr 1; ring
  have h2 : √w ^ d = √w ^ (d - 1) * √w := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [Real.rpow_sub_one hw.ne', ← h1, h2]
  have h3 := Real.sq_sqrt hw.le
  field_simp
  rw [h3]

/-- The bound for the mean over a spherical shell. -/
theorem abs_annulus_le (hd : 0 < d) {f : Pos d → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ p, |f p| ≤ M) {w ε : ℝ} (hε : 0 < ε) (hεw : ε < w) :
    |(2 * ε)⁻¹ * ∫ p in {p : Pos d | |‖p‖ ^ 2 - w| < ε}, f p| ≤
      √(2 * w) ^ (d - 1) * M / √w * (sphMeas d).real univ := by
  rw [integral_annulus hd hf hε, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (μ := sphMeas d) (Eventually.of_forall fun ζ => ?_)
  refine abs_radial_le hε hεw fun r hr => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 _)]
  exact mul_le_mul (pow_le_pow_left₀ hr.1 hr.2 _) (hM _) (abs_nonneg _) (by positivity)

/-- The limit of the mean over a spherical shell. -/
theorem tendsto_annulus (hd : 0 < d) {f : Pos d → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ p, |f p| ≤ M) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun ε : ℝ => (2 * ε)⁻¹ * ∫ p in {p : Pos d | |‖p‖ ^ 2 - w| < ε}, f p) (𝓝[>] 0)
      (𝓝 (w ^ ((d : ℝ) / 2 - 1) / 2 * ∫ ζ : Sph d, f (√w • (ζ : Pos d)) ∂sphMeas d)) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 w := Ioo_mem_nhdsGT hw
  have h1 : Tendsto (fun ε : ℝ => ∫ ζ : Sph d, ((2 * ε)⁻¹ *
      ∫ r in √(w - ε)..√(w + ε), r ^ (d - 1) * f (r • (ζ : Pos d))) ∂sphMeas d) (𝓝[>] 0)
      (𝓝 (∫ ζ : Sph d, (√w ^ (d - 1) * f (√w • (ζ : Pos d))) / (2 * √w) ∂sphMeas d)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => √(2 * w) ^ (d - 1) * M / √w) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun ε => ?_
      refine Continuous.aestronglyMeasurable (continuous_const.mul ?_)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (ζ : Sph d) r => r ^ (d - 1) * f (r • (ζ : Pos d))) (by
          simp only [Function.uncurry_def]; fun_prop) _ _
    · filter_upwards [hev] with ε hε
      refine Eventually.of_forall fun ζ => abs_radial_le hε.1 hε.2 fun r hr => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 _)]
      exact mul_le_mul (pow_le_pow_left₀ hr.1 hr.2 _) (hM _) (abs_nonneg _) (by positivity)
    · exact Eventually.of_forall fun ζ =>
        tendsto_radial (f := fun r => r ^ (d - 1) * f (r • (ζ : Pos d))) (by fun_prop) hw
  have e1 : ∫ ζ : Sph d, (√w ^ (d - 1) * f (√w • (ζ : Pos d))) / (2 * √w) ∂sphMeas d =
      w ^ ((d : ℝ) / 2 - 1) / 2 * ∫ ζ : Sph d, f (√w • (ζ : Pos d)) ∂sphMeas d := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only
    rw [← sqrt_pow_div hd hw]; ring
  rw [e1] at h1
  refine h1.congr' ?_
  filter_upwards [hev] with ε hε
  rw [integral_annulus hd hf hε.1, ← integral_const_mul]

/-- The integral formula for `σ` for continuous functions with compact support. -/
theorem integral_liouvilleOn (hW : Continuous W) (hp : ∀ x, 0 < W x) {F : Phase d → ℝ}
    (hF : Continuous F) (hc : HasCompactSupport F) : ∫ z, F z ∂liouvilleOn W univ =
      ∫ x, shellDens W x * ∫ ζ : Sph d, F (x, √(W x) • (ζ : Pos d)) ∂sphMeas d := by
  have hs := continuous_shellPoint hW
  have hD := continuous_shellDens hW hp
  have h1 : Continuous fun y : Pos d × Sph d => shellDens W y.1 * F (shellPoint W y) :=
    (hD.comp continuous_fst).mul (hF.comp hs)
  have h2 : HasCompactSupport fun y : Pos d × Sph d => shellDens W y.1 * F (shellPoint W y) := by
    refine HasCompactSupport.intro ((hc.isCompact.image continuous_fst).prod isCompact_univ)
      fun y hy => ?_
    have : F (shellPoint W y) = 0 := by
      by_contra h
      exact hy ⟨⟨_, subset_tsupport _ h, rfl⟩, mem_univ _⟩
    rw [this, mul_zero]
  have h3 : Integrable (fun y : Pos d × Sph d => shellDens W y.1 * F (shellPoint W y))
      ((volume : Measure (Pos d)).prod (sphMeas d)) := h1.integrable_of_hasCompactSupport h2
  rw [liouvilleOn_def, Measure.restrict_univ,
    integral_map (measurable_shellPoint hW.measurable).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun y : Pos d × Sph d => ENNReal.ofReal (shellDens W y.1))
      (hD.measurable.comp measurable_fst).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e1 : ∀ y : Pos d × Sph d, (ENNReal.ofReal (shellDens W y.1)).toReal • F (shellPoint W y) =
      shellDens W y.1 * F (shellPoint W y) := fun y => by
    rw [ENNReal.toReal_ofReal (shellDens_nonneg hp _), smul_eq_mul]
  simp only [e1]
  rw [integral_prod _ h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul]
  rfl

/-- **`σ` is the limit of thin energy shells.** -/
theorem tendsto_shell_integral (hd : 0 < d) (hW : Continuous W) (hp : ∀ x, 0 < W x)
    {F : Phase d → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Tendsto (fun ε : ℝ => (2 * ε)⁻¹ * ∫ z in {z : Phase d | |‖z.2‖ ^ 2 - W z.1| < ε}, F z)
      (𝓝[>] 0) (𝓝 (∫ z, F z ∂liouvilleOn W univ)) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hF
  set K : Set (Pos d) := Prod.fst '' tsupport F with hKdef
  have hK : IsCompact K := hc.isCompact.image continuous_fst
  have hF0 : ∀ x ∉ K, ∀ p, F (x, p) = 0 := fun x hx p => by
    by_contra h
    exact hx ⟨_, subset_tsupport _ h, rfl⟩
  obtain ⟨b, hb, hbW⟩ : ∃ b, 0 < b ∧ ∀ x ∈ K, b ≤ W x := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, _, hx⟩ := hK.exists_isMinOn h hW.continuousOn
      exact ⟨W x, hp x, hx⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hW.continuousOn
  have hFx : ∀ x, Continuous fun p => F (x, p) := fun x => hF.comp (by fun_prop)
  -- the shell integral as an iterated integral
  have hS : ∀ ε, MeasurableSet {z : Phase d | |‖z.2‖ ^ 2 - W z.1| < ε} := fun ε =>
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport hc
  have h1 : ∀ ε, (2 * ε)⁻¹ * ∫ z in {z : Phase d | |‖z.2‖ ^ 2 - W z.1| < ε}, F z =
      ∫ x, (2 * ε)⁻¹ * ∫ p in {p : Pos d | |‖p‖ ^ 2 - W x| < ε}, F (x, p) := fun ε => by
    rw [← integral_indicator (hS ε), Measure.volume_eq_prod,
      integral_prod _ (hFi.indicator (hS ε)), integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_indicator (measurableSet_annulus (W x) ε)]
    rfl
  simp only [h1]
  rw [integral_liouvilleOn hW hp hF hc]
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun _ => √(2 * B) ^ (d - 1) * M / √b * (sphMeas d).real univ) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => ?_
    refine AEStronglyMeasurable.const_mul ?_ _
    have h2 := (hFi.indicator (hS ε)).1
    rw [Measure.volume_eq_prod] at h2
    refine h2.integral_prod_right'.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_indicator (measurableSet_annulus (W x) ε)]
    rfl
  · filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      refine (abs_annulus_le hd (hFx x) (fun p => hM (x, p)) hε.1
        (hε.2.trans_le (hbW x hx))).trans ?_
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (x, 0))
      have h3 : W x ≤ B := (le_abs_self _).trans (hB x hx)
      have h4 : √b ≤ √(W x) := Real.sqrt_le_sqrt (hbW x hx)
      have h5 : 0 < √b := Real.sqrt_pos.2 hb
      gcongr
    · rw [indicator_of_notMem hx]
      simp [hF0 x hx]
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  · exact Eventually.of_forall fun x =>
      tendsto_annulus hd (hFx x) (fun p => hM (x, p)) (hp x)

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- The proposition `LiouvilleIsDelta` of the statement file. -/
theorem liouvilleIsDelta : LiouvilleIsDelta := by
  intro d hd g ρ h F hF hc
  have hW := isPotential_of_inClass h
  exact tendsto_shell_integral (by omega) hW.continuous hW.pos hF hc

end NextOrder
