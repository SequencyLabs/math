module

public import NextOrder.Dynamics.Loops

/-!
# Points of density with respect to `σ`

`IsSigmaDense W S z`: the set `S` has density `1` at `z` with respect to `σ`.  Then the cone
`(shellMap W)⁻¹(S)` has density `1` at `z` with respect to Lebesgue measure on `ℝ^{2d}`
(`tendsto_volume_cone`), so it contains points in every direction, and a function that vanishes on
it has derivative `0` at `z` (`fderiv_eq_zero_of_density`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

/-! ### Lebesgue density and derivatives -/

section general

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set with density `1` at `z` contains points near `z + r v`, for every direction `v`. -/
theorem exists_mem_near_of_density (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {z : E}
    (h : Tendsto (fun r : ℝ => μ (Metric.ball z r \ S) / μ (Metric.ball z r)) (𝓝[>] 0) (𝓝 0))
    (v : E) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s ∈ S, ‖s - (z + r • v)‖ < δ * r := by
  set A := ‖v‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  set n := Module.finrank ℝ E with hn
  have hq : ENNReal.ofReal ((δ / A) ^ n) ≠ 0 := by
    simpa using by positivity
  have h1 : Tendsto (fun r : ℝ => A * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => A * r := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hA0 hr
  have h2 := (h.comp h1).eventually (gt_mem_nhds (pos_iff_ne_zero.2 hq))
  filter_upwards [h2, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  by_contra hcon
  push Not at hcon
  have h3 : Metric.ball (z + r • v) (δ * r) ⊆ Metric.ball z (A * r) \ S := by
    intro s hs
    rw [mem_ball_iff_norm] at hs
    refine ⟨?_, fun hsS => absurd hs (not_lt.2 (hcon s hsS))⟩
    rw [mem_ball_iff_norm]
    calc ‖s - z‖ = ‖(s - (z + r • v)) + r • v‖ := by congr 1; abel
      _ ≤ ‖s - (z + r • v)‖ + ‖r • v‖ := norm_add_le _ _
      _ < δ * r + r * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; gcongr
      _ ≤ A * r := by rw [hA]; nlinarith
  have h4 := measure_mono (μ := μ) h3
  have hb0 : μ (Metric.ball z (A * r)) ≠ 0 :=
    (Metric.measure_ball_pos μ z (by positivity)).ne'
  have hbt : μ (Metric.ball z (A * r)) ≠ ⊤ := measure_ball_lt_top.ne
  have h5 : μ (Metric.ball (z + r • v) (δ * r)) =
      ENNReal.ofReal ((δ / A) ^ n) * μ (Metric.ball z (A * r)) := by
    rw [μ.addHaar_ball_of_pos _ (by positivity : 0 < δ * r), μ.addHaar_ball_of_pos _
      (by positivity : 0 < A * r), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 3
    field_simp
  rw [h5] at h4
  refine absurd hr (not_lt.2 ?_)
  simp only [Function.comp]
  rwa [ENNReal.le_div_iff_mul_le (.inl hb0) (.inl hbt)]

/-- A function that vanishes on a set with density `1` at `z` has derivative `0` at `z`. -/
theorem fderiv_eq_zero_of_density (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {z : E}
    (h : Tendsto (fun r : ℝ => μ (Metric.ball z r \ S) / μ (Metric.ball z r)) (𝓝[>] 0) (𝓝 0))
    {f : E → F} {D : E →L[ℝ] F} (hf : HasFDerivAt f D z) (hz : f z = 0) (hS : ∀ s ∈ S, f s = 0) :
    D = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [zero_apply]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  -- it is enough to bound by `δ * const` for small `δ`
  set C := ‖v‖ + 1 + ‖D‖ with hC
  have hC0 : 0 < C := by positivity
  set δ := min 1 (ε / C) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * C ≤ ε := by
    calc δ * C ≤ ε / C * C := by gcongr; exact min_le_right _ _
      _ = ε := div_mul_cancel₀ _ hC0.ne'
  have h1 := (Asymptotics.isLittleO_iff.1 hf.isLittleO) hδ
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 := exists_mem_near_of_density μ h v hδ hδ1
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r * (‖v‖ + 1) < ρ := by
    have : Tendsto (fun r : ℝ => r * (‖v‖ + 1)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => r * (‖v‖ + 1) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds hρ)
  obtain ⟨r, ⟨s, hsS, hs⟩, hr2, hr0⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  have hr0 : 0 < r := hr0
  have h4 : ‖s - z‖ ≤ r * (‖v‖ + 1) := by
    calc ‖s - z‖ = ‖(s - (z + r • v)) + r • v‖ := by congr 1; abel
      _ ≤ ‖s - (z + r • v)‖ + ‖r • v‖ := norm_add_le _ _
      _ ≤ δ * r + r * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; gcongr
      _ ≤ r * (‖v‖ + 1) := by nlinarith
  have h5 := hball (y := s) (by rw [dist_eq_norm]; exact h4.trans_lt hr2)
  rw [hS s hsS, hz, sub_zero, zero_sub, norm_neg] at h5
  have h6 : r * ‖D v‖ ≤ r * (δ * C) := by
    have e1 : r • D v = D (s - z) - D (s - (z + r • v)) := by
      rw [← map_sub, ← map_smul]; congr 1; abel
    have e2 : ‖r • D v‖ = r * ‖D v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    rw [← e2, e1]
    calc _ ≤ ‖D (s - z)‖ + ‖D (s - (z + r • v))‖ := norm_sub_le _ _
      _ ≤ δ * (r * (‖v‖ + 1)) + ‖D‖ * (δ * r) := by
          refine add_le_add (h5.trans (by gcongr)) ((D.le_opNorm _).trans (by gcongr))
      _ = r * (δ * C) := by rw [hC]; ring
  exact (le_of_mul_le_mul_left h6 hr0).trans hδε

end general

/-- Lebesgue's density theorem for open balls: almost every point of a Borel set is a point of
density `1`. -/
theorem ae_tendsto_ball_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : MeasurableSet S) :
    ∀ᵐ z ∂μ, z ∈ S →
      Tendsto (fun r : ℝ => μ (Metric.ball z r \ S) / μ (Metric.ball z r)) (𝓝[>] 0) (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hS.compl]
    with z hz hzS
  rw [indicator_of_notMem (show z ∉ Sᶜ from fun h => h hzS)] at hz
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h1 := (ENNReal.tendsto_nhds_zero.1 hz) ε hε
  obtain ⟨r₀, hr₀, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  -- pass from closed balls to the open ball
  have hfin : ∀ r, μ (Metric.closedBall z r) ≠ ⊤ := fun r =>
    (isCompact_closedBall z r).measure_lt_top.ne
  have h3 : ∀ t ∈ Ioo 0 r, μ (Metric.closedBall z t \ S) ≤ ε * μ (Metric.ball z r) := by
    intro t ht
    have h4 : μ (Sᶜ ∩ Metric.closedBall z t) / μ (Metric.closedBall z t) ≤ ε :=
      h2 ⟨ht.1, ht.2.trans hr.2⟩
    have e1 : Metric.closedBall z t \ S = Sᶜ ∩ Metric.closedBall z t := by
      rw [sdiff_eq, inter_comm]
    rw [e1]
    refine le_trans ?_ (mul_le_mul_right (measure_mono (Metric.closedBall_subset_ball ht.2)) ε)
    rcases eq_or_ne (μ (Metric.closedBall z t)) 0 with h0 | h0
    · rw [measure_mono_null inter_subset_right h0]; exact zero_le
    · rwa [ENNReal.div_le_iff h0 (hfin t)] at h4
  have h5 : μ (Metric.ball z r \ S) ≤ ε * μ (Metric.ball z r) := by
    obtain ⟨u, hu, hur, hulim⟩ := exists_seq_strictMono_tendsto' hr.1
    have e2 : Metric.ball z r \ S = ⋃ n, Metric.closedBall z (u n) \ S := by
      ext y
      simp only [mem_iUnion, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
        exists_and_right]
      refine and_congr_left fun _ => ⟨fun hy => ?_, fun ⟨n, hn⟩ => hn.trans_lt (hur n).2⟩
      obtain ⟨n, hn⟩ := (hulim.eventually (lt_mem_nhds hy)).exists
      exact ⟨n, hn.le⟩
    have hmono : Monotone fun n => Metric.closedBall z (u n) \ S := fun m n hmn =>
      sdiff_subset_sdiff_left (Metric.closedBall_subset_closedBall (hu.monotone hmn))
    rw [e2, hmono.measure_iUnion]
    exact iSup_le fun n => h3 _ (hur n)
  rcases eq_or_ne (μ (Metric.ball z r)) 0 with h0 | h0
  · rw [measure_mono_null sdiff_subset h0, ENNReal.zero_div]; exact zero_le
  · rwa [ENNReal.div_le_iff h0 ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (hfin r).lt_top).ne]

/-! ### Density with respect to `σ` -/

variable {d : ℕ} {W : Pos d → ℝ}

/-- `S` has density `1` at `z` with respect to `σ` (positions in all of `ℝ^d`). -/
def IsSigmaDense (W : Pos d → ℝ) (S : Set (Phase d)) (z : Phase d) : Prop :=
  Tendsto (fun r : ℝ => liouvilleOn W univ (Metric.ball z r \ S) /
    liouvilleOn W univ (Metric.ball z r)) (𝓝[>] 0) (𝓝 0)

/-- `∫∫ 1_S(x, √W(x) ζ) dζ dx`. -/
noncomputable def sphMass (W : Pos d → ℝ) (S : Set (Phase d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ ζ : Sph d, S.indicator 1 (x, √(W x) • (ζ : Pos d)) ∂sphMeas d

/-- Lebesgue measure of the part of a cone between two radii. -/
theorem volume_cone (hd : 0 < d) (hW : Measurable W) {a b : ℝ} (ha : 0 ≤ a) {S : Set (Phase d)}
    (hS : MeasurableSet S) : volume {y : Phase d | ‖y.2‖ ∈ Ioo a b ∧ shellMap W y ∈ S} =
      (∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (d - 1))) * sphMass W S := by
  have hsm : Measurable (shellMap W) := by unfold shellMap; fun_prop
  set T : Set (Phase d) := {y | ‖y.2‖ ∈ Ioo a b ∧ shellMap W y ∈ S} with hT
  have hTm : MeasurableSet T :=
    (measurable_snd.norm measurableSet_Ioo).inter (hsm hS)
  have h0 : Measurable fun q : Pos d × Sph d =>
      S.indicator (1 : Phase d → ℝ≥0∞) (q.1, √(W q.1) • (q.2 : Pos d)) :=
    (measurable_one.indicator hS).comp (measurable_shellPoint hW)
  have h1 : ∀ x, ∫⁻ p, T.indicator (1 : Phase d → ℝ≥0∞) (x, p) =
      (∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (d - 1))) *
        ∫⁻ ζ : Sph d, S.indicator 1 (x, √(W x) • (ζ : Pos d)) ∂sphMeas d := fun x => by
    have h2 : Measurable fun p => T.indicator (1 : Phase d → ℝ≥0∞) (x, p) :=
      (measurable_one.indicator hTm).comp measurable_prodMk_left
    have h3 : Measurable fun ζ : Sph d =>
        S.indicator (1 : Phase d → ℝ≥0∞) (x, √(W x) • (ζ : Pos d)) :=
      h0.comp measurable_prodMk_left
    rw [lintegral_polar hd h2, ← lintegral_const_mul _ h3]
    refine lintegral_congr fun ζ => ?_
    have hζ : ‖(ζ : Pos d)‖ = 1 := by simp
    rw [← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      have h4 : ((x, r • (ζ : Pos d)) : Phase d) ∈ T ↔
          r ∈ Ioo a b ∧ shellPoint W (x, ζ) ∈ S := by
        rw [hT, mem_ofPred_eq, shellMap_smul W x ζ hr, norm_smul, hζ, mul_one, Real.norm_eq_abs,
          abs_of_pos hr]
      by_cases h5 : r ∈ Ioo a b
      · rw [indicator_of_mem h5]
        congr 1
        by_cases h6 : shellPoint W (x, ζ) ∈ S
        · rw [indicator_of_mem (h4.2 ⟨h5, h6⟩)]
          exact (indicator_of_mem (M := ℝ≥0∞) h6 1).symm
        · rw [indicator_of_notMem (s := T) (a := (x, r • (ζ : Pos d))) fun h => h6 (h4.1 h).2]
          exact (indicator_of_notMem (M := ℝ≥0∞) h6 1).symm
      · rw [indicator_of_notMem h5,
          indicator_of_notMem (s := T) (a := (x, r • (ζ : Pos d))) (fun h => h5 (h4.1 h).1),
          mul_zero]
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioo a b from fun h => hr (ha.trans_lt h.1))]
  have h2 : Measurable fun x => ∫⁻ ζ : Sph d,
      S.indicator (1 : Phase d → ℝ≥0∞) (x, √(W x) • (ζ : Pos d)) ∂sphMeas d :=
    h0.lintegral_prod_right'
  rw [← lintegral_indicator_one hTm, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_one.indicator hTm).aemeasurable, sphMass,
    ← lintegral_const_mul _ h2]
  exact lintegral_congr h1

theorem liouvilleOn_le_sphMass (hW : Measurable W) {S : Set (Phase d)} (hS : MeasurableSet S)
    {b : ℝ} (h : ∀ z ∈ S, shellDens W z.1 ≤ b) :
    liouvilleOn W univ S ≤ ENNReal.ofReal b * sphMass W S := by
  rw [liouvilleOn_apply hW _ hS, Measure.restrict_univ, sphMass,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  simp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ζ => ?_
  simp only
  by_cases h1 : ((x, √(W x) • (ζ : Pos d)) : Phase d) ∈ S
  · gcongr
    exact h _ h1
  · simp [h1]

theorem sphMass_le_liouvilleOn (hW : Measurable W) {S : Set (Phase d)} (hS : MeasurableSet S)
    {a : ℝ} (h : ∀ z ∈ S, a ≤ shellDens W z.1) :
    ENNReal.ofReal a * sphMass W S ≤ liouvilleOn W univ S := by
  rw [liouvilleOn_apply hW _ hS, Measure.restrict_univ, sphMass,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  simp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ζ => ?_
  simp only
  by_cases h1 : ((x, √(W x) • (ζ : Pos d)) : Phase d) ∈ S
  · gcongr
    exact h _ h1
  · simp [h1]

/-- **From `σ` to Lebesgue measure.**  If `S` has density `1` at `z ∈ Σ` with respect to `σ`, then
the cone `(shellMap W)⁻¹(S)` has density `1` at `z` with respect to Lebesgue measure. -/
theorem tendsto_volume_cone (hd : 0 < d) (hW : IsPotential W) {S : Set (Phase d)}
    (hS : MeasurableSet S) {z : Phase d} (hz : z ∈ shell W) (h : IsSigmaDense W S z) :
    Tendsto (fun r : ℝ => volume (Metric.ball z r \ shellMap W ⁻¹' S) /
      volume (Metric.ball z r)) (𝓝[>] 0) (𝓝 0) := by
  have hvol : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hWm := hW.continuous.measurable
  have hz2 := snd_ne_zero_of_mem_shell hW.pos hz
  have hR : 0 < ‖z.2‖ := norm_pos_iff.2 hz2
  -- `shellMap` is Lipschitz at `z`
  obtain ⟨P, hP, -⟩ := exists_hasFDerivAt_shellMap hW hz2
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 z, ‖shellMap W y - z‖ ≤ C * ‖y - z‖ := by
    obtain ⟨C, hC0, hC⟩ := hP.isBigO_sub.exists_pos
    refine ⟨C, hC0, ?_⟩
    have := hC.bound
    rwa [shellMap_of_mem_shell hz] at this
  -- bounds for the density of `σ` near `z`
  set s := shellDens W z.1 with hs
  have hs0 : 0 < s := shellDens_pos hW.pos _
  have hsc : ∀ᶠ y : Phase d in 𝓝 z, s / 2 ≤ shellDens W y.1 ∧ shellDens W y.1 ≤ 2 * s := by
    have hc : Continuous fun y : Phase d => shellDens W y.1 :=
      (continuous_shellDens hW.continuous hW.pos).comp continuous_fst
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds (a := s / 2) (b := 2 * s)
      (by linarith) (by linarith))] with y hy
    exact ⟨hy.1.le, hy.2.le⟩
  obtain ⟨ρ₁, hρ₁, hC'⟩ := Metric.eventually_nhds_iff_ball.1 hC
  obtain ⟨ρ₂, hρ₂, hsc'⟩ := Metric.eventually_nhds_iff_ball.1 hsc
  set A := 2 * C + 1 with hA
  set n := Module.finrank ℝ (Phase d) with hn
  -- the comparison with a constant
  set K : ℝ≥0∞ :=
    ENNReal.ofReal (A ^ n) * (ENNReal.ofReal (2 * s) * (ENNReal.ofReal (s / 2))⁻¹) with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h1 : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => C * r := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hC0 hr
  have h2 : Tendsto (fun r : ℝ => K * (liouvilleOn W univ (Metric.ball z (C * r) \ S) /
      liouvilleOn W univ (Metric.ball z (C * r)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h.comp h1) (.inr hKt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ρ₁ ∧ C * r < ρ₂ ∧ r < ‖z.2‖ := by
    have e1 := gt_mem_nhds hρ₁
    have e2 := (h1.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hρ₂)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e1, e2,
      nhdsWithin_le_nhds (gt_mem_nhds hR)] with r a b c d using ⟨a, b, c, d⟩
  filter_upwards [h3] with r ⟨hr0, hr1, hr2, hrR⟩
  set B := Metric.ball z (C * r) with hB
  have hBm : MeasurableSet B := measurableSet_ball
  set κ := ∫⁻ t in Ioo (‖z.2‖ - r) (‖z.2‖ + r), ENNReal.ofReal (t ^ (d - 1)) with hκ
  -- the cone over `ball z r \ S`
  have i1 : volume (Metric.ball z r \ shellMap W ⁻¹' S) ≤ κ * sphMass W (B \ S) := by
    rw [hκ, ← volume_cone hd hWm (by linarith) (hBm.diff hS)]
    refine measure_mono ?_
    rintro y ⟨hy, hyS⟩
    refine ⟨?_, ?_, hyS⟩
    · have : |‖y.2‖ - ‖z.2‖| < r := (abs_norm_sub_norm_le _ _).trans_lt
        ((norm_snd_le (y - z)).trans_lt (mem_ball_iff_norm.1 hy))
      rw [abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    · rw [hB, mem_ball_iff_norm]
      refine (hC' y (Metric.ball_subset_ball hr1.le hy)).trans_lt ?_
      gcongr
      exact mem_ball_iff_norm.1 hy
  have i2 : κ * sphMass W B ≤ volume (Metric.ball z (A * r)) := by
    rw [hκ, ← volume_cone hd hWm (by linarith) hBm]
    refine measure_mono ?_
    rintro y ⟨hy1, hy2⟩
    have hy0 : 0 < ‖y.2‖ := by have := hy1.1; linarith
    rw [hB, mem_ball_iff_norm, Prod.norm_def, max_lt_iff] at hy2
    have j1 : ‖y.1 - z.1‖ < C * r := hy2.1
    have j2 : ‖(√(W y.1) / ‖y.2‖) • y.2 - z.2‖ < C * r := hy2.2
    have j3 : ‖(√(W y.1) / ‖y.2‖) • y.2‖ = √(W y.1) := by
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hy0.ne', Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have j4 : |√(W y.1) - ‖z.2‖| < C * r := by
      rw [← j3]; exact (abs_norm_sub_norm_le _ _).trans_lt j2
    have j5 : ‖y.2 - (√(W y.1) / ‖y.2‖) • y.2‖ = |‖y.2‖ - √(W y.1)| := by
      have : y.2 - (√(W y.1) / ‖y.2‖) • y.2 = ((‖y.2‖ - √(W y.1)) / ‖y.2‖) • y.2 := by
        rw [sub_div, div_self hy0.ne', sub_smul, one_smul]
      rw [this, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hy0.ne', Real.norm_eq_abs]
    have j6 : ‖y.2 - z.2‖ < A * r := by
      calc ‖y.2 - z.2‖ ≤ ‖y.2 - (√(W y.1) / ‖y.2‖) • y.2‖ +
            ‖(√(W y.1) / ‖y.2‖) • y.2 - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < A * r := by
          rw [j5]
          have j7 : |‖y.2‖ - √(W y.1)| < r + C * r := by
            have := abs_lt.1 j4
            rw [abs_lt]; constructor <;> linarith [hy1.1, hy1.2, this.1, this.2]
          rw [hA]; linarith
    rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff]
    exact ⟨j1.trans_le (by rw [hA]; nlinarith), j6⟩
  have hBd : ∀ y ∈ B, s / 2 ≤ shellDens W y.1 ∧ shellDens W y.1 ≤ 2 * s := fun y hy =>
    hsc' y (Metric.ball_subset_ball hr2.le hy)
  have i3 : ENNReal.ofReal (s / 2) * sphMass W (B \ S) ≤ liouvilleOn W univ (B \ S) :=
    sphMass_le_liouvilleOn hWm (hBm.diff hS) fun y hy => (hBd y hy.1).1
  have i4 : liouvilleOn W univ B ≤ ENNReal.ofReal (2 * s) * sphMass W B :=
    liouvilleOn_le_sphMass hWm hBm fun y hy => (hBd y hy).2
  have i5 : volume (Metric.ball z (A * r)) = ENNReal.ofReal (A ^ n) * volume (Metric.ball z r) := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < A * r),
      Measure.addHaar_ball_of_pos _ _ hr0,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  have hb0 : volume (Metric.ball z r) ≠ 0 := (Metric.measure_ball_pos _ z hr0).ne'
  have hbt : volume (Metric.ball z r) ≠ ⊤ := measure_ball_lt_top.ne
  have hs2 : ENNReal.ofReal (s / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hσt : liouvilleOn W univ B ≠ ⊤ :=
    have := isFiniteMeasureOnCompacts_liouvilleOn hW.continuous hW.pos univ
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall z (C * r)).measure_lt_top).ne
  set q := liouvilleOn W univ (B \ S) / liouvilleOn W univ B with hq
  have i6 : liouvilleOn W univ (B \ S) ≤ q * liouvilleOn W univ B := by
    rcases eq_or_ne (liouvilleOn W univ B) 0 with h0 | h0
    · rw [measure_mono_null sdiff_subset h0]; exact zero_le
    · rw [hq, ENNReal.div_mul_cancel h0 hσt]
  rw [ENNReal.div_le_iff hb0 hbt]
  have i7 : sphMass W (B \ S) ≤ (ENNReal.ofReal (s / 2))⁻¹ * liouvilleOn W univ (B \ S) := by
    calc sphMass W (B \ S) = (ENNReal.ofReal (s / 2))⁻¹ *
          (ENNReal.ofReal (s / 2) * sphMass W (B \ S)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hs2 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by gcongr
  calc _ ≤ κ * sphMass W (B \ S) := i1
    _ ≤ κ * ((ENNReal.ofReal (s / 2))⁻¹ * (q * (ENNReal.ofReal (2 * s) * sphMass W B))) := by
        gcongr
        exact i7.trans (by gcongr; exact i6.trans (by gcongr))
    _ = ENNReal.ofReal (2 * s) * (ENNReal.ofReal (s / 2))⁻¹ * q * (κ * sphMass W B) := by ring
    _ ≤ ENNReal.ofReal (2 * s) * (ENNReal.ofReal (s / 2))⁻¹ * q *
        (ENNReal.ofReal (A ^ n) * volume (Metric.ball z r)) := by
        exact mul_le_mul' le_rfl (i2.trans i5.le)
    _ = K * q * volume (Metric.ball z r) := by rw [hK]; ring

/-- `σ`-almost every point of a Borel set is a point of density `1`. -/
theorem ae_isSigmaDense (hW : IsPotential W) {S : Set (Phase d)} (hS : MeasurableSet S) :
    ∀ᵐ z ∂liouvilleOn W univ, z ∈ S → IsSigmaDense W S z :=
  have := isFiniteMeasureOnCompacts_liouvilleOn hW.continuous hW.pos univ
  ae_tendsto_ball_diff _ hS

end NextOrder.Dyn
