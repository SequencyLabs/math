module

public import NextOrder.Dynamics.ExpMap

/-!
# Complete continuity of `V ↦ V̄` for short pieces of orbits

`segMean_tendsto`: if `φ_n → 0` weakly in `L²(K')`, then the integrals of `φ_n` along the pieces
`0 ≤ t ≤ s` of the orbits on the energy surface `Σ` that start over `K` tend to `0` in `L²(σ)`.

*Proof.*  Let `ψ_n = φ_n 1_{K'}` and `c_n(r) = ∫ ψ_n(x) ψ_n(X(r,z)) dσ(z)`.  Since `σ` is invariant,
`∫ |∫_0^s ψ_n(X(t,z)) dt|² dσ = ∫_0^s ∫_0^s c_n(t'-t) dt' dt`.  The `c_n` are even and uniformly
bounded, so it is enough that `∫_δ^u c_n → 0` for `0 < δ ≤ u ≤ s`.  Here
`∫_δ^u c_n = ∫ ψ_n(x) ½W^{d/2-1} (∫ ψ_n dμ_x) dx`, where `μ_x` is the image of `dζ ⊗ dr`,
`δ < r ≤ u`, under `(ζ,r) ↦ X(r,x,√W(x) ζ)`.  By `antilipschitz_expMap` the measures `μ_x` are
bounded by one multiple of Lebesgue measure for all `x ∈ K'`.  So `∫ ψ_n dμ_x → 0` for every `x`,
boundedly, and the assertion follows by dominated convergence.  There is no weakly singular kernel
and no compact operator in this proof.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

namespace Seg

/-! ### Facts of real analysis -/

/-- Let `c_n` be even, uniformly bounded, with `∫_δ^u c_n → 0` for `0 < δ ≤ u ≤ s`.  Then
`∫_0^s ∫_0^s c_n(t'-t) dt' dt → 0`. -/
theorem tendsto_integral_diff {s C : ℝ} {c : ℕ → ℝ → ℝ}
    (hm : ∀ n, Measurable (c n)) (hb : ∀ n r, |c n r| ≤ C) (hev : ∀ n r, c n (-r) = c n r)
    (h : ∀ δ u, 0 < δ → δ ≤ u → u ≤ s → Tendsto (fun n => ∫ r in δ..u, c n r) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, c n (p.2 - p.1) ∂((volume.restrict (Ioc (0 : ℝ) s)).prod
      (volume.restrict (Ioc (0 : ℝ) s)))) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  have hi : ∀ n a b, IntervalIntegrable (c n) volume a b := fun n a b =>
    (intervalIntegrable_const (c := C)).mono_fun (hm n).aestronglyMeasurable
      (Eventually.of_forall fun r => by simpa [abs_of_nonneg hC] using hb n r)
  have h1 : ∀ u, 0 ≤ u → u ≤ s → Tendsto (fun n => ∫ r in (0 : ℝ)..u, c n r) atTop (𝓝 0) := by
    intro u hu hus
    rcases hu.eq_or_lt with rfl | hu0
    · simp
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := min u (ε / (2 * (C + 1))) with hδ
    have hδ0 : 0 < δ := lt_min hu0 (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h δ u hδ0 (min_le_left _ _) hus) (ε / 2)
      (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero] at h2 ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi n 0 δ) (hi n δ u)]
    have h3 : |∫ r in (0 : ℝ)..δ, c n r| ≤ C * δ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
        (f := c n) (C := C) fun r _ => hb n r
      rwa [sub_zero, abs_of_pos hδ0] at this
    have h4 : C * δ ≤ ε / 2 := by
      have h5 : δ * (2 * (C + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hm2 : ∀ n, Measurable fun p : ℝ × ℝ => c n (p.2 - p.1) := fun n =>
    (hm n).comp (measurable_snd.sub measurable_fst)
  have hi2 : ∀ n, Integrable (fun p : ℝ × ℝ => c n (p.2 - p.1))
      ((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) s))) := fun n =>
    Integrable.of_bound (hm2 n).aestronglyMeasurable C
      (Eventually.of_forall fun p => hb n (p.2 - p.1))
  have h2 : ∀ n, ∫ p, c n (p.2 - p.1) ∂((volume.restrict (Ioc (0 : ℝ) s)).prod
      (volume.restrict (Ioc (0 : ℝ) s))) =
      ∫ t in Ioc (0 : ℝ) s, ∫ t' in Ioc (0 : ℝ) s, c n (t' - t) := fun n =>
    integral_prod _ (hi2 n)
  simp only [h2]
  suffices h3 : Tendsto (fun n => ∫ t in Ioc (0 : ℝ) s, ∫ t' in Ioc (0 : ℝ) s, c n (t' - t)) atTop
      (𝓝 (∫ _ in Ioc (0 : ℝ) s, (0 : ℝ))) by rwa [integral_zero] at h3
  refine tendsto_integral_of_dominated_convergence (fun _ => C * |s|) (fun n => ?_)
    (integrable_const _) (fun n => ?_) ?_
  · exact ((hm2 n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) s))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← intervalIntegral.integral_of_le (ht.1.le.trans ht.2)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun t' => c n (t' - t)) (C := C) fun r _ => hb n _
    rwa [sub_zero] at this
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h3 := (h1 t ht.1.le ht.2).add (h1 (s - t) (sub_nonneg.2 ht.2) (by linarith [ht.1]))
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    rw [← intervalIntegral.integral_of_le (ht.1.le.trans ht.2),
      intervalIntegral.integral_comp_sub_right (fun r => c n r), zero_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (hi n (-t) 0) (hi n 0 (s - t))]
    congr 1
    have h4 := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun r => c n r)
    rw [neg_zero] at h4
    rw [← h4]
    simp only [hev]

theorem memLp_of_lintegral {K : Set (Pos d)} {φ : Pos d → ℝ}
    (hφ : Measurable φ) {b : ℝ}
    (h : ∫⁻ x in K, ENNReal.ofReal (φ x ^ 2) ≤ ENNReal.ofReal b) :
    MemLp φ 2 (volume.restrict K) := by
  refine (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2
    ⟨(hφ.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
  exact h.trans_lt ENNReal.ofReal_lt_top

theorem integral_sq_le {K : Set (Pos d)} {φ : Pos d → ℝ}
    (hφ : Measurable φ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ x in K, ENNReal.ofReal (φ x ^ 2) ≤ ENNReal.ofReal b) :
    ∫ x in K, φ x ^ 2 ≤ b := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (hφ.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hb h

theorem integrable_indicator_of_sq {K : Set (Pos d)} (hK : IsCompact K) {φ : Pos d → ℝ}
    (hφ : Measurable φ) {b : ℝ}
    (h : ∫⁻ x in K, ENNReal.ofReal (φ x ^ 2) ≤ ENNReal.ofReal b) :
    Integrable (K.indicator φ) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (integrable_indicator_iff hK.measurableSet).2
    ((memLp_of_lintegral hφ h).integrable one_le_two)

/-- Functions bounded in `L²(K)` have bounded integrals for all measures `μ ≤ C dx`. -/
theorem abs_integral_indicator_le {K : Set (Pos d)} (hK : IsCompact K) {φ : Pos d → ℝ}
    (hφ : Measurable φ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ x in K, ENNReal.ofReal (φ x ^ 2) ≤ ENNReal.ofReal b) {μ : Measure (Pos d)} {C : ℝ}
    (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure (Pos d))) :
    |∫ y, K.indicator φ y ∂μ| ≤ C * (volume.real K + b) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h1 := integrable_indicator_of_sq hK hφ h
  have h2 : Integrable (fun y => |K.indicator φ y|)
      (ENNReal.ofReal C • (volume : Measure (Pos d))) :=
    h1.abs.smul_measure ENNReal.ofReal_ne_top
  calc |∫ y, K.indicator φ y ∂μ| ≤ ∫ y, |K.indicator φ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |K.indicator φ y| ∂(ENNReal.ofReal C • (volume : Measure (Pos d))) :=
        integral_mono_measure hμ (Eventually.of_forall fun _ => abs_nonneg _) h2
    _ = C * ∫ y in K, |φ y| := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
          ← integral_indicator hK.measurableSet]
        congr 2
        funext y
        by_cases hy : y ∈ K <;> simp [hy]
    _ ≤ C * (volume.real K + b) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have h3 := memLp_of_lintegral hφ h
        have h4 := h3.integrable_sq
        calc ∫ y in K, |φ y| ≤ ∫ y in K, (1 + φ y ^ 2) := by
              refine integral_mono (h3.integrable one_le_two).abs ((integrable_const _).add h4)
                fun y => ?_
              have := sq_nonneg (|φ y| - 1)
              have h5 := sq_abs (φ y)
              simp only
              nlinarith [abs_nonneg (φ y)]
          _ = volume.real K + ∫ y in K, φ y ^ 2 := by
              rw [integral_add (integrable_const _) h4]; simp
          _ ≤ _ := by gcongr; exact integral_sq_le hφ hb h

/-- If `φ_n → 0` weakly in `L²(K)` and `μ` is a finite measure with `μ ≤ C dx`, then
`∫_K φ_n dμ → 0`. -/
theorem tendsto_integral_of_measure_le {K : Set (Pos d)} (hK : IsCompact K) {φ : ℕ → Pos d → ℝ}
    (hw : ∀ g : Pos d → ℝ, MemLp g 2 (volume.restrict K) →
      Tendsto (fun n => ∫ x in K, g x * φ n x) atTop (𝓝 0))
    {μ : Measure (Pos d)} [IsFiniteMeasure μ] {C : ℝ}
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure (Pos d))) :
    Tendsto (fun n => ∫ y, K.indicator (φ n) y ∂μ) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hac : μ ≪ volume := (Measure.absolutelyContinuous_of_le hμ).trans
    Measure.smul_absolutelyContinuous
  have h1 : μ.rnDeriv volume ≤ᵐ[volume] fun _ => ENNReal.ofReal C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le _).trans (hμ s)
  have hg : MemLp (fun x => (μ.rnDeriv volume x).toReal) 2 (volume.restrict K) := by
    refine MemLp.of_bound (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
      (ENNReal.ofReal C).toReal (ae_restrict_of_ae ?_)
    filter_upwards [h1] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  refine (hw _ hg).congr fun n => ?_
  rw [← integral_toReal_rnDeriv_mul hac, ← integral_indicator hK.measurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ K <;> simp [hx]

/-- If `φ_n` is bounded in `L²(K)` and `M_n → 0` pointwise and boundedly on `K`, then
`∫_K φ_n M_n → 0`. -/
theorem tendsto_integral_mul {K : Set (Pos d)} (hK : IsCompact K) {φ M : ℕ → Pos d → ℝ}
    (hφ : ∀ n, Measurable (φ n)) (hM : ∀ n, Measurable (M n)) {b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ n, ∫⁻ x in K, ENNReal.ofReal (φ n x ^ 2) ≤ ENNReal.ofReal b)
    (hC : ∀ n, ∀ x ∈ K, |M n x| ≤ C) (h0 : ∀ x ∈ K, Tendsto (fun n => M n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K, φ n x * M n x) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hKm := hK.measurableSet
  have hMb : ∀ n, ∀ᵐ x ∂volume.restrict K, ‖M n x ^ 2‖ ≤ C ^ 2 := fun n => by
    filter_upwards [ae_restrict_mem hKm] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC n x hx) 2
  have hMi : ∀ n, Integrable (fun x => M n x ^ 2) (volume.restrict K) := fun n =>
    Integrable.of_bound ((hM n).pow_const 2).aestronglyMeasurable (C ^ 2) (hMb n)
  have h1 : Tendsto (fun n => ∫ x in K, M n x ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero (Pos d) ℝ (μ := volume.restrict K)]
    refine tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
      (fun n => ((hM n).pow_const 2).aestronglyMeasurable) (integrable_const _) hMb ?_
    filter_upwards [ae_restrict_mem hKm] with x hx
    simpa using (h0 x hx).pow 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set a := ε / (b + 1) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 (a * ε) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)] at h2
  rw [Real.dist_eq, sub_zero]
  have h3 := memLp_of_lintegral (hφ n) (h n)
  have h4 := h3.integrable_sq
  calc |∫ x in K, φ n x * M n x| ≤ ∫ x in K, |φ n x * M n x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in K, (a / 2 * φ n x ^ 2 + a⁻¹ / 2 * M n x ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          ((h4.const_mul _).add ((hMi n).const_mul _)) (Eventually.of_forall fun x => ?_)
        simp only
        rw [abs_mul, ← sq_abs (φ n x), ← sq_abs (M n x)]
        have h5 : 0 ≤ a⁻¹ / 2 * (a * |φ n x| - |M n x|) ^ 2 := by positivity
        have h6 : a⁻¹ / 2 * (a * |φ n x| - |M n x|) ^ 2 =
            a / 2 * |φ n x| ^ 2 + a⁻¹ / 2 * |M n x| ^ 2 - |φ n x| * |M n x| := by
          field_simp; ring
        linarith
    _ = a / 2 * (∫ x in K, φ n x ^ 2) + a⁻¹ / 2 * ∫ x in K, M n x ^ 2 := by
        rw [integral_add (h4.const_mul _) ((hMi n).const_mul _), integral_const_mul,
          integral_const_mul]
    _ < a / 2 * (b + 1) + a⁻¹ / 2 * (a * ε) := by
        have h7 := integral_sq_le (hφ n) hb (h n)
        have h8 : a⁻¹ / 2 * ∫ x in K, M n x ^ 2 < a⁻¹ / 2 * (a * ε) := by gcongr
        have h9 : a / 2 * ∫ x in K, φ n x ^ 2 ≤ a / 2 * (b + 1) := by gcongr; linarith
        linarith
    _ = ε := by rw [ha]; field_simp; ring

/-! ### Correlations along the flow -/

instance instSFiniteLiouvilleOn (W : Pos d → ℝ) (A : Set (Pos d)) : SFinite (liouvilleOn W A) := by
  rw [liouvilleOn_def]
  have : SFinite ((volume.restrict A).prod (sphMeas d)) := Measure.prod.instSFinite
  infer_instance

/-- The correlation `∫ ψ(x) ψ(X(r,z)) dσ(z)`, `z = (x,p)`. -/
noncomputable def corr (W ψ : Pos d → ℝ) (r : ℝ) : ℝ :=
  ∫ z, ψ z.1 * ψ (flow W r z).1 ∂liouvilleOn W univ

theorem measurable_comp_flow (hW : IsPotential W) {ψ : Pos d → ℝ} (hψ : Measurable ψ) {T : Type*}
    [MeasurableSpace T] {a : T → ℝ} (ha : Measurable a) :
    Measurable fun p : Phase d × T => ψ (flow W (a p.2) p.1).1 :=
  hψ.comp (hW.isGlobalFlow.cont.measurable.comp
    ((ha.comp measurable_snd).prodMk measurable_fst)).fst

/-- `∫ ψ(X(t,z))² dσ ≤ C` for all times `t` and all `ψ = φ 1_K` with `∫_K φ² ≤ b`; `K` is compact
and `C` depends on `W`, `K` and `b` only. -/
theorem exists_lintegral_sq_le (hd : 0 < d) (hW : IsPotential W) {K : Set (Pos d)}
    (hK : IsCompact K) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Pos d → ℝ, Measurable φ →
      ∫⁻ x in K, ENNReal.ofReal (φ x ^ 2) ≤ ENNReal.ofReal b → ∀ t : ℝ,
      ∫⁻ z, ENNReal.ofReal (K.indicator φ (flow W t z).1 ^ 2) ∂liouvilleOn W univ ≤
        ENNReal.ofReal C := by
  have hWc := hW.continuous
  have h2 : Continuous (fun x => (2 * Real.pi) ^ d * levelDensity W x) := by
    unfold levelDensity
    exact continuous_const.mul (continuous_const.mul (hWc.rpow_const fun x => .inl (hW.pos x).ne'))
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn h2.continuousOn
  refine ⟨|D| * |b|, by positivity, fun φ hφ h t => ?_⟩
  have hψ : Measurable (K.indicator φ) := hφ.indicator hK.measurableSet
  have hF : Measurable fun x : Pos d => ENNReal.ofReal (K.indicator φ x ^ 2) := by fun_prop
  have e1 : ∫⁻ z, ENNReal.ofReal (K.indicator φ (flow W t z).1 ^ 2) ∂liouvilleOn W univ =
      ∫⁻ z, ENNReal.ofReal (K.indicator φ z.1 ^ 2) ∂liouvilleOn W univ :=
    (measurePreserving_flow_liouvilleOn hd hW t).lintegral_comp
      (f := fun z : Phase d => ENNReal.ofReal (K.indicator φ z.1 ^ 2)) (hF.comp measurable_fst)
  have e2 : ∫⁻ z, ENNReal.ofReal (K.indicator φ z.1 ^ 2) ∂liouvilleOn W univ =
      ∫⁻ x, ENNReal.ofReal (K.indicator φ x ^ 2) ∂(liouvilleOn W univ).map Prod.fst :=
    (lintegral_map hF measurable_fst).symm
  rw [e1, e2, map_fst_liouvilleOn hWc.measurable hW.pos, Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _ h2.measurable.ennreal_ofReal hF]
  calc _ = ∫⁻ x in K, ENNReal.ofReal ((2 * Real.pi) ^ d * levelDensity W x) *
        ENNReal.ofReal (φ x ^ 2) := by
        rw [← lintegral_indicator hK.measurableSet]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ K <;> simp [hx]
    _ ≤ ∫⁻ x in K, ENNReal.ofReal |D| * ENNReal.ofReal (φ x ^ 2) := by
        refine setLIntegral_mono (by fun_prop) fun x hx => ?_
        gcongr
        exact (le_abs_self _).trans ((hD x hx).trans (le_abs_self D))
    _ = ENNReal.ofReal |D| * ∫⁻ x in K, ENNReal.ofReal (φ x ^ 2) :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal |D| * ENNReal.ofReal |b| := by
        gcongr
        exact h.trans (ENNReal.ofReal_le_ofReal (le_abs_self b))
    _ = _ := (ENNReal.ofReal_mul (abs_nonneg _)).symm

section Corr

variable {ψ : Pos d → ℝ} {C : ℝ}

/-- Products of `ψ` at two times are integrable over `Σ × T` for finite measures on `T`. -/
theorem integrable_corr (hW : IsPotential W) (hψ : Measurable ψ)
    (hC : ∀ t : ℝ, ∫⁻ z, ENNReal.ofReal (ψ (flow W t z).1 ^ 2) ∂liouvilleOn W univ ≤
      ENNReal.ofReal C) {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun p : Phase d × T => ψ (flow W (a p.2) p.1).1 * ψ (flow W (b p.2) p.1).1)
      ((liouvilleOn W univ).prod ν) := by
  have h1 := measurable_comp_flow hW hψ ha
  have h2 := measurable_comp_flow hW hψ hb
  refine ⟨(h1.mul h2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc _ ≤ ∫⁻ p, (ENNReal.ofReal (ψ (flow W (a p.2) p.1).1 ^ 2) +
        ENNReal.ofReal (ψ (flow W (b p.2) p.1).1 ^ 2)) ∂((liouvilleOn W univ).prod ν) := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (ψ (flow W (a p.2) p.1).1 + ψ (flow W (b p.2) p.1).1),
          sq_nonneg (ψ (flow W (a p.2) p.1).1 - ψ (flow W (b p.2) p.1).1),
          sq_nonneg (ψ (flow W (a p.2) p.1).1), sq_nonneg (ψ (flow W (b p.2) p.1).1)]
    _ ≤ ∫⁻ _, (ENNReal.ofReal C + ENNReal.ofReal C) ∂ν := by
        have h4 : Measurable fun p : Phase d × T => ENNReal.ofReal (ψ (flow W (a p.2) p.1).1 ^ 2) +
            ENNReal.ofReal (ψ (flow W (b p.2) p.1).1 ^ 2) :=
          (h1.pow_const 2).ennreal_ofReal.add (h2.pow_const 2).ennreal_ofReal
        rw [lintegral_prod_symm' _ h4]
        refine lintegral_mono fun t => ?_
        have h3 : Measurable fun z : Phase d => ENNReal.ofReal (ψ (flow W (a t) z).1 ^ 2) :=
          ((h1.comp (measurable_prodMk_right (y := t))).pow_const 2).ennreal_ofReal
        simp only
        rw [lintegral_add_left h3]
        exact add_le_add (hC _) (hC _)
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

theorem abs_corr_le (hW : IsPotential W) (hC0 : 0 ≤ C)
    (hC : ∀ t : ℝ, ∫⁻ z, ENNReal.ofReal (ψ (flow W t z).1 ^ 2) ∂liouvilleOn W univ ≤
      ENNReal.ofReal C) (hψ : Measurable ψ) (r : ℝ) : |corr W ψ r| ≤ 2 * C := by
  have h1 := hC 0
  simp only [hW.isGlobalFlow.zero] at h1
  have h3 : Measurable fun z : Phase d => ENNReal.ofReal (ψ z.1 ^ 2) := by fun_prop
  rw [← Real.norm_eq_abs, corr]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal (ψ z.1 ^ 2) + ENNReal.ofReal (ψ (flow W r z).1 ^ 2))
        ∂liouvilleOn W univ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (ψ z.1 + ψ (flow W r z).1),
          sq_nonneg (ψ z.1 - ψ (flow W r z).1), sq_nonneg (ψ z.1), sq_nonneg (ψ (flow W r z).1)]
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C := by
        rw [lintegral_add_left h3]
        exact add_le_add h1 (hC r)
    _ = _ := by rw [← ENNReal.ofReal_add hC0 hC0, two_mul]

theorem measurable_corr (hW : IsPotential W) (hψ : Measurable ψ) : Measurable (corr W ψ) := by
  have h1 : Measurable fun p : Phase d × ℝ => ψ p.1.1 * ψ (flow W p.2 p.1).1 :=
    (hψ.comp measurable_fst.fst).mul (measurable_comp_flow hW hψ measurable_id)
  exact (h1.stronglyMeasurable.integral_prod_left' (μ := liouvilleOn W univ)).measurable

/-- `∫ ψ(X(t,z)) ψ(X(t',z)) dσ` depends on `t' - t` only. -/
theorem integral_flow_mul (hd : 0 < d) (hW : IsPotential W) (ψ : Pos d → ℝ) (t t' : ℝ) :
    ∫ z, ψ (flow W t z).1 * ψ (flow W t' z).1 ∂liouvilleOn W univ = corr W ψ (t' - t) := by
  have h1 := (measurePreserving_flow_liouvilleOn hd hW t).integral_comp
    (flowHomeo hW t).measurableEmbedding fun z => ψ z.1 * ψ (flow W (t' - t) z).1
  rw [corr, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← hW.isGlobalFlow.add, sub_add_cancel]

theorem corr_neg (hd : 0 < d) (hW : IsPotential W) (ψ : Pos d → ℝ) (r : ℝ) :
    corr W ψ (-r) = corr W ψ r := by
  rw [← zero_sub, ← integral_flow_mul hd hW ψ r 0, corr]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hW.isGlobalFlow.zero, mul_comm]

/-- `∫ (∫_0^s ψ(X(t,z)) dt)² dσ` in terms of the correlations. -/
theorem lintegral_orbInt_sq (hd : 0 < d) (hW : IsPotential W) (hψ : Measurable ψ)
    (hC : ∀ t : ℝ, ∫⁻ z, ENNReal.ofReal (ψ (flow W t z).1 ^ 2) ∂liouvilleOn W univ ≤
      ENNReal.ofReal C) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ z, ENNReal.ofReal (orbInt W ψ z s ^ 2) ∂liouvilleOn W univ =
      ENNReal.ofReal (∫ p, corr W ψ (p.2 - p.1) ∂((volume.restrict (Ioc (0 : ℝ) s)).prod
        (volume.restrict (Ioc (0 : ℝ) s)))) := by
  set ν := (volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) s)) with hν
  have h1 := integrable_corr hW hψ hC ν measurable_fst measurable_snd
  have h2 : ∀ z : Phase d, ∫ p : ℝ × ℝ, ψ (flow W p.1 z).1 * ψ (flow W p.2 z).1 ∂ν =
      orbInt W ψ z s ^ 2 := fun z => by
    rw [hν, integral_prod_mul (fun t => ψ (flow W t z).1) (fun t => ψ (flow W t z).1), orbInt,
      intervalIntegral.integral_of_le hs, sq]
  have h3 := h1.integral_prod_left
  simp only [h2] at h3
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun z => sq_nonneg _)]
  congr 1
  simp only [← h2]
  rw [integral_integral_swap (f := fun (z : Phase d) (p : ℝ × ℝ) =>
    ψ (flow W p.1 z).1 * ψ (flow W p.2 z).1) h1]
  exact integral_congr_ae (Eventually.of_forall fun p => integral_flow_mul hd hW ψ p.1 p.2)

end Corr

/-! ### The images of the sphere bundle -/

/-- The image `μ_x` of `dζ ⊗ dr`, `δ < r ≤ u`, under `(ζ,r) ↦ X(r, x, √W(x) ζ)`. -/
noncomputable def shellImage (W : Pos d → ℝ) (δ u : ℝ) (x : Pos d) : Measure (Pos d) :=
  ((sphMeas d).prod (volume.restrict (Ioc δ u))).map fun q =>
    (flow W q.2 (shellPoint W (x, q.1))).1

theorem measurable_shellImage_aux (hW : IsPotential W) :
    Measurable fun p : Pos d × (Sph d × ℝ) => (flow W p.2.2 (shellPoint W (p.1, p.2.1))).1 := by
  have h1 := measurable_shellPoint hW.continuous.measurable
  have h2 : Measurable fun p : Pos d × (Sph d × ℝ) =>
      ((p.2.2, shellPoint W (p.1, p.2.1)) : ℝ × Phase d) :=
    measurable_snd.snd.prodMk (h1.comp (measurable_fst.prodMk measurable_snd.fst))
  exact (hW.isGlobalFlow.cont.measurable.comp h2).fst

theorem measurable_shellImage_map (hW : IsPotential W) (x : Pos d) :
    Measurable fun q : Sph d × ℝ => (flow W q.2 (shellPoint W (x, q.1))).1 :=
  (measurable_shellImage_aux hW).comp measurable_prodMk_left

instance (W : Pos d → ℝ) (δ u : ℝ) (x : Pos d) : IsFiniteMeasure (shellImage W δ u x) := by
  unfold shellImage; infer_instance

/-- `μ_x ≤ δ^{1-d} W(x)^{-d/2} dy`. -/
theorem shellImage_le (hd : 0 < d) (hW : IsPotential W) {x : Pos d} {s δ u : ℝ} (hδ : 0 < δ)
    (hu : u ≤ s) (h : ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s,
      √(W x) * ‖w - w'‖ ≤ ‖expMap W x w - expMap W x w'‖) :
    shellImage W δ u x ≤
      ENNReal.ofReal ((δ ^ (d - 1))⁻¹ * W x ^ (-(d : ℝ) / 2)) • (volume : Measure (Pos d)) := by
  refine Measure.le_iff.2 fun B hB => ?_
  have hT := measurable_shellImage_map hW x
  have hE := measurable_expMap hW x
  set F : Pos d → ℝ≥0∞ := (Metric.ball (0 : Pos d) s).indicator
    fun w => B.indicator 1 (expMap W x w) with hF
  have h1B : Measurable (B.indicator (1 : Pos d → ℝ≥0∞)) := measurable_one.indicator hB
  have hFm : Measurable F := (h1B.comp hE).indicator measurableSet_ball
  have hδd : 0 < δ ^ (d - 1) := pow_pos hδ _
  have h2 : ∀ ζ : Sph d, ∫⁻ r in Ioc δ u, B.indicator (1 : Pos d → ℝ≥0∞)
      (flow W r (shellPoint W (x, ζ))).1 ≤ ENNReal.ofReal (δ ^ (d - 1))⁻¹ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * F (r • (ζ : Pos d)) := fun ζ => by
    have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * F (r • (ζ : Pos d)) :=
      (measurable_id.pow_const _).ennreal_ofReal.mul (hFm.comp (by fun_prop))
    rw [← lintegral_const_mul _ hm, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_).trans
      (lintegral_mono_set fun r hr => hδ.trans hr.1)
    have hr0 : 0 < r := hδ.trans hr.1
    have hζ : ‖(ζ : Pos d)‖ = 1 := by simp
    have hn : ‖r • (ζ : Pos d)‖ = r := by
      rw [norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    have e1 : F (r • (ζ : Pos d)) =
        B.indicator (1 : Pos d → ℝ≥0∞) (flow W r (shellPoint W (x, ζ))).1 := by
      rw [hF, indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact hr.2.trans_le hu), expMap, hn,
        smul_smul, div_mul_cancel₀ _ hr0.ne']
      rfl
    rw [e1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hδd.le)]
    refine le_mul_of_one_le_left (zero_le) ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, one_le_div hδd]
    exact pow_le_pow_left₀ hδ.le hr.1.le _
  have h3 : ∫⁻ w, F w ≤ ENNReal.ofReal (W x ^ (-(d : ℝ) / 2)) * volume B := by
    have h4 := map_expMap_le hW h B
    rw [← lintegral_indicator_one hB, lintegral_map h1B hE,
      ← lintegral_indicator measurableSet_ball] at h4
    exact h4
  have hm2 : Measurable fun ζ : Sph d => ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) * F (r • (ζ : Pos d)) := by
    refine Measurable.lintegral_prod_right' (f := fun p : Sph d × ℝ =>
      ENNReal.ofReal (p.2 ^ (d - 1)) * F (p.2 • (p.1 : Pos d))) ?_
    exact (measurable_snd.pow_const _).ennreal_ofReal.mul (hFm.comp (by fun_prop))
  calc shellImage W δ u x B = ∫⁻ y, B.indicator 1 y ∂shellImage W δ u x :=
        (lintegral_indicator_one hB).symm
    _ = ∫⁻ ζ : Sph d, (∫⁻ r in Ioc δ u, B.indicator (1 : Pos d → ℝ≥0∞)
          (flow W r (shellPoint W (x, ζ))).1) ∂sphMeas d := by
        rw [shellImage, lintegral_map h1B hT,
          lintegral_prod (fun q : Sph d × ℝ => B.indicator (1 : Pos d → ℝ≥0∞)
            (flow W q.2 (shellPoint W (x, q.1))).1) (h1B.comp hT).aemeasurable]
    _ ≤ ∫⁻ ζ : Sph d, ENNReal.ofReal (δ ^ (d - 1))⁻¹ * (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) * F (r • (ζ : Pos d))) ∂sphMeas d := lintegral_mono h2
    _ = ENNReal.ofReal (δ ^ (d - 1))⁻¹ * ∫⁻ w, F w := by
        rw [lintegral_const_mul _ hm2, lintegral_polar hd hFm]
    _ ≤ ENNReal.ofReal (δ ^ (d - 1))⁻¹ * (ENNReal.ofReal (W x ^ (-(d : ℝ) / 2)) * volume B) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hδd.le)]; rfl

/-- The integral formula for `σ` for integrable functions. -/
theorem integral_liouvilleOn_of_integrable (hW : IsPotential W) {G : Phase d → ℝ}
    (hG : Integrable G (liouvilleOn W univ)) : ∫ z, G z ∂liouvilleOn W univ =
      ∫ x, shellDens W x * ∫ ζ : Sph d, G (shellPoint W (x, ζ)) ∂sphMeas d := by
  have hWm := hW.continuous.measurable
  have hE := measurableEmbedding_shellPoint hWm hW.pos
  have hD : Measurable fun y : Pos d × Sph d => ENNReal.ofReal (shellDens W y.1) :=
    ((measurable_shellDens hWm).comp measurable_fst).ennreal_ofReal
  have hlt : ∀ᵐ y : Pos d × Sph d ∂((volume : Measure (Pos d)).prod (sphMeas d)),
      ENNReal.ofReal (shellDens W y.1) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e1 : ∀ y : Pos d × Sph d, (ENNReal.ofReal (shellDens W y.1)).toReal • G (shellPoint W y) =
      shellDens W y.1 * G (shellPoint W y) := fun y => by
    rw [ENNReal.toReal_ofReal (shellDens_nonneg hW.pos _), smul_eq_mul]
  rw [liouvilleOn_def, Measure.restrict_univ, hE.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' hD hlt] at hG
  simp only [Function.comp, e1] at hG
  rw [liouvilleOn_def, Measure.restrict_univ, hE.integral_map,
    integral_withDensity_eq_integral_toReal_smul hD hlt]
  simp only [e1]
  rw [integral_prod _ hG]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  exact integral_const_mul (shellDens W x) _

/-- `∫_δ^u c(r) dr = ∫_K φ(x) ½W^{d/2-1} (∫_K φ dμ_x) dx`. -/
theorem integral_corr_eq (hW : IsPotential W) {K : Set (Pos d)} (hK : IsCompact K)
    {φ : Pos d → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ t : ℝ, ∫⁻ z, ENNReal.ofReal (K.indicator φ (flow W t z).1 ^ 2) ∂liouvilleOn W univ ≤
      ENNReal.ofReal C) {δ u : ℝ} (hδu : δ ≤ u)
    (hi : ∀ x ∈ K, Integrable (K.indicator φ) (shellImage W δ u x)) :
    ∫ r in δ..u, corr W (K.indicator φ) r =
      ∫ x in K, φ x * (shellDens W x * ∫ y, K.indicator φ y ∂shellImage W δ u x) := by
  set ψ := K.indicator φ with hψ
  have hψm : Measurable ψ := hφ.indicator hK.measurableSet
  have h1 := integrable_corr hW hψm hC (volume.restrict (Ioc δ u)) measurable_const (b := id)
    (a := fun _ => 0) measurable_id
  simp only [hW.isGlobalFlow.zero, id] at h1
  have h2 := h1.integral_prod_left
  rw [intervalIntegral.integral_of_le hδu]
  simp only [corr]
  rw [← integral_integral_swap (f := fun (z : Phase d) (r : ℝ) => ψ z.1 * ψ (flow W r z).1) h1,
    integral_liouvilleOn_of_integrable hW h2, ← integral_indicator hK.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integral_const_mul]
  by_cases hx : x ∈ K
  · have h3 : ψ x = φ x := indicator_of_mem hx _
    have h4 : Integrable (fun q : Sph d × ℝ => ψ (flow W q.2 (shellPoint W (x, q.1))).1)
        ((sphMeas d).prod (volume.restrict (Ioc δ u))) :=
      (hi x hx).comp_measurable (measurable_shellImage_map hW x)
    have h5 : ∫ y, ψ y ∂shellImage W δ u x = ∫ ζ : Sph d,
        (∫ r in Ioc δ u, ψ (flow W r (shellPoint W (x, ζ))).1) ∂sphMeas d := by
      rw [shellImage, integral_map (measurable_shellImage_map hW x).aemeasurable
        hψm.aestronglyMeasurable, integral_prod _ h4]
    have h6 : ∀ ζ : Sph d, (shellPoint W (x, ζ)).1 = x := fun _ => rfl
    simp only [h6]
    rw [indicator_of_mem hx, h5, integral_const_mul, h3]
    ring
  · have h3 : ψ x = 0 := indicator_of_notMem hx _
    have h6 : ∀ ζ : Sph d, (shellPoint W (x, ζ)).1 = x := fun _ => rfl
    simp [h6, h3, hx]

end Seg

/-! ### The theorem -/

open Seg in
/-- **E5a, E5b.**  Complete continuity of `V ↦ V̄`, for short pieces of orbits.  For a compact set
`K` of positions there are `s ∈ (0,1]` and a compact set `K'`: if `φ_n` is bounded in `L²(K')` and
tends to `0` weakly there, then `∫_{Σ, x ∈ K} |∫_0^s φ_n(X(t,z)) dt|² dσ → 0`. -/
theorem segMean_tendsto (hd : 1 ≤ d) (hW : NextOrder.IsPotential W) {K : Set (Pos d)}
    (hK : IsCompact K) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∃ K' : Set (Pos d), IsCompact K' ∧ ∀ φ : ℕ → Pos d → ℝ,
      (∀ n, Measurable (φ n)) →
      (∃ b, ∀ n, ∫⁻ x in K', ENNReal.ofReal (φ n x ^ 2) ≤ ENNReal.ofReal b) →
      (∀ g : Pos d → ℝ, MemLp g 2 (volume.restrict K') →
        Tendsto (fun n => ∫ x in K', g x * φ n x) atTop (𝓝 0)) →
      Tendsto (fun n => ∫⁻ z in {z | z.1 ∈ K}, ENNReal.ofReal (orbInt W (φ n) z s ^ 2)
        ∂liouvilleOn W univ) atTop (𝓝 0) := by
  replace hW : IsPotential W := hW
  obtain ⟨B₀, hB₀⟩ := hW.bdd
  set B : ℝ := √(max B₀ 0) with hBdef
  have hB : ∀ x, W x ≤ B ^ 2 := fun x => by
    rw [hBdef, Real.sq_sqrt (le_max_right _ _)]
    exact (hB₀ x).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set K' := Metric.cthickening (2 * B) K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  obtain ⟨s, hs, hE⟩ := antilipschitz_expMap hW hK'
  refine ⟨s, hs, K', hK', fun φ hφ hb hw => ?_⟩
  -- a nonnegative bound
  obtain ⟨b, hb0, hb⟩ : ∃ b, 0 ≤ b ∧ ∀ n, ∫⁻ x in K', ENNReal.ofReal (φ n x ^ 2) ≤
      ENNReal.ofReal b := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨|b|, abs_nonneg _, fun n => (hb n).trans (ENNReal.ofReal_le_ofReal (le_abs_self b))⟩
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_sq_le hd hW hK' b
  have hψm : ∀ n, Measurable (K'.indicator (φ n)) := fun n =>
    (hφ n).indicator hK'.measurableSet
  have hCn := fun n => hC (φ n) (hφ n) (hb n)
  -- the pieces of the orbits that start over `K` stay in `K'`
  have h1 : ∀ n, ∫⁻ z in {z | z.1 ∈ K}, ENNReal.ofReal (orbInt W (φ n) z s ^ 2)
      ∂liouvilleOn W univ ≤ ENNReal.ofReal (∫ p, corr W (K'.indicator (φ n)) (p.2 - p.1)
        ∂((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) s)))) := fun n => by
    rw [← lintegral_orbInt_sq hd hW (hψm n) (hCn n) hs.1.le]
    have hKm : MeasurableSet {z : Phase d | z.1 ∈ K} := measurable_fst hK.measurableSet
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral {z : Phase d | z.1 ∈ K} _)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae
      (ae_mem_shell hW.continuous hW.pos univ)] with z hz hzs
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs.1.le] at ht
    refine (indicator_of_mem ?_ _).symm
    refine Metric.mem_cthickening_of_dist_le _ z.1 _ _ hz ?_
    rw [dist_eq_norm]
    refine (norm_pos_sub_le hW (hB := hB) (hB0 := hB0) hzs t).trans ?_
    rw [abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) (ht.2.trans hs.2)
  -- the correlations at positive times
  have h2 : ∀ δ u, 0 < δ → δ ≤ u → u ≤ s →
      Tendsto (fun n => ∫ r in δ..u, corr W (K'.indicator (φ n)) r) atTop (𝓝 0) := by
    intro δ u hδ hδu hus
    have hcW : Continuous fun x => (δ ^ (d - 1))⁻¹ * W x ^ (-(d : ℝ) / 2) :=
      continuous_const.mul (hW.continuous.rpow_const fun x => .inl (hW.pos x).ne')
    obtain ⟨D, hD⟩ := hK'.exists_bound_of_continuousOn hcW.continuousOn
    obtain ⟨S, hS⟩ := hK'.exists_bound_of_continuousOn
      (continuous_shellDens hW.continuous hW.pos).continuousOn
    have hμ : ∀ x ∈ K', shellImage W δ u x ≤ ENNReal.ofReal |D| • (volume : Measure (Pos d)) :=
      fun x hx => (shellImage_le hd hW hδ hus (hE x hx)).trans (by
        refine Measure.le_iff.2 fun A _ => ?_
        simp only [smul_apply, smul_eq_mul]
        gcongr
        exact (le_abs_self _).trans ((hD x hx).trans (le_abs_self D)))
    have hi : ∀ n, ∀ x ∈ K', Integrable (K'.indicator (φ n)) (shellImage W δ u x) :=
      fun n x hx => (integrable_indicator_of_sq hK' (hφ n) (hb n)).of_measure_le_smul
        ENNReal.ofReal_ne_top (hμ x hx)
    have hMm : ∀ n, Measurable fun x =>
        shellDens W x * ∫ y, K'.indicator (φ n) y ∂shellImage W δ u x := fun n => by
      refine (measurable_shellDens hW.continuous.measurable).mul ?_
      have h3 : ∀ x, ∫ y, K'.indicator (φ n) y ∂shellImage W δ u x = ∫ q : Sph d × ℝ,
          K'.indicator (φ n) (flow W q.2 (shellPoint W (x, q.1))).1
            ∂((sphMeas d).prod (volume.restrict (Ioc δ u))) := fun x =>
        integral_map (measurable_shellImage_map hW x).aemeasurable (hψm n).aestronglyMeasurable
      simp only [h3]
      exact (((hψm n).comp (measurable_shellImage_aux hW)).stronglyMeasurable.integral_prod_right'
        (ν := (sphMeas d).prod (volume.restrict (Ioc δ u)))).measurable
    simp only [fun n => integral_corr_eq hW hK' (hφ n) (hCn n) hδu (hi n)]
    refine tendsto_integral_mul hK' hφ hMm hb0 hb (C := |S| * (|D| * (volume.real K' + b)))
      (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_mul]
      have h3 : |shellDens W x| ≤ |S| := (hS x hx).trans (le_abs_self S)
      have h4 := abs_integral_indicator_le hK' (hφ n) hb0 (hb n) (abs_nonneg D) (hμ x hx)
      gcongr
    · have h3 := (tendsto_integral_of_measure_le hK' hw (hμ x hx)).const_mul (shellDens W x)
      rwa [mul_zero] at h3
  have h3 := tendsto_integral_diff (s := s) (fun n => measurable_corr hW (hψm n))
    (fun n r => abs_corr_le hW hC0 (hCn n) (hψm n) r)
    (fun n r => corr_neg hd hW _ r) h2
  have h4 := ENNReal.tendsto_ofReal h3
  rw [ENNReal.ofReal_zero] at h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
    (fun _ => zero_le) h1

end NextOrder.Dyn
